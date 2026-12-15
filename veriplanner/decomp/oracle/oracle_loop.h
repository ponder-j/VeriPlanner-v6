/* Included after the generated finite domains and point checker. */
typedef struct {
    uint64_t checked, violations, undecided, first_result;
    int64_t first[VP_PARAMS+1];
    int measured_error;
    double max_error_low, max_error_high;
} vp_summary;

static int vp_sweep(uint64_t start, uint64_t stop, vp_summary *summary)
{
    if (fesetround(FE_TONEAREST) || fegetround()!=FE_TONEAREST)
        return 2;
    int64_t code[VP_PARAMS+1];
    uint64_t ordinal=start;
    /* Decode a contiguous mixed-radix slice of the lexicographic product. */
    for (size_t i=VP_PARAMS;i>0;) {
        --i;
        uint64_t width=(uint64_t)(vp_hi[i]-vp_lo[i])+1;
        code[i]=vp_lo[i]+(int64_t)(ordinal%width);
        ordinal/=width;
    }
    for (uint64_t point=start;point<stop;++point) {
        uint64_t result=0;
        int pass=-1;
        for (int level=0;level<(VP_INTERVAL?3:1) && pass<0;level++) {
            vp_prepare((long)VP_PREC<<level);
            pass=vp_check(code,&result);
        }
        summary->checked++;
        if (pass<0) summary->undecided++;
        if (!pass) {
            summary->violations=1;
            memcpy(summary->first,code,VP_PARAMS*sizeof *code);
            summary->first_result=result;
            break;
        }
        for (size_t i=VP_PARAMS;i>0;) {
            --i;
            if (code[i]<vp_hi[i]) { code[i]++; break; }
            code[i]=vp_lo[i];
        }
    }
    vp_release();
    summary->measured_error=vp_measured_error;
    summary->max_error_low=vp_max_error_low;
    summary->max_error_high=vp_max_error_high;
    return 0;
}

static int vp_transfer(int fd, vp_summary *summary, int sending)
{
    unsigned char *data=(unsigned char *)summary;
    size_t remaining=sizeof *summary;
    while (remaining) {
        ssize_t count=sending ? write(fd,data,remaining) : read(fd,data,remaining);
        if (count<0 && errno==EINTR) continue;
        if (count<=0) return 2;
        data+=count;
        remaining-=(size_t)count;
    }
    return 0;
}

static uint64_t vp_boundary(unsigned worker)
{
    /* floor(worker * VP_TOTAL / VP_WORKERS), without overflowing the product. */
    return worker*(VP_TOTAL/VP_WORKERS) + worker*(VP_TOTAL%VP_WORKERS)/VP_WORKERS;
}

static void vp_append(vp_summary *prefix, const vp_summary *chunk)
{
    prefix->checked+=chunk->checked;
    prefix->undecided+=chunk->undecided;
    prefix->measured_error|=chunk->measured_error;
    prefix->max_error_low=fmax(prefix->max_error_low,chunk->max_error_low);
    prefix->max_error_high=fmax(prefix->max_error_high,chunk->max_error_high);
    if (chunk->violations) {
        prefix->violations=chunk->violations;
        memcpy(prefix->first,chunk->first,sizeof prefix->first);
        prefix->first_result=chunk->first_result;
    }
}

static int vp_run(vp_summary *first)
{
    if (VP_WORKERS==1 || VP_TOTAL<UINT64_C(262144)) return vp_sweep(0,VP_TOTAL,first);
    struct { pid_t pid; int fd; } children[VP_WORKERS];
    unsigned started=0;
    int error=0;
    for (unsigned worker=1;worker<VP_WORKERS;worker++) {
        int channel[2];
        if (pipe(channel)!=0) { error=2; break; }
        pid_t child=fork();
        if (child==0) {
            close(channel[0]);
            for (unsigned i=0;i<started;i++) close(children[i].fd);
            vp_summary chunk={0};
            int rc=vp_sweep(vp_boundary(worker),vp_boundary(worker+1),&chunk);
            if (!rc) rc=vp_transfer(channel[1],&chunk,1);
            close(channel[1]);
            _exit(rc);
        }
        close(channel[1]);
        if (child<0) { close(channel[0]); error=2; break; }
        children[started].pid=child;
        children[started].fd=channel[0];
        started++;
    }
    if (!error) error=vp_sweep(0,vp_boundary(1),first);
    /* Drain and reap every started child, even after an error. Append only
       the serial prefix, in domain order regardless of who finished first. */
    for (unsigned i=0;i<started;i++) {
        vp_summary chunk;
        if (vp_transfer(children[i].fd,&chunk,0)) error=2;
        close(children[i].fd);
        int status;
        pid_t waited;
        do { waited=waitpid(children[i].pid,&status,0); } while (waited<0 && errno==EINTR);
        if (waited!=children[i].pid || !WIFEXITED(status) || WEXITSTATUS(status)) error=2;
        if (!error && !first->violations) vp_append(first,&chunk);
    }
    return error;
}

int main(void)
{
    if (strcmp(mpfr_get_version(),"4.2.2") || vp_float_bits(1.0f)!=UINT32_C(0x3f800000))
        return 2;
    vp_summary summary={0};
    if (vp_run(&summary)) return 2;
    printf("{\"checked_count\":%"PRIu64",\"violations\":%"PRIu64",\"undecided\":%"PRIu64",",
           summary.checked,summary.violations,summary.undecided);
    if (summary.measured_error && isfinite(summary.max_error_low) && isfinite(summary.max_error_high))
        printf("\"max_error_envelope\":[\"%a\",\"%a\"],",summary.max_error_low,summary.max_error_high);
    else
        printf("\"max_error_envelope\":null,");
    if (summary.violations) {
        printf("\"counterexample\":{\"input_codes\":[");
        for (size_t i=0;i<(size_t)VP_PARAMS;i++) printf("%s%"PRId64,i?",":"",summary.first[i]);
        printf("],\"input_bits\":[");
        for (size_t i=0;i<(size_t)VP_PARAMS;i++) {
            int64_t code = summary.first[i];
            uint64_t bits = (uint64_t)code;
            if (vp_is_float[i] == 1) bits = vp_get_bits(code);
            if (vp_is_float[i] == 2) bits = vp_get_bits64(code);
            printf("%s\"0x%"PRIx64"\"", i ? "," : "", bits);
        }
        printf("],\"result_bits\":\"0x%"PRIx64"\"}",summary.first_result);
    } else printf("\"counterexample\":null");
    puts("}");
    return ferror(stdout) ? 2 : 0;
}
