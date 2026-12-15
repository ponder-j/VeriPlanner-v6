"""Coq assumption audit for the pinned real-analysis and Gappa environments."""
import re

# Exact, qualified constants in the imported Coq real/uint63 libraries.
# These are dependencies of the generated proofs, not user-configurable axioms.
_APPROVED = frozenset("""
FloatAxioms.Prim2SF_SF2Prim FloatAxioms.Prim2SF_valid FloatAxioms.SF2Prim_Prim2SF
FloatAxioms.abs_spec FloatAxioms.add_spec FloatAxioms.classify_spec FloatAxioms.compare_spec
FloatAxioms.div_spec FloatAxioms.eqb_spec FloatAxioms.frshiftexp_spec FloatAxioms.ldshiftexp_spec
FloatAxioms.ltb_spec FloatAxioms.mul_spec FloatAxioms.next_down_spec FloatAxioms.next_up_spec
FloatAxioms.normfr_mantissa_spec FloatAxioms.of_uint63_spec FloatAxioms.opp_spec
FloatAxioms.sqrt_spec FloatAxioms.sub_spec PArray.array PArray.get PArray.length
PrimFloat.abs PrimFloat.add PrimFloat.classify PrimFloat.compare PrimFloat.div PrimFloat.eqb
PrimFloat.float PrimFloat.frshiftexp PrimFloat.ldshiftexp PrimFloat.ltb PrimFloat.mul
PrimFloat.next_down PrimFloat.next_up PrimFloat.normfr_mantissa PrimFloat.of_uint63 PrimFloat.opp
PrimFloat.sqrt PrimFloat.sub PrimInt63.asr PrimInt63.divs PrimInt63.lesb
Sint63.asr_spec Sint63.div_spec Sint63.leb_spec
ClassicalDedekindReals.sig_forall_dec ClassicalDedekindReals.sig_not_dec
FunctionalExtensionality.functional_extensionality_dep Classical_Prop.classic
PrimInt63.add PrimInt63.addc PrimInt63.addcarryc PrimInt63.addmuldiv
PrimInt63.compare PrimInt63.div PrimInt63.diveucl PrimInt63.diveucl_21
PrimInt63.eqb PrimInt63.head0 PrimInt63.int PrimInt63.land PrimInt63.leb
PrimInt63.lor PrimInt63.lsl PrimInt63.lsr PrimInt63.ltb PrimInt63.lxor
PrimInt63.mod PrimInt63.mul PrimInt63.mulc PrimInt63.sub PrimInt63.subc
PrimInt63.subcarryc PrimInt63.tail0 Uint63.tail0_spec Uint63.subcarryc_def_spec
Uint63.subc_def_spec Uint63.sub_spec Uint63.of_to_Z Uint63.mulc_spec
Uint63.mul_spec Uint63.mod_spec Uint63.lxor_spec Uint63.ltb_spec
Uint63.lsr_spec Uint63.lsl_spec Uint63.lor_spec Uint63.leb_spec
Uint63.land_spec Uint63.head0_spec Uint63.eqb_refl Uint63.eqb_correct
Uint63.diveucl_def_spec Uint63.diveucl_21_spec Uint63.div_spec
Uint63.compare_def_spec Uint63.addmuldiv_def_spec Uint63.addcarryc_def_spec
Uint63.addc_def_spec Uint63.add_spec
""".split())


def monitored(source, *, gappa=False):
    """Append a kernel query to the exact generated theorem in the same compilation."""
    if gappa:
        # Gappa uses universally quantified section variables. After End,
        # l1 must no longer depend on an arbitrary local hypothesis.
        if not source.rstrip().endswith("End Generated_by_Gappa."):
            raise ValueError("missing Gappa proof section")
        target = "l1"
    else:
        targets = re.findall(r"(?m)^\s*(?:Theorem|Lemma|Corollary)\s+([a-zA-Z_]\w*)\b",source)
        if not targets:
            return source  # No successful task can pass without a query.
        target = targets[-1]
    return source + f"\nSet Printing Width 100000.\nPrint Assumptions {target}.\n"


def dependencies(stdout):
    lines = stdout.strip().splitlines()
    if lines == ["Closed under the global context"]:
        return []
    if not lines or lines[0] != "Axioms:" or len(lines) == 1:
        raise ValueError("missing or malformed Print Assumptions output")
    names = []
    for line in lines[1:]:
        if line.startswith(" ") and names:
            continue
        name, sep, _ = line.partition(":")
        name = name.strip()
        if not sep or name not in _APPROVED or name in names:
            raise ValueError(f"unapproved Coq assumption: {name[:128]}")
        names.append(name)
    if not names:
        raise ValueError("empty Coq assumption report")
    return sorted(names)
