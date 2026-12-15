"""A delayed second prover for a straggling leaf, subject to spare resources."""


def fits(state, routes):
    """Skip optional work on unknown envelopes. Admission still enforces actual caps."""
    if not state.resource_limits:
        return False
    slots, memory = state.resource_limits
    for route in routes:
        if route.action != "verify":
            continue
        envelope = state.reservations.get(route.tool)
        if envelope is None:
            return False
        cpu, ram = envelope
        slots -= cpu
        memory -= ram
    return slots >= 0 and memory >= 0


def review_delay(curve, prior, slice_s, remaining):
    """Check the measured success tail once, reserving time for a fallback."""
    q90 = curve.completion_quantile(0.9)
    expected = 1.15 * q90 if q90 is not None else prior
    # Too little time to overlap useful work. Do not schedule a near-zero timer.
    if remaining < 0.1:
        return None
    return min(max(0.01, expected), slice_s * 0.8, remaining / 3)


def primary_window(curve, prior, slice_s, remaining):
    """Bounded fallback for unknown durations, also used by cold adaptive."""
    return slice_s, review_delay(curve, prior, slice_s, remaining)


def calibrated_window(curve, prior, slice_s, remaining):
    """Give a well-supported primary one observed tail plus a margin before racing.

    Do not extrapolate from a curve with few completions or a heavy censored
    tail. Keep at least a quarter of a tight budget for sequential fallback
    when extending a slice. The engine may still decline overlapping work.
    """
    q90 = curve.completion_quantile(0.9)
    if q90 is None or curve.completions < 2 or remaining < 0.1:
        return primary_window(curve, prior, slice_s, remaining)
    seconds = max(slice_s, min(1.4 * q90, remaining * 0.75, 15.0))
    delay = max(0.01, 1.15 * q90)
    # If the estimated tail lies outside this attempt, let the normal
    # timeout transition select the next route without a premature race.
    return seconds, delay if delay < seconds else None
