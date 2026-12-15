"""Exercise the pinned worker, including native LRAT and negative certificates."""
import json
import subprocess

BIN = ".lake/build/bin/veriplanner-lean-worker"
version = subprocess.check_output([BIN, "--version"], text=True).strip()
if version != "VeriPlannerLeanWorker 4.36.0":
    raise RuntimeError(f"unexpected Lean version: {version}")
cases = [
    ("real", "(a b : Int) (h : a = b) : b = a := by grind", "PROVED"),
    ("bv", "(x : BitVec 32) : x ^^^ x = 0 := by bv_decide", "PROVED"),
    ("bv", "(x : BitVec 4) : (x &&& 3#4) < 4#4 := by bv_decide", "PROVED"),
    ("bv", "(x : BitVec 4) : (x &&& 3#4) < 3#4 := by bv_decide", "UNCLOSED"),
    ("bv", ": False := by sorry", "UNCLOSED"),
    ("bv", ": False := by exact bad\naxiom bad : False", "UNCLOSED"),
    ("bv", ": True := by trivial\naxiom certificate._native.bv_decide.ax_1 : False", "UNCLOSED"),
    ("real", "(x : BitVec 4) : (x &&& 3#4) < 4#4 := by bv_decide", "UNCLOSED"),
    ("asymptotic", "(x : ℝ) (h : 0 < x) : |Real.arctan x - Real.pi / 2| ≤ 1/x := arctan_pos_tail h", "PROVED"),
    ("scaling", "(k : ℤ) (p r : ℝ) : Real.exp (k * Real.log 2 + p + r) = (2:ℝ)^k * Real.exp p * Real.exp r := exp_scaling_identity k p r", "PROVED"),
]
requests = [dict(id=str(i), mode=mode, body="theorem certificate " + statement, timeout_ms=15000)
            for i, (mode, statement, _) in enumerate(cases)]
result = subprocess.run([BIN], input="".join(json.dumps(r) + "\n" for r in requests),
                        capture_output=True, text=True, encoding="utf-8", timeout=120)
if result.returncode:
    raise RuntimeError(result.stderr + result.stdout)
replies = [json.loads(line) for line in result.stdout.splitlines()]
if [(r["id"], r["verdict"]) for r in replies] != [(str(i), v) for i, (_, _, v) in enumerate(cases)]:
    raise RuntimeError(f"unexpected Lean smoke result: {replies}")
if replies[2]["verified_lrat"] != ["certificate._native.bv_decide.ax_1"]:
    raise RuntimeError("smoke test did not trigger the isolated native LRAT recheck")
if "counterexample" not in replies[3]["diagnostic"]:
    raise RuntimeError("SAT counterexample smoke test did not run")
