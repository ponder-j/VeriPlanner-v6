import Lean
import Lean.Util.CollectAxioms
import Lean.Replay

open Lean

private structure Request where
  id : String
  mode : String
  body : String
  timeout_ms : Nat
  deriving FromJson

private structure Result where
  verdict : String
  axioms : Array String := #[]
  verified_lrat : Array String := #[]
  diagnostic : String := ""
  deriving ToJson

-- Only closed data constructors and the Nat / BitVec literal wrappers from
-- reflection are admissible. Never compile imported IO or caller definitions.
private def isData (base : Environment) (name : Name) : Bool :=
  if !base.isImportedConst name then false
  else if #[`Nat, `OfNat.ofNat, `instOfNatNat, `BitVec.ofNat, `Eq.refl,
      `Std.Tactic.BVDecide.BVPred].contains name then true
  else match base.find? name with
    | some (.ctorInfo c) =>
      #[`Bool, `Std.Tactic.BVDecide.BoolExpr, `Std.Tactic.BVDecide.BVExpr,
        `Std.Tactic.BVDecide.BVPred, `Std.Tactic.BVDecide.Gate,
        `Std.Tactic.BVDecide.BVBinPred, `Std.Tactic.BVDecide.BVBinOp,
        `Std.Tactic.BVDecide.BVUnOp].contains c.induct
    | _ => false

-- Lean 4.36 implements bv_decide using nativeEqTrue. It adds an axiom
-- for a successful LRAT computation. Accept no such assertion by name:
-- reconstruct and re-evaluate the exact checker in the pristine import.
-- This path trusts Lean's native evaluator, not the external SAT solver.
private unsafe def verifyReflection (base : Environment)
    (delta : Std.HashMap Name ConstantInfo) (ax : AxiomVal) : IO Bool := do
  if ax.name.getPrefix != `certificate._native.bv_decide then return false
  if ax.isUnsafe || !ax.levelParams.isEmpty then return false
  let .app (.app (.app (.const `Eq _) (.const `Bool _)) expr) (.const `Bool.true _) := ax.type
    | return false
  let .app (.app (.const `Std.Tactic.BVDecide.Reflect.verifyBVExpr []) (.const lhs [])) (.const rhs []) := expr
    | return false
  let some (.defnInfo bv) := delta[lhs]? | return false
  let some (.defnInfo cert) := delta[rhs]? | return false
  if bv.safety != .safe || cert.safety != .safe then return false
  let .lit (.strVal _) := cert.value | return false
  if bv.value.hasFVar || bv.value.hasMVar || bv.value.hasLooseBVars then return false
  unless bv.value.getUsedConstants.all (isData base) do return false
  unless bv.type.isConstOf `Std.Tactic.BVDecide.BVLogicalExpr &&
      cert.type.isConstOf `String do
    throw <| IO.userError s!"unexpected reflection types {bv.type} {cert.type}"
  let term := mkApp2 (mkConst `Std.Tactic.BVDecide.Reflect.verifyBVExpr) bv.value cert.value
  let computation := Meta.evalExpr Bool (mkConst `Bool) term
  computation.run'.toIO' {fileName := "LRAT", fileMap := FileMap.ofString ""} {env := base}

private unsafe def check (base : Environment) (seq : Nat) (r : Request) : IO Result := do
  unless #["real", "scaling", "asymptotic", "bv"].contains r.mode do
    return { verdict := "ERROR", diagnostic := "unknown mode" }
  unless r.body.startsWith "theorem certificate " do
    return { verdict := "UNCLOSED", diagnostic := "expected one generated certificate" }
  if #["axiom", "sorry", "admit", "unsafe", "run_tac", "run_cmd", "set_option", "#eval",
       "implemented_by", "extern", "opaque"].any (fun word => r.body.contains word) then
    return { verdict := "UNCLOSED", diagnostic := "forbidden proof directive" }
  -- Persistent environments are immutable. Start every command stream from the import,
  -- never from a previous request's final environment.
  let env := base.setMainModule (.str .anonymous s!"Request{seq}")
  let opts := ({} : Options).setBool `Elab.async false
  let (env, msgs) ← Elab.process r.body env opts (some "Goal.lean")
  if msgs.hasErrors then
    let diagnostics ← msgs.toList.mapM (·.toString)
    return { verdict := "UNCLOSED", diagnostic := String.intercalate "\n" diagnostics }
  unless (env.find? `certificate).any (· matches .thmInfo _) do
    return { verdict := "UNCLOSED", diagnostic := "missing theorem certificate" }
  -- Replay just the declarations introduced by this request in a fresh kernel.
  -- The first map holds the shared imports; the second holds the local delta.
  let delta := env.constants.map₂.foldl (init := ({} : Std.HashMap Name ConstantInfo))
    fun acc name ci => acc.insert name ci
  let kernel ← base.toKernelEnv.replay delta
  let env := Environment.ofKernelEnv kernel
  let deps ← (collectAxioms `certificate : CoreM _).toIO'
    { fileName := "Goal.lean", fileMap := FileMap.ofString r.body } { env }
  let ordinary := #[`propext, `Classical.choice, `Quot.sound]
  let mut verified := #[]
  for (name, decl) in delta do
    if let .axiomInfo ax := decl then
      unless r.mode == "bv" && (← verifyReflection base delta ax) do
        return { verdict := "UNCLOSED", diagnostic := "unverified native or custom axiom" }
      verified := verified.push name
  let axioms := deps.map toString
  if deps.all (fun n => ordinary.contains n || verified.contains n) then
    return { verdict := "PROVED", axioms,
             verified_lrat := (deps.filter verified.contains).map toString }
  return { verdict := "UNCLOSED", axioms, diagnostic := "unapproved transitive axiom" }

private def reply (out : IO.FS.Stream) (id : String) (start : Nat) (r : Result) : IO Unit := do
  let elapsed := (← IO.monoMsNow) - start
  let obj := (toJson r).mergeObj (Json.mkObj [("id", toJson id), ("wall_ms", toJson elapsed),
    ("worker_version", toJson s!"VeriPlannerLeanWorker {Lean.versionString}")])
  out.putStrLn obj.compress
  out.flush

unsafe def main (args : List String) : IO UInt32 := do
  if args == ["--version"] then
    IO.println s!"VeriPlannerLeanWorker {Lean.versionString}"
    return 0
  let path ← IO.FS.readFile "/opt/veriplanner-lean/lean-path"
  initSearchPath (← findSysroot) (System.SearchPath.parse path.trimAscii.toString)
  enableInitializersExecution
  let base ← importModules #[{ module := `VeriPlannerPrelude }] {} (loadExts := true)
  let input ← IO.getStdin
  let out ← IO.getStdout
  let mut seq := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let start ← IO.monoMsNow
    match Json.parse line >>= fromJson? (α := Request) with
    | .error err => reply out "" start { verdict := "ERROR", diagnostic := err }
    | .ok r =>
      seq := seq + 1
      let job ← IO.asTask (IO.FS.withIsolatedStreams (check base seq r)) .dedicated
      while !(← IO.hasFinished job) do
        if (← IO.monoMsNow) - start >= r.timeout_ms then
          reply out r.id start { verdict := "ERROR", diagnostic := "timeout" }
          IO.Process.exit 124
        IO.sleep 2
      match job.get with
      | .ok (_, result) => reply out r.id start result
      | .error err => reply out r.id start { verdict := "ERROR", diagnostic := toString err }
  return 0
