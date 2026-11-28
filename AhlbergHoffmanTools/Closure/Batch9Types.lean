/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Lean
public import AhlbergHoffman.Strict.R415.Closure.Main

/-! Print the full existence premises, the i.i.d. hypotheses and the numeric conclusions of the
lemmas `numeric_2`, `numeric_3`, … whose indices are listed in `targets`. It checks the form of
the statements and proves nothing. -/
open Lean Meta
meta section
run_meta do
  let frame : Array Nat := #[2,3,4,28,35,73,111,112,113,114,116,117,118,119,121,122,123,124,136,137,151,169]
  let cone : Array Nat := #[74,76,90,91,92,93,142,143,144,148]
  let modulus : Array Nat := #[102,139]
  let targets := frame ++ cone ++ modulus ++ #[130,131]
  let frameType := (← getConstInfo ``AhlbergHoffman.Strict.R415.Closure.source_frame_exists).type
  let coneType := (← getConstInfo ``AhlbergHoffman.Strict.R415.Closure.source_cone_margin_exists).type
  let modType := (← getConstInfo ``AhlbergHoffman.Strict.R415.Closure.source_extreme_modulus_exists).type
  let mut rows := #[]
  for i in targets do
    let nm := Name.str `AhlbergHoffman.Strict.R415.Closure s!"numeric_{i}"
    let ci ← getConstInfo nm
    let expected := if frame.contains i then some frameType else
      if cone.contains i then some coneType else
      if modulus.contains i then some modType else none
    if let some required := expected then
      match ci.type with
      | .forallE _ dom _ _ =>
        unless ← isDefEq dom required do
          throwError "numeric_{i}: missing verbatim existence premise"
      | _ => throwError "numeric_{i}: expected a leading premise"
    else
      match ci.type with
      | .forallE _ dom _ _ =>
        if ← isDefEq dom coneType then throwError "numeric_{i}: stale cone-margin premise"
      | _ => throwError "numeric_{i}: unexpected non-function"
    let row ← forallTelescope ci.type fun xs body => do
      let mut iid := false
      let mut binders := #[]
      for x in xs do
        let t ← inferType x
        if t.getAppFn.isConstOf ``AhlbergHoffman.IsIIDWeights then iid := true
        let fmt ← withOptions (fun o => o.setBool `pp.fullNames true
          |>.set `pp.maxDepth (256 : Nat)) (ppExpr t)
        binders := binders.push (toJson fmt.pretty)
      unless iid do throwError "numeric_{i}: missing IID hypothesis"
      let goal ← withOptions (fun o => o.setBool `pp.fullNames true
        |>.set `pp.maxDepth (256 : Nat)) (ppExpr body)
      pure <| Json.mkObj [("decl",toJson nm.toString),("iid_binder",toJson iid),
        ("binders",toJson binders),("conclusion",toJson goal.pretty)]
    rows := rows.push row
  for nm in #[`AhlbergHoffman.Strict.R415.Closure.source_extreme_modulus_exists,
      `AhlbergHoffman.Strict.R415.Closure.source_threshold_exists_obligation] do
    let ci ← getConstInfo nm
    let row ← forallTelescope ci.type fun xs body => do
      let mut iid := false
      let mut modPremise := false
      let mut binders := #[]
      for x in xs do
        let t ← inferType x
        if t.getAppFn.isConstOf ``AhlbergHoffman.IsIIDWeights then iid := true
        if ← isDefEq t modType then modPremise := true
        let fmt ← withOptions (fun o => o.setBool `pp.fullNames true
          |>.set `pp.maxDepth (256 : Nat)) (ppExpr t)
        binders := binders.push (toJson fmt.pretty)
      unless iid do throwError "{nm}: missing IID hypothesis"
      if nm == ``AhlbergHoffman.Strict.R415.Closure.source_threshold_exists_obligation then
        unless modPremise do throwError "N188: missing N189 premise"
      else
        unless body.getUsedConstants.contains
            ``AhlbergHoffman.Strict.R415.Closure.sourceExtremeMass &&
            body.getUsedConstants.contains
            ``AhlbergHoffman.Strict.R415.Closure.sourceRequestData do
          throwError "N189: wrong modulus or fine data"
      let goal ← withOptions (fun o => o.setBool `pp.fullNames true
        |>.set `pp.maxDepth (256 : Nat)) (ppExpr body)
      pure <| Json.mkObj [("decl",toJson nm.toString),("iid_binder",toJson iid),
        ("modulus_premise",toJson modPremise),("binders",toJson binders),
        ("conclusion",toJson goal.pretty)]
    rows := rows.push row
  IO.FS.writeFile ".lake/build/batch9-types.json" (Json.arr rows).pretty
  logInfo m!"Batch 9: {rows.size} elaborated targets; 22 frame premises, ten margin premises, three modulus consumers and IID checks passed"
