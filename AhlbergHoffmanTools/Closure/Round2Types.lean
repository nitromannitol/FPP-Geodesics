/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Lean
public import AhlbergHoffman.Strict.R415.Closure.Main
public import AhlbergHoffmanTools.Closure.Round2Consumers

/-! Print the elaborated hypotheses and goals of the statements that use the run conditions. The
conclusions of the public statements are printed separately from the full premises of the lemmas
they use, so a condition that appears only inside such a premise does not pass the check. -/
open Lean Meta
meta section
run_meta do
  let ids := #["O011","O011a","O011b","O011c","O012","O017","O021","O025","O026",
    "O027","O028","O029","O033","O066","O068","P023","P026","P027","I1","I11b"]
  let needRun := #["O011","O011c","O012","O017","O021","O025","O026","O027","O029","O033"]
  let mut rows := #[]
  for file in #["AhlbergHoffman/Strict/R415/Closure/obligations.json",
      "AhlbergHoffman/Strict/R415/Closure/Improvement/obligations-out.json"] do
    let items ← ofExcept ((← ofExcept (Json.parse (← IO.FS.readFile file))).getArr?)
    for item in items do
      let id ← ofExcept (item.getObjValAs? String "id")
      unless ids.contains id do continue
      let nm ← ofExcept (item.getObjValAs? String "decl")
      let name := nm.splitOn "." |>.foldl Name.str .anonymous
      let ci ← getConstInfo name
      let hasIID ← forallTelescope ci.type fun xs _ => do
        for x in xs do
          if (← inferType x).getAppFn.isConstOf ``AhlbergHoffman.IsIIDWeights then return true
        return false
      unless hasIID do throwError "{id}: missing leading IID hypothesis"
      let publicNm := (item.getObjValAs? String "consumer_decl").toOption.getD nm
      let pub ← getConstInfo (publicNm.splitOn "." |>.foldl Name.str .anonymous)
      let literalRun := pub.type.find? fun e => match e with
        | .forallE _ dom _ _ =>
          let names := dom.getUsedConstants
          names.contains ``AhlbergHoffman.Strict.R415.Integrator.Plan.links &&
          names.contains ``AhlbergHoffman.Strict.R415.Integrator.Run.request &&
          names.contains ``AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor &&
          names.contains ``AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold
        | _ => false
      unless !needRun.contains id || literalRun.isSome do
        throwError "{id}: the public goal has no expanded run condition"
      let fmt ← withOptions (fun o => o.setBool `pp.fullNames true
        |>.set `pp.maxDepth (256 : Nat)) (ppExpr pub.type)
      let premiseData ← forallTelescope ci.type fun xs body => do
        let mut binders := #[]
        for x in xs do
          let t ← withOptions (fun o => o.setBool `pp.fullNames true
            |>.set `pp.maxDepth (128 : Nat)) (ppExpr (← inferType x))
          binders := binders.push (toJson t.pretty)
        let goal ← withOptions (fun o => o.setBool `pp.fullNames true
          |>.set `pp.maxDepth (256 : Nat)) (ppExpr body)
        pure (binders,goal.pretty)
      rows := rows.push (Json.mkObj [("id",toJson id),("decl",toJson nm),
        ("public_decl",toJson publicNm),("public_type",toJson fmt.pretty),
        ("iid_binder",toJson hasIID),("expanded_run_condition",toJson literalRun.isSome),
        ("binders",toJson premiseData.1),("conclusion",toJson premiseData.2)])
  unless rows.size == ids.size do throwError "Some round-2 targets are missing from the manifests"
  for nm in #[`AhlbergHoffman.Strict.R415.Closure.moment_min_two,
      `AhlbergHoffman.Strict.R415.Closure.miAllPairsLower_min_two,
      `AhlbergHoffman.Strict.R415.Closure.chi_min_two_le_initialization,
      `AhlbergHoffman.Strict.R415.Closure.gauge_metric_exponents,
      `AhlbergHoffman.Strict.R415.Closure.initialRun,
      `AhlbergHoffman.Strict.R415.Closure.side_of_initialBounds,
      `AhlbergHoffman.Strict.R415.Closure.fine_of_initialBounds,
      `AhlbergHoffman.Strict.R415.Closure.source_run_condition_uniform,
      `AhlbergHoffman.Strict.R415.Closure.RealizedAccess.envelopeWindowStart,
      `AhlbergHoffman.Strict.R415.Closure.RealizedAccess.envelopePeriodDefect,
      `AhlbergHoffman.Strict.R415.Closure.RealizedAccess.envelopeCommonError,
      `AhlbergHoffman.Strict.R415.Closure.RealizedAccess.envelopeMarkedError,
      `AhlbergHoffman.Strict.R415.Closure.RealizedAccess.envelopeWindowDefects,
      `AhlbergHoffman.Strict.R415.Closure.RealizedAccess.envelopeWindowErrors,
      `AhlbergHoffman.Strict.R415.Closure.RealizedAccess.envelopeWindowBound,
      `AhlbergHoffman.Strict.R415.Closure.RealizedAccess.envelopeIncrementConstant,
      `AhlbergHoffman.Strict.R415.Closure.RealizedAccess.envelopeMeanConstant,
      `AhlbergHoffman.Strict.R415.Closure.access_window_bound_moments,
      `AhlbergHoffman.Strict.R415.Closure.access_window_bound_nonneg,
      `AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCoupling.column_link_law] do
    let ci ← getConstInfo nm
    let t ← withOptions (fun o => o.setBool `pp.fullNames true
      |>.set `pp.maxDepth (256 : Nat)) (ppExpr ci.type)
    rows := rows.push (Json.mkObj [("decl",toJson nm.toString),("type",toJson t.pretty)])
  let reduced ← getConstInfo `AhlbergHoffman.Strict.R415.Closure.miAllPairsLower_min_two
  forallTelescope reduced.type fun _ body => do
    unless body.getAppFn.isConstOf ``AhlbergHoffman.Strict.MIAllPairsLower &&
        body.getUsedConstants.contains ``Min.min do
      throwError "The metric input is not MIAllPairsLower at min(p,2)"
  IO.FS.writeFile ".lake/build/round2-types.json" (Json.arr rows).pretty
  logInfo m!"Round 2: {ids.size} obligation types, ten explicit consumer run conditions, twenty adapters/definitions; IID and min(p,2) checks passed"
