/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Lean
public import AhlbergHoffman.Strict.R415.Closure.Main
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J4.O024a
public import AhlbergHoffman.Strict.R415.Closure.Ports.All

open Lean Meta
meta section
run_meta do
  let mut rows := #[]
  for file in #["AhlbergHoffman/Strict/R415/Closure/obligations.json",
      "AhlbergHoffman/Strict/R415/Closure/Improvement/obligations-out.json"] do
    let raw ← IO.FS.readFile file
    let json ← ofExcept (Json.parse raw)
    let items ← ofExcept json.getArr?
    for item in items do
      let id ← ofExcept (item.getObjValAs? String "id")
      let name ← ofExcept (item.getObjValAs? String "decl")
      let n := name.splitOn "." |>.foldl Name.str .anonymous
      let ci ← getConstInfo n
      let fmt ← withOptions (fun o => o.setBool `pp.fullNames true
        |>.setBool `pp.coercions.types true |>.setBool `pp.funBinderTypes true
        |>.setBool `pp.piBinderNames true |>.setBool `pp.numericTypes true
        |>.setBool `pp.proofs true) (ppExpr ci.type)
      let hasIID ← forallTelescope ci.type fun xs _ => do
        for x in xs do
          let t ← inferType x
          if t.getAppFn.isConstOf ``AhlbergHoffman.IsIIDWeights then return true
        return false
      let own := !(id.startsWith "I" || id.startsWith "U")
      unless !own || hasIID do
        throwError "Own obligation {id} has no IsIIDWeights binder: {n}"
      let lawNames := #[``AhlbergHoffman.Strict.R415.Integrator.Run.Q,
        ``MeasureTheory.integral, ``MeasureTheory.Integrable, ``MeasureTheory.Measure.map,
        `MeasureTheory.ae, ``Filter.EventuallyEq]
      let lawLevel := ci.type.getUsedConstants.any (fun n => lawNames.contains n)
      unless !lawLevel || hasIID do
        throwError "Law-level obligation {id} has no leading IsIIDWeights binder: {n}"
      rows := rows.push (Json.mkObj [("id",toJson id),("name",toJson name),
        ("type",toJson fmt.pretty),("has_iid_binder",toJson hasIID),
        ("law_level",toJson lawLevel)])
  IO.FS.writeFile ".lake/build/closure-types-phased.json" (Json.arr rows).pretty
  logInfo m!"Inspected {rows.size} elaborated types; every own obligation has a leading IsIIDWeights binder; no law-level violations"
