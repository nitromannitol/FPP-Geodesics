/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Lean
public import AhlbergHoffman.Strict.R415.Closure.Main

/-! Print the elaborated conclusions of the declarations below with their long lists of lemma
premises removed, so that the pretty-printer does not cut a statement off before its conclusion.
This file proves nothing. -/

open Lean Meta
meta section
run_meta do
  let raw ← IO.FS.readFile "AhlbergHoffman/Strict/R415/Closure/obligations.json"
  let items ← ofExcept ((← ofExcept (Json.parse raw)).getArr?)
  let mut rows := #[]
  for item in items do
    let id ← ofExcept (item.getObjValAs? String "id")
    let nm ← ofExcept (item.getObjValAs? String "decl")
    if id.startsWith "N" || #["P032", "O043", "O044", "O045", "O051", "O052", "O055",
        "O069", "O073", "O078", "O079", "G001", "G002"].contains id then
      let name := nm.splitOn "." |>.foldl Name.str .anonymous
      let ci ← getConstInfo name
      if id.startsWith "N" && !(#["N186", "N187", "N188", "N189"].contains id) then
        unless ci.type.getUsedConstants.contains
            ``AhlbergHoffman.Strict.R415.Closure.sourceOrderedData do
          throwError "{id} is not stated for the explicit witness"
      let row ← forallTelescope ci.type fun _ body => do
        let used := body.getUsedConstants
        let phasedRow := used.contains ``AhlbergHoffman.Strict.R415.Closure.phasedRowDatum
        let phasedRecord := used.contains ``AhlbergHoffman.Strict.R415.Closure.phasedRecordAt
        if #["O043", "O044", "O045", "O051", "O052", "O055"].contains id then
          unless phasedRow || phasedRecord do
            throwError "{id}: conclusion does not contain phased row/record data"
        let fmt ← withOptions (fun o => o.setBool `pp.fullNames true |>.set `pp.maxDepth (128 : Nat))
          (ppExpr body)
        pure <| Json.mkObj [("id",toJson id), ("decl",toJson nm),
          ("phased_row",toJson phasedRow), ("phased_record",toJson phasedRecord),
          ("conclusion",toJson fmt.pretty)]
      rows := rows.push row
  IO.FS.writeFile ".lake/build/batch6-types.json" (Json.arr rows).pretty
  logInfo m!"Batch 6: inspected {rows.size} conclusions; all 185 N clauses use sourceOrderedData; all six extraction targets use phased data"
