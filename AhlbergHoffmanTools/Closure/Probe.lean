/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Lean
public import AhlbergHoffman.Strict.Statements.Main.Contraction
public import AhlbergHoffman.Strict.R415.Closure.Main

/-! The generated probe reads complete compiled values, including module-system
private parts. Imports alone are not used as proof dependency edges. -/

open Lean Meta
meta section

private def nameFromParts (ps : List String) : Name := ps.foldl Name.str .anonymous

private def privateModule? (n : Name) : Option Name := do
  let ps := n.toString.splitOn "."
  if ps.head? != some "_private" then none else
    let ms := ps.drop 1 |>.takeWhile (fun p => p.toNat?.isNone)
    if ms.isEmpty then none else some (nameFromParts ms)

private def moduleFor? (env : Environment) (n : Name) : Option Name := Id.run do
  let mut k := n
  while k != .anonymous do
    if let some i := env.getModuleIdxFor? k then
      return some env.header.moduleNames[i.toNat]!
    k := k.getPrefix
  return privateModule? n

private unsafe def closureProbe (env : Environment) (root : Name) : IO Json := do
  let mut loaded : Std.HashSet Name := {}
  let mut values : Std.HashMap Name ConstantInfo := {}
  -- The compacted regions returned by `readModuleData` and `readModuleDataParts` are deliberately
  -- never freed (`CompactedRegion.free` is not called): the loaded constants point into them.
  let mut indexedAll := false
  let mut seen : Std.HashSet Name := {}
  let mut todo := #[root]
  let mut holes : Array String := #[]
  let mut missing : Array String := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if !values.contains n then
      if let some m := moduleFor? env n then
        if !loaded.contains m then
          let p ← findOLean m
          let privatePart := System.FilePath.mk (p.toString ++ ".private")
          let parts ← if ← privatePart.pathExists then
            readModuleDataParts #[p, System.FilePath.mk (p.toString ++ ".server"), privatePart]
          else do
            let part ← readModuleData p
            pure #[part]
          if parts.isEmpty then throw (IO.userError s!"No data for {m}")
          for (part, _) in parts do
            for ci in part.constants do values := values.insert ci.name ci
          loaded := loaded.insert m
    if !values.contains n && (env.find? n).isNone && !indexedAll then
      -- Private proof terms may refer to names omitted from the public
      -- environment's name-to-module index. Index the remaining imported
      -- modules once; omission is never interpreted as a closed proof.
      let mut moduleTodo := env.header.moduleNames
      -- The private parts have imports omitted from the public import DAG.
      -- Include those imports recursively before resolving hidden names.
      for m in loaded.toArray do
        let p ← findOLean m
        let priv := System.FilePath.mk (p.toString ++ ".private")
        if ← priv.pathExists then
          let parts ← readModuleDataParts #[p, System.FilePath.mk (p.toString ++ ".server"), priv]
          for (part, _) in parts do
            for i in part.imports do moduleTodo := moduleTodo.push i.module
      while !moduleTodo.isEmpty do
        let m := moduleTodo.back!
        moduleTodo := moduleTodo.pop
        if loaded.contains m then continue
        let p ← findOLean m
        let privatePart := System.FilePath.mk (p.toString ++ ".private")
        let parts ← if ← privatePart.pathExists then
          readModuleDataParts #[p, System.FilePath.mk (p.toString ++ ".server"), privatePart]
        else do
          let part ← readModuleData p
          pure #[part]
        for (part, _) in parts do
          for ci in part.constants do values := values.insert ci.name ci
          for i in part.imports do moduleTodo := moduleTodo.push i.module
        loaded := loaded.insert m
      indexedAll := true
    let ci? := values[n]? |>.orElse (fun _ => env.find? n)
    let some ci := ci? | missing := missing.push n.toString; continue
    for k in ci.type.getUsedConstants do todo := todo.push k
    if let some v := ci.value? (allowOpaque := true) then
      let refs := v.getUsedConstants
      if refs.contains ``sorryAx then holes := holes.push n.toString
      for k in refs do todo := todo.push k
  let sortedHoles := holes.qsort (· < ·)
  let sortedMissing := missing.qsort (· < ·)
  return Json.mkObj [
    ("frozen_type_match", toJson true), ("root", toJson root.toString), ("visited", toJson seen.size),
    ("modules", toJson loaded.size), ("sorry", toJson sortedHoles), ("missing", toJson sortedMissing),
    ("closure_constants", toJson (seen.toArray.filterMap fun n =>
      if n.toString.startsWith "AhlbergHoffman.Strict.R415.Closure." then some n.toString else none))]

run_meta do
  let actual ← getConstInfo ``AhlbergHoffman.Strict.R415.Closure.contraction_property_closure
  let frozen ← getConstInfo ``AhlbergHoffman.Strict.contraction_property
  unless ← isDefEq actual.type frozen.type do
    throwError "The closure root does not have the frozen theorem type"
  let result ← closureProbe (← getEnv)
    ``AhlbergHoffman.Strict.R415.Closure.contraction_property_closure
  IO.FS.writeFile ".lake/build/closure-probe.json" result.pretty
  logInfo m!"Closure probe wrote .lake/build/closure-probe.json"
