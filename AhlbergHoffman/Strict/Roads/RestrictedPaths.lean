/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Interfaces.MI
public import AhlbergHoffman.Infra.Shape.Radial
import Mathlib.Data.Fintype.List

/-! # The finite family of confined self-avoiding paths

The region is a deterministic finite
set of vertices. Finiteness follows by encoding the distinct support vertices
as a nodup list in that finite set; no positivity of weights is needed.
-/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.Roads

def RestrictedPath (V : Finset (ℤ × ℤ)) (u v : ℤ × ℤ) : Type :=
  {path : grid.Walk u v // path.IsPath ∧ ∀ x ∈ path.support, x ∈ V}

def restrictedSupport {V : Finset (ℤ × ℤ)} {u v : ℤ × ℤ}
    (path : RestrictedPath V u v) : {l : List V // l.Nodup} :=
  ⟨path.val.support.attachWith (fun x => x ∈ V) path.property.2, by
    apply List.Nodup.of_map (f := Subtype.val)
    simpa only [List.attachWith_map_subtype_val] using path.property.1.support_nodup⟩

theorem restrictedSupport_injective (V : Finset (ℤ × ℤ)) (u v : ℤ × ℤ) :
    Function.Injective (restrictedSupport (V := V) (u := u) (v := v)) := by
  intro path other he
  apply Subtype.ext
  apply SimpleGraph.Walk.support_injective
  have hh := congrArg (fun l : {l : List V // l.Nodup} => l.val.map Subtype.val) he
  simpa only [restrictedSupport, List.attachWith_map_subtype_val] using hh

instance finite_restrictedPath (V : Finset (ℤ × ℤ)) (u v : ℤ × ℤ) :
    Finite (RestrictedPath V u v) :=
  Finite.of_injective _ (restrictedSupport_injective V u v)

instance fintype_restrictedPath (V : Finset (ℤ × ℤ)) (u v : ℤ × ℤ) :
    Fintype (RestrictedPath V u v) := Fintype.ofFinite _

theorem walkCode_injective (u v : ℤ × ℤ) :
    Function.Injective (walkCode (u := u) (v := v)) := by
  intro path other he
  have hsteps : path.darts.map (fun d => d.snd - d.fst) =
      other.darts.map (fun d => d.snd - d.fst) := Encodable.encode_injective he
  clear he
  induction path with
  | nil =>
    cases other with
    | nil => rfl
    | cons hq q =>
      simp only [SimpleGraph.Walk.darts_nil, SimpleGraph.Walk.darts_cons,
        List.map_nil, List.map_cons] at hsteps
      cases hsteps
  | @cons u w v huw path ih =>
    cases other with
    | nil =>
      simp only [SimpleGraph.Walk.darts_nil, SimpleGraph.Walk.darts_cons,
        List.map_nil, List.map_cons] at hsteps
      cases hsteps
    | @cons _ w' _ huw' other =>
      simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.cons.injEq] at hsteps
      have hww : w = w' := by
        have hh := congrArg (fun z : ℤ × ℤ => z + u) hsteps.1
        simpa only [sub_add_cancel] using hh
      subst w'
      congr 1
      exact ih hsteps.2

end AhlbergHoffman.Strict.Roads
