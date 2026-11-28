/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.RestrictedPaths
import AhlbergHoffman.Infra.Shape.Cylinder
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Max

/-! # The measurable first minimum in a finite deterministic region

The tie order is exactly the
relative-step `walkCode`. It makes sense with atoms and zero weights.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace AhlbergHoffman.Strict.Roads

def IsRestrictedMinimum {V : Finset (ℤ × ℤ)} {u v : ℤ × ℤ} (ω : Config)
    (path : RestrictedPath V u v) : Prop :=
  (∀ other : RestrictedPath V u v, walkCost ω path.val ≤ walkCost ω other.val) ∧
    ∀ other : RestrictedPath V u v, walkCost ω other.val = walkCost ω path.val →
      walkCode path.val ≤ walkCode other.val

theorem exists_restrictedMinimum (V : Finset (ℤ × ℤ)) (u v : ℤ × ℤ)
    [Nonempty (RestrictedPath V u v)] (ω : Config) :
    ∃ path : RestrictedPath V u v, IsRestrictedMinimum ω path := by
  let key (path : RestrictedPath V u v) : ℝ≥0 ×ₗ ℕ :=
    toLex (walkCost ω path.val, walkCode path.val)
  obtain ⟨path, _, hp⟩ := Finset.univ.exists_min_image key Finset.univ_nonempty
  refine ⟨path, ?_, ?_⟩
  · intro other
    rcases Prod.Lex.le_iff.1 (hp other (Finset.mem_univ _)) with hlt | ⟨he, _⟩
    · exact hlt.le
    · exact he.le
  · intro other he
    rcases Prod.Lex.le_iff.1 (hp other (Finset.mem_univ _)) with hlt | ⟨_, hc⟩
    · exact False.elim (ne_of_lt hlt he.symm)
    · exact hc

theorem IsRestrictedMinimum.unique {V : Finset (ℤ × ℤ)} {u v : ℤ × ℤ} {ω : Config}
    {path other : RestrictedPath V u v} (hp : IsRestrictedMinimum ω path)
    (hq : IsRestrictedMinimum ω other) : path = other := by
  have he := le_antisymm (hp.1 other) (hq.1 path)
  have hc := le_antisymm (hp.2 other he.symm) (hq.2 path he)
  exact Subtype.ext (walkCode_injective u v hc)

def restrictedMinimum (V : Finset (ℤ × ℤ)) (u v : ℤ × ℤ)
    [Nonempty (RestrictedPath V u v)] (ω : Config) : RestrictedPath V u v :=
  Classical.choose (exists_restrictedMinimum V u v ω)

theorem restrictedMinimum_spec (V : Finset (ℤ × ℤ)) (u v : ℤ × ℤ)
    [Nonempty (RestrictedPath V u v)] (ω : Config) :
    IsRestrictedMinimum ω (restrictedMinimum V u v ω) :=
  Classical.choose_spec (exists_restrictedMinimum V u v ω)

theorem measurableSet_isRestrictedMinimum {V : Finset (ℤ × ℤ)} {u v : ℤ × ℤ}
    (path : RestrictedPath V u v) : MeasurableSet {ω | IsRestrictedMinimum ω path} := by
  have he : {ω | IsRestrictedMinimum ω path} =
      (⋂ other : RestrictedPath V u v, {ω | walkCost ω path.val ≤ walkCost ω other.val}) ∩
        ⋂ other : RestrictedPath V u v, {ω | walkCost ω other.val = walkCost ω path.val →
          walkCode path.val ≤ walkCode other.val} := by
    ext ω
    simp only [IsRestrictedMinimum, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  rw [he]
  refine (MeasurableSet.iInter fun other => measurableSet_le
    (Shape.measurable_walkCost _) (Shape.measurable_walkCost _)).inter ?_
  apply MeasurableSet.iInter
  intro other
  by_cases hc : walkCode path.val ≤ walkCode other.val
  · simp only [hc, implies_true, ofPred_true, MeasurableSet.univ]
  · simpa only [hc, imp_false, compl_ofPred] using
      (measurableSet_eq_fun (Shape.measurable_walkCost other.val)
        (Shape.measurable_walkCost path.val)).compl

theorem measurableSet_restrictedMinimum_eq (V : Finset (ℤ × ℤ)) (u v : ℤ × ℤ)
    [Nonempty (RestrictedPath V u v)] (path : RestrictedPath V u v) :
    MeasurableSet {ω | restrictedMinimum V u v ω = path} := by
  have he : {ω | restrictedMinimum V u v ω = path} = {ω | IsRestrictedMinimum ω path} := by
    ext ω
    constructor
    · intro hω
      rw [← hω]
      exact restrictedMinimum_spec V u v ω
    · intro hω
      exact (restrictedMinimum_spec V u v ω).unique hω
  rw [he]
  exact measurableSet_isRestrictedMinimum path

end AhlbergHoffman.Strict.Roads
