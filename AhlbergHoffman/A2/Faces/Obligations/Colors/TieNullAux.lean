/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Core.Colors
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Auxiliary lemmas for `volume_offsetTies_eq_zero`

The tie set of one vertex lies in three lines of the offset plane, and each line is Lebesgue-null.
-/

public section

open MeasureTheory

namespace AhlbergHoffman.A2.Faces

/-- If no two of the three scores at a vertex coincide, one of them is the strict maximum. -/
theorem tieNull_exists_strict_of_ne (S : Fin 3 → ℤ × ℤ → ℝ) (w : ℤ × ℤ)
    (h01 : S 0 w ≠ S 1 w) (h12 : S 1 w ≠ S 2 w) (h02 : S 0 w ≠ S 2 w) :
    ∃ i : Fin 3, IsStrictColor S i w := by
  have key : ∀ i : Fin 3, (∀ j : Fin 3, j ≠ i → S j w < S i w) → ∃ i : Fin 3, IsStrictColor S i w :=
    fun i h => ⟨i, h⟩
  rcases lt_or_gt_of_ne h01 with h1 | h1 <;> rcases lt_or_gt_of_ne h12 with h2 | h2 <;>
    rcases lt_or_gt_of_ne h02 with h3 | h3 <;>
    first
    | (exfalso; linarith)
    | (refine key 0 ?_; intro j hj; fin_cases j <;> simp at hj ⊢ <;> linarith)
    | (refine key 1 ?_; intro j hj; fin_cases j <;> simp at hj ⊢ <;> linarith)
    | (refine key 2 ?_; intro j hj; fin_cases j <;> simp at hj ⊢ <;> linarith)

/-- The vertical line `{p | p.1 = c}` of the plane is Lebesgue-null. -/
theorem tieNull_volume_fst_eq (c : ℝ) : volume {p : ℝ × ℝ | p.1 = c} = 0 := by
  have : {p : ℝ × ℝ | p.1 = c} = ({c} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
    ext p; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod]
  simp

/-- The horizontal line `{p | p.2 = c}` of the plane is Lebesgue-null. -/
theorem tieNull_volume_snd_eq (c : ℝ) : volume {p : ℝ × ℝ | p.2 = c} = 0 := by
  have : {p : ℝ × ℝ | p.2 = c} = (Set.univ : Set ℝ) ×ˢ ({c} : Set ℝ) := by
    ext p; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod]
  simp

/-- The antidiagonal line `{p | p.1 + p.2 = c}` of the plane is Lebesgue-null. -/
theorem tieNull_volume_add_eq (c : ℝ) : volume {p : ℝ × ℝ | p.1 + p.2 = c} = 0 := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 = c} :=
    measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hm]
  refine Filter.Eventually.of_forall fun x => ?_
  have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = c} = {c - x} := by
    ext y; simp [eq_sub_iff_add_eq']
  simp [this]

end AhlbergHoffman.A2.Faces
