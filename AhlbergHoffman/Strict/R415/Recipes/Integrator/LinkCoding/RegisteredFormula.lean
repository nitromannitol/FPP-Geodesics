/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.ComparisonFrame
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.Averaging

/-! # The two-label formula for arbitrary bounded registrations

The parameter may choose either closest row at a tie, separately at every label.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

open AhlbergHoffman.Strict.R415.Integrator

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

theorem exists_two_steps {u v : ℤ × ℤ} (h : |u.1-v.1| + |u.2-v.2| ≤ 2) :
    ∃ t : ℤ × ℤ, |u.1-t.1| + |u.2-t.2| ≤ 1 ∧ |t.1-v.1| + |t.2-v.2| ≤ 1 := by
  have hx := le_abs_self (u.1-v.1)
  have hx' := neg_le_abs (u.1-v.1)
  have hy := le_abs_self (u.2-v.2)
  have hy' := neg_le_abs (u.2-v.2)
  by_cases h1 : |u.1-v.1| ≤ 1
  · by_cases h2 : |u.2-v.2| ≤ 1
    · exact ⟨(v.1,u.2), by simpa only [sub_self,abs_zero,add_zero] using h1,
        by simpa only [sub_self,abs_zero,zero_add] using h2⟩
    · have he : u.1=v.1 := by omega
      by_cases hd : u.2 ≤ v.2
      · refine ⟨(u.1,u.2+1),?_,?_⟩ <;>
          simp only [he,sub_self,abs_zero,zero_add,abs_le] <;> omega
      · refine ⟨(u.1,u.2-1),?_,?_⟩ <;>
          simp only [he,sub_self,abs_zero,zero_add,abs_le] <;> omega
  · have he : u.2=v.2 := by omega
    by_cases hd : u.1 ≤ v.1
    · refine ⟨(u.1+1,u.2),?_,?_⟩ <;>
        simp only [he,sub_self,abs_zero,add_zero,abs_le] <;> omega
    · refine ⟨(u.1-1,u.2),?_,?_⟩ <;>
        simp only [he,sub_self,abs_zero,add_zero,abs_le] <;> omega

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
