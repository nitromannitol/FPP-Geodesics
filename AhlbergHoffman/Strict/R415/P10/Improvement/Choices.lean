/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic

/-! # Ordered numerical choices in the contraction argument

`D` is chosen from structural bounds
before `s` and `ε`. Transition caps follow `δ`; the lower cap follows those
transition caps. The branch `C₀ = 0` is handled without division by `C₀`.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace AhlbergHoffman.Strict.R415.P10

theorem exists_structural_dilation (CTr ROut : ℝ) :
    ∃ D : ℕ+, 1000*CTr ≤ (D : ℝ) ∧ ROut ≤ 10*(D : ℝ) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (1000*CTr) (max (ROut/10) 0))
  have hmpos : 0 < m := by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hm
  refine ⟨⟨m,hmpos⟩,(le_max_left _ _).trans hm.le,?_⟩
  have hh := ((le_max_left _ _).trans (le_max_right _ _)).trans hm.le
  change ROut ≤ 10*(m : ℝ)
  linarith only [hh]

/-- Every later endpoint neighborhood is still available after fixing D.
The rational s can be made as small as any supplied positive η. -/
theorem exists_small_contraction_parameters (D : ℕ+) (C₁ η : ℝ)
    (hC : 0 ≤ C₁) (hη : 0 < η) :
    ∃ s : ℚ, 0 < s ∧ (s : ℝ) < min η (1/10) ∧
      ∃ ε : ℝ, 0 < ε ∧ (D : ℝ)*C₁*s < 1/4 ∧ (D : ℝ)*ε < 1/4 ∧
        0 < (D : ℝ)*(C₁*s+ε) ∧ (D : ℝ)*(C₁*s+ε) < 1/2 := by
  have hD : (0 : ℝ) < D := by positivity
  have hden : 0 < 8*(D : ℝ)*(C₁+1) := by positivity
  have hlim : 0 < min (min η (1/10)) (1/(8*(D : ℝ)*(C₁+1))) :=
    lt_min (lt_min hη (by norm_num)) (one_div_pos.2 hden)
  obtain ⟨s,hs₀,hs⟩ := exists_rat_btwn hlim
  have hsr : (0 : ℝ) < s := hs₀
  have hsq : 0 < s := by exact_mod_cast hs₀
  have hs' := lt_of_lt_of_le hs (min_le_right _ _)
  have hbound : 8*(D : ℝ)*(C₁+1)*(s : ℝ) < 1 := by
    have hh := (lt_div_iff₀ hden).1 hs'
    nlinarith only [hh]
  let ε := 1/(8*(D : ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hDε : (D : ℝ)*ε = 1/8 := by dsimp [ε]; field_simp
  have hprod : 0 ≤ (D : ℝ)*C₁*(s : ℝ) := mul_nonneg (mul_nonneg hD.le hC) hsr.le
  have hsmall : (D : ℝ)*C₁*(s : ℝ) < 1/8 := by
    nlinarith only [hbound,mul_pos hD hsr]
  refine ⟨s,hsq,hs.trans_le (min_le_left _ _),ε,hε,by linarith only [hsmall],?_,?_,?_⟩
  · linarith only [hDε]
  · rw [mul_add]
    exact add_pos_of_nonneg_of_pos (by simpa only [mul_assoc] using hprod) (mul_pos hD hε)
  · rw [mul_add]
    linarith only [hsmall,hDε]

/-- The three error contributions in the replacement inequality. -/
theorem replacement_error_le {ε L C₀ δ A p H ζ M₀ : ℝ}
    (hA : 0 ≤ A) (hp : p ≤ C₀/M₀)
    (hfail : 2*(L+1)*C₀*δ ≤ ε/3) (hcap : A*(C₀/M₀) ≤ ε/3)
    (hζ : (H+1)*ζ ≤ ε/3) :
    2*(L+1)*C₀*δ+A*p+(H+1)*ζ ≤ ε := by
  have hh := mul_le_mul_of_nonneg_left hp hA
  linarith only [hh,hfail,hcap,hζ]

end AhlbergHoffman.Strict.R415.P10
