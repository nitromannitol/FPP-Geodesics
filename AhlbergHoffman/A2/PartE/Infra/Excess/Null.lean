/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Infra.Excess.Resampling

/-!
# The excess of the canonical ray diverges almost surely

The excess is written as the explicit
`EReal` supremum `Φ_{x,P₁}(ω) = sup_m sup_{ρ ∈ Cyl_x(P₁; ω)} (T(x, g_m) - B_ρ(x, g_m))`, `g = G_a(ω)(x)`.

* The event `E⁺_{x,P₁}` (metric, `G_a(x)` a ray, `P₁` not the prefix of
  `G_a(x)`, `Cyl_x(P₁) ≠ ∅`) is Borel (proved in `Excess/Resampling`);
* `ae_iSup_rayExcess_eq_top`: almost surely on `E⁺_{x,P₁}` the excess is `+∞`; the bands
  `E⁺ ∩ {jδ/2 ≤ Φ ≤ (j+1)δ/2}` are null (`excessNull_measure_band_eq_zero`) and cover `E⁺ ∩ {Φ < ∞}`;
* `ae_forall_iSup_rayExcess_eq_top`: simultaneously for all roots and all prefixes.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AhlbergHoffman AhlbergHoffman.A2 AhlbergHoffman.A2.PartD

namespace AhlbergHoffman.A2.PartE

/-- Almost surely, if `P₁` is not the prefix of `G_a(x)` and its cylinder is nonempty, the excess
`Φ_{x,P₁} = sup_m sup_{ρ ∈ Cyl_x(P₁)} (T(x, g_m) - B_ρ(x, g_m))` is `+∞`. -/
theorem ae_iSup_rayExcess_eq_top (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Ga : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {a : Plane →L[ℝ] ℝ}
    (hGa : IsCanonicalFamily P Ga a) (x : ℤ × ℤ) (P₁ : List (ℤ × ℤ)) :
    ∀ᵐ ω ∂P, pathPrefix (Ga ω x) P₁.length ≠ P₁ → (cyl ω x P₁).Nonempty →
      ⨆ (m : ℕ) (ρ : ℕ → ℤ × ℤ) (_ : ρ ∈ cyl ω x P₁),
        ((rayExcess ω x (Ga ω x m) ρ : ℝ) : EReal) = ⊤ := by
  obtain ⟨t, δ, γ, -, hδ, hγ, hlow, hheavy⟩ := hP.downwardFiniteEnergy
  have hnull : ∀ j : ℕ, P (excessNull_band Ga x P₁ ((j : ℝ) * δ / 2) δ) = 0 := fun j =>
    excessNull_measure_band_eq_zero P hP hGa hδ hγ hlow hheavy x P₁ ((j : ℝ) * δ / 2)
  have hae : ∀ᵐ ω ∂P, ∀ j : ℕ, ω ∉ excessNull_band Ga x P₁ ((j : ℝ) * δ / 2) δ := by
    rw [ae_all_iff]
    intro j
    exact measure_eq_zero_iff_ae_notMem.1 (hnull j)
  filter_upwards [hae, ae_isMetricConfig P hP, hGa.1.2.1] with ω hband hm hr hne hcyl
  by_contra htop
  obtain ⟨ρ₀, hρ₀⟩ := hcyl
  set Φ := excessNull_phi Ga x P₁ ω with hΦ
  have hΦ0 : ((0 : ℝ) : EReal) ≤ Φ :=
    (EReal.coe_le_coe_iff.2 (rayExcess_nonneg (z := Ga ω x 0) hρ₀.1)).trans
      (le_iSup_of_le 0 (le_iSup_of_le ρ₀ (le_iSup_of_le hρ₀ le_rfl)))
  have hΦbot : Φ ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) hΦ0
  have hΦeq : Φ = ((Φ.toReal : ℝ) : EReal) := (EReal.coe_toReal htop hΦbot).symm
  set φ := Φ.toReal with hφ
  have hφ0 : 0 ≤ φ := EReal.coe_le_coe_iff.1 (hΦ0.trans_eq hΦeq)
  set j : ℕ := ⌊2 * φ / δ⌋₊ with hj
  have hj1 : (j : ℝ) ≤ 2 * φ / δ := Nat.floor_le (by positivity)
  have hj2 : 2 * φ / δ < j + 1 := Nat.lt_floor_add_one _
  have hj1' : (j : ℝ) * δ / 2 ≤ φ := by
    rw [le_div_iff₀ hδ] at hj1
    linarith
  have hj2' : φ ≤ (j : ℝ) * δ / 2 + δ / 2 := by
    rw [div_lt_iff₀ hδ] at hj2
    linarith
  refine hband j ⟨⟨hm, hr x, hne, ⟨ρ₀, hρ₀⟩⟩, ?_, ?_⟩
  · rw [← hΦ, hΦeq]
    exact EReal.coe_le_coe_iff.2 hj1'
  · rw [← hΦ, hΦeq]
    exact EReal.coe_le_coe_iff.2 hj2'

/-- The same, simultaneously for all roots and all prefixes. -/
theorem ae_forall_iSup_rayExcess_eq_top (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Ga : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {a : Plane →L[ℝ] ℝ}
    (hGa : IsCanonicalFamily P Ga a) :
    ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (P₁ : List (ℤ × ℤ)), pathPrefix (Ga ω x) P₁.length ≠ P₁ →
      (cyl ω x P₁).Nonempty →
      ⨆ (m : ℕ) (ρ : ℕ → ℤ × ℤ) (_ : ρ ∈ cyl ω x P₁),
        ((rayExcess ω x (Ga ω x m) ρ : ℝ) : EReal) = ⊤ := by
  rw [ae_all_iff]
  intro x
  rw [ae_all_iff]
  intro P₁
  exact ae_iSup_rayExcess_eq_top P hP hGa x P₁

end AhlbergHoffman.A2.PartE
