/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.PatchMean
public import AhlbergHoffman.Strict.Roads.LatticePeriods
import AhlbergHoffman.Strict.MI.Rate.Lattice

/-! # A fixed subdivision giving the confined patch estimate

The subdivision is chosen before
`n`. The escape threshold is the integer part of a fixed positive multiple
of `n`; all direction and frame constants are fixed before the limit.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Roads

theorem exists_patch_subdivision_bound {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ)
    (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) {ρ L : ℝ} (hρ : 0 < ρ) (m₀ : ℕ := 1) :
    ∃ m : ℕ+, m₀ ≤ (m : ℕ) ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (d : Plane) (z : ℤ × ℤ), d ≠ 0 → planeL1 d ≤ L →
        toPlane z = ((n : ℝ) / m) • d →
        ∃ hV : Nonempty (RestrictedPath (obliqueBall frame 0 (ρ * n)) 0 z),
          letI := hV
          Integrable (fun ω => (restrictedCost (obliqueBall frame 0 (ρ * n)) 0 z ω : ℝ)) P ∧
          (∫ ω, (restrictedCost (obliqueBall frame 0 (ρ * n)) 0 z ω : ℝ) ∂P) - μ.1 (toPlane z) ≤
            C * (n : ℝ) ^ max (chi p) ((3 - p) / 2) := by
  obtain ⟨K, hK, hbound⟩ := exists_patch_mean_bound hPF hp hp₂ hMoment hAtom hμ
  let M := ‖frame.toContinuousLinearMap‖
  have hM : 0 ≤ M := norm_nonneg _
  let a := ρ / (4 * (M + 1))
  have ha : 0 < a := div_pos hρ (by positivity)
  have hMa : M * (2 * a) ≤ ρ := by
    dsimp only [a]
    rw [show M * (2 * (ρ / (4 * (M + 1)))) = (2 * M * ρ) / (4 * (M + 1)) by ring]
    apply (div_le_iff₀ (show 0 < 4 * (M + 1) by positivity)).2
    nlinarith only [hM, hρ]
  let b := min (a / (K + 1)) (ρ / (2 * (M + 1)))
  have hb : 0 < b := lt_min (div_pos ha (by positivity)) (div_pos hρ (by positivity))
  have hKb : K * b ≤ a := by
    have hh := (le_div_iff₀ (show 0 < K + 1 by positivity)).1
      (show b ≤ a / (K + 1) from min_le_left _ _)
    change b * (K + 1) ≤ a at hh
    nlinarith only [hh, hb]
  have hMb : M * b ≤ ρ / 2 := by
    have hh := (le_div_iff₀ (show 0 < 2 * (M + 1) by positivity)).1
      (show b ≤ ρ / (2 * (M + 1)) from min_le_right _ _)
    change b * (2 * (M + 1)) ≤ ρ at hh
    nlinarith only [hh, hb]
  obtain ⟨m, hm'⟩ := exists_nat_gt (max (m₀ : ℝ) (max 0 (L / b)))
  have hm : max 0 (L / b) < (m : ℝ) := (le_max_right _ _).trans_lt hm'
  have hm₀ : m₀ ≤ m := by exact_mod_cast ((le_max_left _ _).trans hm'.le)
  have hmpos : 0 < m := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hm)
  let m' : ℕ+ := ⟨m, hmpos⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hLm : L ≤ b * m := by
    have hh := (div_lt_iff₀ hb).1 (lt_of_le_of_lt (le_max_right _ _) hm)
    linarith only [hh]
  obtain ⟨C, hC, hCbound⟩ := hbound a b ha hb
  refine ⟨m', hm₀, C, hC, ?_⟩
  have hnlarge : ∀ᶠ n : ℕ in atTop, max (1 / a) (18 * M / ρ) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hCbound, hnlarge, eventually_ge_atTop (1 : ℕ)] with n hn hnlarge hn1 d z hd hLd hz
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have han : 1 ≤ a * (n : ℝ) := by
    have hh := (div_le_iff₀ ha).1 ((le_max_left _ _).trans hnlarge)
    linarith only [hh]
  have hMn : 9 * M ≤ (ρ / 2) * (n : ℝ) := by
    have hh := (div_le_iff₀ hρ).1 ((le_max_right _ _).trans hnlarge)
    linarith only [hh]
  have hz0 : z ≠ 0 := by
    intro he
    have hzero : toPlane (0 : ℤ × ℤ) = 0 := Shape.toPlane_zero
    have hh : ((n : ℝ) / (m' : ℝ)) • d = 0 := hz.symm.trans (he ▸ hzero)
    exact hd ((smul_eq_zero.mp hh).resolve_left (by positivity))
  have hLz : latticeL1 z ≤ b * n := by
    rw [latticeL1, hz, Rate.planeL1_smul, abs_of_nonneg (by positivity)]
    change ((n : ℝ) / (m : ℝ)) * planeL1 d ≤ b * n
    calc
      _ ≤ ((n : ℝ) / (m : ℝ)) * L := mul_le_mul_of_nonneg_left hLd (by positivity)
      _ ≤ b * n := by
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ hmR).2
        nlinarith only [hLm, hn0]
  let j := ⌊2 * a * (n : ℝ)⌋₊
  have hjlo : a * (n : ℝ) ≤ (j : ℝ) := by
    have hh := Nat.lt_floor_add_one (2 * a * (n : ℝ))
    change 2 * a * (n : ℝ) < (j : ℝ) + 1 at hh
    linarith only [hh, han]
  have hjhi : (j : ℝ) ≤ 2 * a * n := Nat.floor_le (by positivity)
  have hR : M * (latticeL1 z + 9) ≤ ρ * n := by
    have hh := mul_le_mul_of_nonneg_left hLz hM
    have hh' := mul_le_mul_of_nonneg_right hMb hn0.le
    nlinarith only [hh, hh', hMn]
  have hRm : M * (j : ℝ) ≤ ρ * n := by
    have hh := mul_le_mul_of_nonneg_left hjhi hM
    have hh' := mul_le_mul_of_nonneg_right hMa hn0.le
    nlinarith only [hh, hh']
  have hKm : K * latticeL1 z ≤ (j : ℝ) := by
    calc
      _ ≤ K * (b * n) := mul_le_mul_of_nonneg_left hLz hK.le
      _ ≤ a * n := by nlinarith only [hKb, hn0]
      _ ≤ _ := hjlo
  exact hn frame z hz0 (ρ * n) j hR hRm hKm hLz hjlo

end AhlbergHoffman.Strict.Roads
