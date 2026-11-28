/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Concentration.TailComparison

/-! # The asymmetric passage-time tails with atoms -/

public noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.MI

open CurvatureVariance.Infra.FPP

/-- **Asymmetric tails**: an exponential lower tail and a polynomial upper tail about the mean.
The exponents are `χ₁ = 1 − (p−1)/8` and `γ₀ = (p−1)/8`. -/
theorem exists_asymmetric_tails {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2) (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ z : ℤ × ℤ, z ≠ 0 →
      P {ω | (passageTime ω 0 z : ℝ) < meanPassageTime P z - C * latticeL1 z ^ chi1 p} ≤
        ENNReal.ofReal (C * exp (-c * latticeL1 z ^ (1 / 4 : ℝ))) ∧
      P {ω | meanPassageTime P z + C * latticeL1 z ^ chi1 p < (passageTime ω 0 z : ℝ)} ≤
        ENNReal.ofReal (C * latticeL1 z ^ (-gamma0 p)) := by
  have hF := integrable_weight_of_moment hp hMoment
  obtain ⟨Cclip, hCclip, Mclip, _, hclip⟩ := exists_clipping_lift hPF hp hMoment hAtom
  obtain ⟨ε, ccheap, Ccheap, hε, hccheap, hCcheap, Mcheap, _, hcheap⟩ :=
    measure_longPaths_cheap_le F hAtom
  let a : ℝ≥0 := max Mclip Mcheap + 1
  have ha : 0 < a := by dsimp only [a]; positivity
  have haclip : Mclip ≤ a := (le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))
  have hacheap : Mcheap ≤ a := (le_max_right _ _).trans (le_add_of_nonneg_right (by positivity))
  let b := (exp 1 - 1) * meanWeight F
  obtain ⟨K, hKlarge⟩ := exists_nat_gt (max ((b + 1) / ε) 1)
  have hK : 1 ≤ K := by exact_mod_cast ((le_max_right ((b + 1) / ε) 1).trans hKlarge.le)
  have hKr : (0 : ℝ) < K := by exact_mod_cast Nat.zero_lt_one.trans_le hK
  have hcoef : (exp 1 - 1) * meanWeight F + 1 ≤ ε * K := by
    have h := (le_max_left ((b + 1) / ε) 1).trans hKlarge.le
    rw [div_le_iff₀ hε] at h
    simpa only [b, mul_comm] using h
  have hcheaps : ∀ z : ℤ × ℤ, z ≠ 0 → ∀ m : ℕ, 1 ≤ m →
      P (cheapPathEvent (scaleClip a z) ε m) ≤ ENNReal.ofReal (Ccheap * exp (-ccheap * m)) := by
    intro z hz m hm
    have hM : (Mcheap : ℝ≥0∞) ≤ scaleClip a z :=
      ENNReal.coe_le_coe.mpr (hacheap.trans (scaleClip_ge a hz))
    simpa only [cheapPathEvent, clippedWalkCost, Finset.mem_singleton, exists_eq_left,
      Finset.card_singleton, Nat.cast_one, mul_one] using
      hcheap P hPF {0} m hm (scaleClip a z) hM
  let d := min (1 / (a : ℝ)) (ccheap * K)
  have hd : 0 < d := lt_min (one_div_pos.mpr ha) (mul_pos hccheap hKr)
  have hbad : ∀ z : ℤ × ℤ, z ≠ 0 →
      P {ω | scaleRestriction a K hK z ω ≠ (passageTime (clipConfig (scaleClip a z) ω) 0 z : ℝ)} ≤
        ENNReal.ofReal ((Ccheap + 1) * exp (-d * latticeL1 z ^ (3 / 4 : ℝ))) :=
    fun z hz => measure_scaleRestriction_ne_le hPF hF hAtom ha hK hε hCcheap.le hccheap hcoef hcheaps hz
  obtain ⟨D, hD, hmean⟩ := exists_scaleRestriction_mean_bound hPF hF hK
    (by linarith only [hCcheap] : 0 < Ccheap + 1) hd hbad
  let c₀ := 1 / ((4 * exp 1) * ((K : ℝ) * (a : ℝ) ^ 2 + a))
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  let k := Cclip * (a : ℝ) ^ (1 - p)
  have hk : 0 < k := mul_pos hCclip (Real.rpow_pos_of_pos ha _)
  obtain ⟨B, hB, hBbound⟩ := exists_rpow_exp_bound (gamma0 p) (by norm_num : (0 : ℝ) < 1 / 4) hc₀
  let C := k + D + (Ccheap + 1) + 2 * B + 4
  let c := min d c₀
  have hC : 0 < C := by dsimp only [C]; positivity
  have hc : 0 < c := lt_min hd hc₀
  have hCk : k + 1 ≤ C := by dsimp only [C]; linarith only [hD, hCcheap, hB]
  have hCD : D + 2 ≤ C := by dsimp only [C]; linarith only [hk, hCcheap, hB]
  have hCb : Ccheap + 3 ≤ C := by dsimp only [C]; linarith only [hk, hD, hB]
  have hCB : k + 2 * B ≤ C := by dsimp only [C]; linarith only [hD, hCcheap]
  refine ⟨C, c, hC, hc, fun z hz => ?_⟩
  let R := latticeL1 z
  let t := R ^ chi1 p
  let M := scaleClip a z
  let W := scaleRestriction a K hK z
  let Y : Config → ℝ := fun ω => (passageTime (clipConfig M ω) 0 z : ℝ)
  let X : Config → ℝ := fun ω => (passageTime ω 0 z : ℝ)
  let g := meanPassageTime P z
  let gM := meanClippedPassageTime P M z
  let m := ∫ ω, W ω ∂P
  have hR : 1 ≤ R := one_le_latticeL1 hz
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have ht : 0 < t := Real.rpow_pos_of_pos hRpos _
  have ht1 : 1 ≤ t := Real.one_le_rpow hR (by unfold chi1; linarith only [hp₂])
  obtain ⟨γ, _, hsel, hlift, hi, _, hEZ, hg0, hgclip⟩ :=
    hclip M (haclip.trans (scaleClip_ge a hz)) z hz
  have hscale : R * (M : ℝ) ^ (1 - p) = (a : ℝ) ^ (1 - p) * R ^ (1 - (p - 1) / 4) :=
    scale_clipping_rate ha hR
  have hrex : R ^ (1 - (p - 1) / 4) ≤ t := by
    apply Real.rpow_le_rpow_of_exponent_le hR
    unfold chi1
    linarith only [hp]
  have hκ : g ≤ gM + k * t := by
    have hbound : Cclip * R * (M : ℝ) ^ (1 - p) ≤ k * t := by
      calc _ = k * R ^ (1 - (p - 1) / 4) := by rw [mul_assoc, hscale]; dsimp only [k]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hrex hk.le
    linarith only [hgclip, hbound]
  have hmeanZ := hmean z hz
  have hmgM : gM ≤ m := by linarith only [hmeanZ.1]
  have hmg : m ≤ g + D := by linarith only [hmeanZ.2, hg0]
  have hconc : P {ω | t < |W ω - m|} ≤ ENNReal.ofReal (2 * exp (-c₀ * R ^ (1 / 4 : ℝ))) :=
    measure_scaleRestriction_deviation_le hPF ha hK hp.le hp₂ hz
  have hmarkov : P {ω | t < (excessCost M ω (γ ω) : ℝ)} ≤
      ENNReal.ofReal (k * R ^ (-gamma0 p)) := by
    refine (measure_excess_gt_le hi ht).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ (Cclip * R * (M : ℝ) ^ (1 - p)) / t := div_le_div_of_nonneg_right hEZ ht.le
      _ = _ := by
        rw [mul_assoc, mul_div_assoc]
        change Cclip * (R * ((a : ℝ) * R ^ (1 / 4 : ℝ)) ^ (1 - p) / R ^ chi1 p) = _
        calc
          _ = Cclip * ((a : ℝ) ^ (1 - p) * R ^ (-gamma0 p)) :=
            congrArg (fun x : ℝ => Cclip * x) (scale_excess_div (a := (a : ℝ)) (R := R) (p := p) ha hR)
          _ = _ := by dsimp only [k]; ring
  constructor
  · have hlower := lower_tail_comparison (P := P) (X := X) (Y := Y) (W := W)
      (g := g) (gM := gM) (m := m) (κ := k * t) (t := t)
      (hlift.mono fun ω hω => NNReal.coe_le_coe.mpr hω.1) hκ hmgM
    have hshift : k * t + t ≤ C * t := by nlinarith only [mul_le_mul_of_nonneg_right hCk ht.le]
    have hbadExp : exp (-d * R ^ (3 / 4 : ℝ)) ≤ exp (-c * R ^ (1 / 4 : ℝ)) := by
      apply exp_le_exp.mpr
      simp only [neg_mul]
      apply neg_le_neg
      calc
        c * R ^ (1 / 4 : ℝ) ≤ d * R ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hRpos.le _)
        _ ≤ d * R ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hR (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)) hd.le
    have hconcExp : exp (-c₀ * R ^ (1 / 4 : ℝ)) ≤ exp (-c * R ^ (1 / 4 : ℝ)) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Real.rpow_nonneg hRpos.le _))
    calc
      _ ≤ P {ω | X ω < g - (k * t + t)} := measure_mono fun ω hω => by
        change X ω < g - C * t at hω
        change X ω < g - (k * t + t)
        linarith only [hω, hshift]
      _ ≤ _ := hlower
      _ ≤ ENNReal.ofReal ((Ccheap + 1) * exp (-d * R ^ (3 / 4 : ℝ))) +
          ENNReal.ofReal (2 * exp (-c₀ * R ^ (1 / 4 : ℝ))) := add_le_add (hbad z hz) hconc
      _ ≤ ENNReal.ofReal ((Ccheap + 1) * exp (-c * R ^ (1 / 4 : ℝ))) +
          ENNReal.ofReal (2 * exp (-c * R ^ (1 / 4 : ℝ))) := add_le_add
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hbadExp (by linarith only [hCcheap])))
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hconcExp (by norm_num)))
      _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        nlinarith only [mul_le_mul_of_nonneg_right hCb (exp_pos (-c * R ^ (1 / 4 : ℝ))).le]
  · have hupper := upper_tail_comparison (P := P) (X := X) (Y := Y) (W := W)
      (Z := fun ω => (excessCost M ω (γ ω) : ℝ)) (g := g) (m := m) (δ := D) (t := t)
      (hlift.mono fun ω hω => hω.2)
      (ae_of_all _ fun ω => clipped_passageTime_le_restricted M z (scaleLength K z) (distance_le_scaleLength hK z) ω) hmg
    have hshift : D + 2 * t ≤ C * t := by
      have hDt := mul_le_mul_of_nonneg_left ht1 hD.le
      have hCt := mul_le_mul_of_nonneg_right hCD ht.le
      nlinarith only [hDt, hCt]
    have hpoly : exp (-c₀ * R ^ (1 / 4 : ℝ)) ≤ B * R ^ (-gamma0 p) :=
      exp_le_rpow_neg_of_bound hz hBbound
    calc
      _ ≤ P {ω | g + D + 2 * t < X ω} := measure_mono fun ω hω => by
        change g + C * t < X ω at hω
        change g + D + 2 * t < X ω
        linarith only [hω, hshift]
      _ ≤ _ := hupper
      _ ≤ ENNReal.ofReal (k * R ^ (-gamma0 p)) +
          ENNReal.ofReal (2 * exp (-c₀ * R ^ (1 / 4 : ℝ))) := add_le_add hmarkov hconc
      _ ≤ ENNReal.ofReal (k * R ^ (-gamma0 p)) + ENNReal.ofReal (2 * (B * R ^ (-gamma0 p))) :=
        add_le_add le_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpoly (by norm_num)))
      _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        nlinarith only [mul_le_mul_of_nonneg_right hCB (Real.rpow_nonneg hRpos.le (-gamma0 p))]

end AhlbergHoffman.Strict.MI
