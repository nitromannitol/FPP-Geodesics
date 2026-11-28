/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Lowering.Lemma6Main
public import AhlbergHoffman.R413.Travel.ShortCross
public import AhlbergHoffman.Statements.IsIIDWeights

/-!
# The crossing of length `s³`: from the physical estimate to the crossing event

For a general integer scale `s` (not only dyadic ones) with `n = s³`, the lowering intensity is `ε = H / s²`,
so `ε² |T| ≤ 272 H²` and the three terms of the one-scale estimate `R413.measure_crossEvent_le` tend to zero:
the few-high-edges term (a Kesten-type rate), the binomial term and the change-of-measure term, the last one by the
physical estimate `P(fastEvent) → 0`.

Source: Part I, Section 4.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal unitInterval

namespace AhlbergHoffman.Ordinary.LongCrossingAux

theorem rpow_half_mul_le {x C δ : ℝ≥0∞} (h : x * C ≤ δ ^ 2) :
    x ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ) ≤ δ := by
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  calc (x * C) ^ (1 / 2 : ℝ) ≤ (δ ^ 2) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)
    _ = δ := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

theorem exp_neg_le_one_div {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1 / x := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hx (by linarith [Real.add_one_le_exp x])

/-- The number of edges of the lowering region at scale `s`, `n = s³`, satisfies `|T| ≤ 272 s⁴`. -/
theorem card_tFinset_le_pow_three (b : ℝ) {s : ℕ} (hs : 1 ≤ s) :
    ((R413.tFinset b s (s ^ 3)).card : ℝ) ≤ 272 * (s : ℝ) ^ 4 := by
  have hT := R413.card_tFinset_le b s (s ^ 3)
  have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h3 : (1 : ℝ) ≤ (s : ℝ) ^ 3 := one_le_pow₀ h1
  have hT' : ((R413.tFinset b s (s ^ 3)).card : ℝ) ≤
      4 * ((3 * ((s ^ 3 : ℕ) : ℝ) + 1) * (16 * (s : ℝ) + 1)) := by
    exact_mod_cast hT
  rw [Nat.cast_pow] at hT'
  have h4 : 3 * (s : ℝ) ^ 3 + 1 ≤ 4 * (s : ℝ) ^ 3 := by linarith
  have h5 : 16 * (s : ℝ) + 1 ≤ 17 * s := by linarith
  calc ((R413.tFinset b s (s ^ 3)).card : ℝ)
      ≤ 4 * ((3 * (s : ℝ) ^ 3 + 1) * (16 * (s : ℝ) + 1)) := hT'
    _ ≤ 4 * ((4 * (s : ℝ) ^ 3) * (17 * s)) := by gcongr
    _ = 272 * (s : ℝ) ^ 4 := by ring

/-- **The crossing event of length `s³` is rare**, from the physical estimate. Given thresholds `aLo < bHi` with
`F [0, aLo] > 0` and `F [0, bHi]` below the bond threshold, and `P(fastEvent) → 0` along `n = s³`, the probability of
`crossEvent` of length `s³` tends to zero along all integers `s`. -/
theorem tendsto_measure_crossEvent_pow_three {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hP : IsIIDWeights P F) {m₀ aR b K : ℝ}
    (hK : 0 ≤ K + 16 * |aR| + 1) {aLo bHi : ℝ≥0} (hab : aLo < bHi) (hL : F (Iic aLo) ≠ 0)
    (hpc : F (Iic bHi) < ENNReal.ofReal (CurvatureVariance.bondCriticalProb 1))
    (hfast : Tendsto (fun s : ℕ => P (R413.fastEvent m₀ aR b 1 8 1 s (s ^ 3))) atTop (𝓝 0)) :
    Tendsto (fun s : ℕ => P (R413.crossEvent m₀ b K s (s ^ 3))) atTop (𝓝 0) := by
  obtain ⟨θ, Ck, hθ, hCk, hfew⟩ := R413.measure_fewHighEvent_le hP hpc
  have hba : 0 < (bHi : ℝ) - aLo := sub_pos.2 (by exact_mod_cast hab)
  set H := 2 * (K + 16 * |aR| + 1) / (((bHi : ℝ) - aLo) * θ) + 1 with hHdef
  have hH : 0 < H := by positivity
  have hsave : K + 16 * |aR| + 1 ≤ ((bHi : ℝ) - aLo) * θ * H / 2 := by
    have h1 : ((bHi : ℝ) - aLo) * θ * H / 2 =
        (K + 16 * |aR| + 1) + ((bHi : ℝ) - aLo) * θ / 2 := by
      rw [hHdef]; field_simp
    have : 0 ≤ ((bHi : ℝ) - aLo) * θ / 2 := by positivity
    linarith
  set κ := R413.kappa F bHi aLo with hκ
  have hκ0 : 0 ≤ κ := by rw [hκ, R413.kappa]; positivity
  set CH : ℝ≥0∞ := ENNReal.ofReal (Real.exp (272 * H ^ 2 * κ)) with hCH
  have hCHt : CH ≠ ∞ := ENNReal.ofReal_ne_top
  have hCH0 : CH ≠ 0 := by rw [hCH]; exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  rcases eq_or_ne δ ∞ with rfl | hδt
  · exact Eventually.of_forall fun _ => le_top
  set δ3 := δ / 3 with hδ3
  have hδ3pos : 0 < δ3 := ENNReal.div_pos hδ.ne' (by simp)
  have hδ3t : δ3 ≠ ∞ := ENNReal.div_ne_top hδt (by simp)
  have hδ3r : 0 < δ3.toReal := ENNReal.toReal_pos hδ3pos.ne' hδ3t
  set η := δ3 ^ 2 / CH with hη
  have hηpos : 0 < η := ENNReal.div_pos (pow_ne_zero 2 hδ3pos.ne') hCHt
  have hfast' := (ENNReal.tendsto_nhds_zero.1 hfast) η hηpos
  have hnat : Tendsto (fun s : ℕ => (s : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hfast', eventually_ge_atTop 1,
    hnat.eventually_ge_atTop (max H (max (17 / (Ck * δ3.toReal)) (8 / (θ * H * δ3.toReal))))]
    with s hfs hs1 hsbig
  have hs1R : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hspos : (0 : ℝ) < s := by linarith
  have hHs : H ≤ s := (le_max_left _ _).trans hsbig
  have hCs : 17 / (Ck * δ3.toReal) ≤ s := (le_max_left _ _).trans ((le_max_right _ _).trans hsbig)
  have hθs : 8 / (θ * H * δ3.toReal) ≤ s := (le_max_right _ _).trans ((le_max_right _ _).trans hsbig)
  have hs2 : (s : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
  have hnR : ((s ^ 3 : ℕ) : ℝ) = (s : ℝ) ^ 3 := by push_cast; rfl
  -- the lowering intensity
  set ε : I := ⟨H / (s : ℝ) ^ 2, by positivity, by
    rw [div_le_one (by positivity)]; exact hHs.trans hs2⟩ with hε
  have hεn : H * (s : ℝ) ≤ (ε : ℝ) * ((s ^ 3 : ℕ) : ℝ) := by
    rw [hnR]
    show H * (s : ℝ) ≤ H / (s : ℝ) ^ 2 * (s : ℝ) ^ 3
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hmain := R413.measure_crossEvent_le hP (m₀ := m₀) (aR := aR) (b := b) (K := K) hab hL hθ hH
    hsave (s := s) (n := s ^ 3) ε hεn
  refine hmain.trans ?_
  rw [← ENNReal.add_thirds δ, ← hδ3]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · -- few high edges
    refine (hfew s (s ^ 3) (Nat.one_le_pow _ _ hs1)).trans ?_
    rw [← ENNReal.ofReal_toReal hδ3t]
    have hx : 0 < Ck * ((s ^ 3 : ℕ) : ℝ) := by positivity
    have e1 : (16 * (s : ℝ≥0∞) + 1) = ENNReal.ofReal (16 * (s : ℝ) + 1) := by
      rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      norm_num
    rw [e1, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have he := exp_neg_le_one_div hx
    calc (16 * (s : ℝ) + 1) * Real.exp (-(Ck * ((s ^ 3 : ℕ) : ℝ)))
        ≤ (16 * (s : ℝ) + 1) * (1 / (Ck * ((s ^ 3 : ℕ) : ℝ))) := by gcongr
      _ ≤ 17 * (s : ℝ) / (Ck * (s : ℝ) ^ 3) := by
          rw [hnR, mul_one_div]
          gcongr
          linarith
      _ = 17 / (Ck * (s : ℝ) ^ 2) := by field_simp
      _ ≤ δ3.toReal := by
          rw [div_le_iff₀ (by positivity)]
          rw [div_le_iff₀ (by positivity)] at hCs
          nlinarith [mul_pos hCk hδ3r]
  · -- the binomial saving term
    rw [← ENNReal.ofReal_toReal hδ3t]
    refine ENNReal.ofReal_le_ofReal ?_
    have hx : 0 < θ * H * (s : ℝ) / 8 := by positivity
    refine (exp_neg_le_one_div hx).trans ?_
    rw [div_le_iff₀ hx]
    rw [div_le_iff₀ (by positivity)] at hθs
    nlinarith
  · -- the change of measure
    have hpow : ENNReal.ofReal (1 + (ε : ℝ) ^ 2 * κ) ^ (R413.tFinset b s (s ^ 3)).card ≤ CH := by
      rw [hCH, ← ENNReal.ofReal_pow (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp := Real.add_one_le_exp ((ε : ℝ) ^ 2 * κ)
      refine (pow_le_pow_left₀ (by positivity) (by linarith) _).trans ?_
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have hTR := card_tFinset_le_pow_three b hs1
      have hε2 : ((ε : ℝ)) ^ 2 * (272 * (s : ℝ) ^ 4) = 272 * H ^ 2 := by
        show (H / (s : ℝ) ^ 2) ^ 2 * (272 * (s : ℝ) ^ 4) = 272 * H ^ 2
        rw [div_pow]
        field_simp
      calc ((R413.tFinset b s (s ^ 3)).card : ℝ) * ((ε : ℝ) ^ 2 * κ)
          ≤ (272 * (s : ℝ) ^ 4) * ((ε : ℝ) ^ 2 * κ) := by gcongr
        _ = 272 * H ^ 2 * κ := by rw [← hε2]; ring
    calc P (R413.fastEvent m₀ aR b 1 8 1 s (s ^ 3)) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal (1 + (ε : ℝ) ^ 2 * R413.kappa F bHi aLo) ^
            (R413.tFinset b s (s ^ 3)).card) ^ (1 / 2 : ℝ)
        ≤ P (R413.fastEvent m₀ aR b 1 8 1 s (s ^ 3)) ^ (1 / 2 : ℝ) * CH ^ (1 / 2 : ℝ) := by
          gcongr
      _ ≤ δ3 := by
          refine rpow_half_mul_le ?_
          calc P (R413.fastEvent m₀ aR b 1 8 1 s (s ^ 3)) * CH ≤ η * CH := by gcongr
            _ = δ3 ^ 2 := ENNReal.div_mul_cancel hCH0 hCHt

end AhlbergHoffman.Ordinary.LongCrossingAux
