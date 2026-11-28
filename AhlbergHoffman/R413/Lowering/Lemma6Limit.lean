/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Lowering.Lemma6Main

/-!
# The long-crossing lemma from the fast-crossing lemma

* `lemma6Statement_of`: the fast-crossing lemma implies `P(E(s, s³)) → 0` along dyadic `s`. At
  `s = 2^k`, `n = 8^k` the lowering intensity is `ε = H / 4^k`, so `ε² |T| ≤ 272 H²` stays bounded,
  and the three terms of `measure_crossEvent_le` tend to zero;
* `goodScaleStatement_of_lemma5_lemma8`: the fast-crossing lemma and the deficient-path lemma give the
  good-scale statement;
* `differentiableAt_of_lemma5_lemma8`: hence the conclusion of `differentiableAt_shapeNorm`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal unitInterval

namespace AhlbergHoffman.R413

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

/-- **Long crossings are rare**, from the fast-crossing lemma. -/
theorem lemma6Statement_of (h5 : Lemma5Statement) : Lemma6Statement := by
  intro P _ F _ hP hF μ hμ b hb
  set m₀ := μ.1 (dirVec b) with hm₀
  set aR := aRight μ.1 b with haR
  set K := constK (aLeft μ.1 b) (aRight μ.1 b) with hK
  obtain ⟨aLo, bHi, hab, hpL, hpc, hpH⟩ := exists_thresholds hF
  have hL : F (Iic aLo) ≠ 0 := hpL.ne'
  obtain ⟨θ, Ck, hθ, hCk, hfew⟩ := measure_fewHighEvent_le hP hpc
  have hba : 0 < (bHi : ℝ) - aLo := sub_pos.2 (by exact_mod_cast hab)
  set H := 2 * (K + 16 * |aR| + 1) / (((bHi : ℝ) - aLo) * θ) + 1 with hHdef
  have hK0 : 0 ≤ K + 16 * |aR| + 1 := by have := constK_ge (aLeft μ.1 b) aR; positivity
  have hH : 0 < H := by positivity
  have hsave : K + 16 * |aR| + 1 ≤ ((bHi : ℝ) - aLo) * θ * H / 2 := by
    have h1 : ((bHi : ℝ) - aLo) * θ * H / 2 =
        (K + 16 * |aR| + 1) + ((bHi : ℝ) - aLo) * θ / 2 := by
      rw [hHdef]; field_simp
    have : 0 ≤ ((bHi : ℝ) - aLo) * θ / 2 := by positivity
    linarith
  set κ := kappa F bHi aLo with hκ
  have hκ0 : 0 ≤ κ := by rw [hκ, kappa]; positivity
  set CH : ℝ≥0∞ := ENNReal.ofReal (Real.exp (272 * H ^ 2 * κ)) with hCH
  have hCHt : CH ≠ ∞ := ENNReal.ofReal_ne_top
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
  obtain ⟨s₀, D₀, h5'⟩ := h5 P F hP hF μ hμ b hb aR (Or.inr rfl) 1 8 1 one_pos (by norm_num)
    one_pos 3 η hηpos
  have h4 := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)
  have h2 := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_ge_atTop s₀, h4.eventually_ge_atTop (max H (max (D₀ : ℝ)
      (17 / (Ck * δ3.toReal)))), h2.eventually_ge_atTop (8 / (θ * H * δ3.toReal))] with k hk h4k h2k
  have hHk : H ≤ 4 ^ k := (le_max_left _ _).trans h4k
  have hDk : (D₀ : ℝ) ≤ 4 ^ k := (le_max_left _ _).trans ((le_max_right _ _).trans h4k)
  have hCkk : 17 / (Ck * δ3.toReal) ≤ 4 ^ k := (le_max_right _ _).trans ((le_max_right _ _).trans h4k)
  have h4pos : (0 : ℝ) < 4 ^ k := by positivity
  have h2pos : (0 : ℝ) < 2 ^ k := by positivity
  have h8 : (8 : ℝ) ^ k = 4 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  have h16 : (16 : ℝ) ^ k = 8 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  -- the lowering intensity
  set ε : I := ⟨H / 4 ^ k, by positivity, by rw [div_le_one h4pos]; exact hHk⟩ with hε
  have hsR : ((2 ^ k : ℕ) : ℝ) = 2 ^ k := by push_cast; rfl
  have hnR : ((2 ^ (3 * k) : ℕ) : ℝ) = 8 ^ k := by push_cast; rw [pow_mul]; norm_num
  have hεn : H * ((2 ^ k : ℕ) : ℝ) ≤ (ε : ℝ) * ((2 ^ (3 * k) : ℕ) : ℝ) := by
    rw [hsR, hnR, h8]
    show H * 2 ^ k ≤ H / 4 ^ k * (4 ^ k * 2 ^ k)
    rw [div_mul_eq_mul_div, mul_comm (4 ^ k : ℝ), ← mul_assoc, mul_div_assoc,
      div_self h4pos.ne', mul_one]
  have hmain := measure_crossEvent_le hP (m₀ := m₀) (aR := aR) (b := b) (K := K) hab hL hθ hH
    hsave (s := 2 ^ k) (n := 2 ^ (3 * k)) ε hεn
  refine hmain.trans ?_
  rw [← ENNReal.add_thirds δ, ← hδ3]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · -- few high edges
    refine (hfew (2 ^ k) (2 ^ (3 * k)) Nat.one_le_two_pow).trans ?_
    rw [← ENNReal.ofReal_toReal hδ3t]
    have hx : 0 < Ck * ((2 ^ (3 * k) : ℕ) : ℝ) := by positivity
    have e1 : (16 * ((2 ^ k : ℕ) : ℝ≥0∞) + 1) = ENNReal.ofReal (16 * ((2 ^ k : ℕ) : ℝ) + 1) := by
      rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      norm_num
    rw [e1, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have he := exp_neg_le_one_div hx
    calc (16 * ((2 ^ k : ℕ) : ℝ) + 1) * Real.exp (-(Ck * (2 ^ (3 * k) : ℕ)))
        ≤ (16 * ((2 ^ k : ℕ) : ℝ) + 1) * (1 / (Ck * (2 ^ (3 * k) : ℕ))) := by gcongr
      _ ≤ 17 * 2 ^ k / (Ck * 8 ^ k) := by
          rw [hnR, hsR, mul_one_div]
          gcongr
          linarith [one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 2)]
      _ = 17 / (Ck * 4 ^ k) := by rw [h8]; field_simp
      _ ≤ δ3.toReal := by
          rw [div_le_iff₀ (by positivity)]
          rw [div_le_iff₀ (by positivity)] at hCkk
          nlinarith
  · -- the binomial saving term
    rw [← ENNReal.ofReal_toReal hδ3t]
    refine ENNReal.ofReal_le_ofReal ?_
    have hx : 0 < θ * H * ((2 ^ k : ℕ) : ℝ) / 8 := by positivity
    refine (exp_neg_le_one_div hx).trans ?_
    rw [one_div, inv_le_comm₀ hx hδ3r, le_div_iff₀ (by norm_num), hsR, inv_mul_le_iff₀ hδ3r]
    rw [div_le_iff₀ (by positivity)] at h2k
    have : δ3.toReal * (θ * H * 2 ^ k) = 2 ^ k * (θ * H * δ3.toReal) := by ring
    linarith
  · -- the change of measure
    have hD : D₀ * 2 ^ k ≤ 2 ^ (3 * k) := by
      have : ((D₀ * 2 ^ k : ℕ) : ℝ) ≤ ((2 ^ (3 * k) : ℕ) : ℝ) := by
        rw [hnR, h8]; push_cast; gcongr
      exact_mod_cast this
    have hfast := h5' (2 ^ k) (2 ^ (3 * k)) ((Nat.lt_two_pow_self).le.trans' hk) hD
      (by rw [← pow_mul, mul_comm])
    have hpow : ENNReal.ofReal (1 + (ε : ℝ) ^ 2 * κ) ^ (tFinset b (2 ^ k) (2 ^ (3 * k))).card ≤
        CH := by
      rw [hCH, ← ENNReal.ofReal_pow (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp := Real.add_one_le_exp ((ε : ℝ) ^ 2 * κ)
      refine (pow_le_pow_left₀ (by positivity) (by linarith) _).trans ?_
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have hT := card_tFinset_le b (2 ^ k) (2 ^ (3 * k))
      have hTR : ((tFinset b (2 ^ k) (2 ^ (3 * k))).card : ℝ) ≤ 272 * 8 ^ k * 2 ^ k := by
        have : ((tFinset b (2 ^ k) (2 ^ (3 * k))).card : ℝ) ≤
            4 * ((3 * (2 ^ (3 * k) : ℕ) + 1) * (16 * (2 ^ k : ℕ) + 1)) := by
          exact_mod_cast hT
        rw [hnR, hsR] at this
        have h1 : (1 : ℝ) ≤ 8 ^ k := one_le_pow₀ (by norm_num)
        have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        nlinarith
      have hε2 : ((ε : ℝ)) ^ 2 * (272 * 8 ^ k * 2 ^ k) = 272 * H ^ 2 := by
        show (H / 4 ^ k) ^ 2 * (272 * 8 ^ k * 2 ^ k) = 272 * H ^ 2
        have h4' : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
        rw [h8, h4', div_pow]
        field_simp
      calc ((tFinset b (2 ^ k) (2 ^ (3 * k))).card : ℝ) * ((ε : ℝ) ^ 2 * κ)
          ≤ (272 * 8 ^ k * 2 ^ k) * ((ε : ℝ) ^ 2 * κ) := by gcongr
        _ = 272 * H ^ 2 * κ := by rw [← hε2]; ring
    calc P (fastEvent m₀ aR b 1 8 1 (2 ^ k) (2 ^ (3 * k))) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal (1 + (ε : ℝ) ^ 2 * kappa F bHi aLo) ^
            (tFinset b (2 ^ k) (2 ^ (3 * k))).card) ^ (1 / 2 : ℝ)
        ≤ P (fastEvent m₀ aR b 1 8 1 (2 ^ k) (2 ^ (3 * k))) ^ (1 / 2 : ℝ) * CH ^ (1 / 2 : ℝ) := by
          gcongr
      _ ≤ δ3 := by
          refine rpow_half_mul_le ?_
          calc P (fastEvent m₀ aR b 1 8 1 (2 ^ k) (2 ^ (3 * k))) * CH ≤ η * CH := by gcongr
            _ = δ3 ^ 2 := ENNReal.div_mul_cancel
                (by rw [hCH]; exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne') hCHt

/-- **The good-scale statement** from the fast-crossing lemma and the deficient-path lemma. -/
theorem goodScaleStatement_of_lemma5_lemma8 (h5 : Lemma5Statement) (h8 : Lemma8Statement) :
    GoodScaleStatement :=
  goodScaleStatement_of_lemma6_lemma8 (lemma6Statement_of h5) h8

/-- The conclusion of `differentiableAt_shapeNorm`, from the fast-crossing lemma and the
deficient-path lemma. -/
theorem differentiableAt_of_lemma5_lemma8 (h5 : Lemma5Statement) (h8 : Lemma8Statement)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P) (μ : PlaneNorm)
    (hμ : IsShapeNorm P μ) (x : Plane) (hx : x ≠ 0) : DifferentiableAt ℝ μ.1 x :=
  differentiableAt_of_goodScale (goodScaleStatement_of_lemma5_lemma8 h5 h8) P hP μ hμ x hx

end AhlbergHoffman.R413
