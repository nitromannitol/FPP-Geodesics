/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.RowBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Row tolerances fixed before the input sample space and law

The deterministic exponential bound
is uniform over every measurable bounded field with the stipulated
mutual column-residue independence. The whole row and omission class is
inside RowBad before any selection from the environment.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped ENNReal NNReal Topology

namespace AhlbergHoffman.Strict.R415.P7

open P4
universe u

theorem law_uniform_rows_exponential (B : ℝ≥0) (hB0 : 0 < B) (q : ℕ+)
    {ε : ℝ} (hε : 0 < ε) (d : ℝ) :
    ∃ δ η b : ℝ, 0 < δ ∧ 0 < η ∧ 0 < b ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
      (W : ℕ → ℕ → ℤ → Ω → ℝ),
      (∀ n i j, Measurable (W n i j)) → (∀ n i j ω, |W n i j ω| ≤ B) →
      (∀ n (j : ℕ → ℤ) (r : Fin (q : ℕ)),
        iIndepFun (fun i : {i : ℕ // i % (q : ℕ) = (r : ℕ)} => W n i (j i)) Q) →
      ∀ N : ℕ, (q : ℕ) ≤ N → ∀ n : ℕ,
        Q (RowBad Q W N n δ η ε d) ≤
          ENNReal.ofReal (2 * q * (2 * (N : ℝ) ^ d + 1) * Real.exp (-b * N)) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast q.pos
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB0
  let a : ℝ := (ε / 2) ^ 2 / (4 * q * (B : ℝ) ^ 2)
  have ha : 0 < a := div_pos (sq_pos_of_pos (half_pos hε)) (by positivity)
  obtain ⟨δ, r, hδ, hr0, hr1, hrate⟩ := exists_small_row_rate ha
  let η : ℝ := ε / (4 * B)
  have hη : 0 < η := div_pos hε (by positivity)
  have hloss : 2 * (B : ℝ) * η ≤ ε / 2 := by
    dsimp [η]
    apply le_of_eq
    field_simp
    ring
  refine ⟨δ, η, a / 2, hδ, hη, half_pos ha, ?_⟩
  intro Ω mΩ Q hQ W hW hB hind N hN n
  have hNp : 0 < N := lt_of_lt_of_le q.pos hN
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hNp.ne'
  let D : ℕ := ⌊((k + 1 : ℕ) : ℝ) ^ d⌋₊
  let V : ℕ := ⌊δ * (k + 1 : ℕ)⌋₊
  have hcount := rowFamily_card_le_exp k D V (k + 1) hr0 hr1 (Nat.le_succ _)
    (Nat.floor_le (mul_nonneg hδ.le (Nat.cast_nonneg _)))
  have hD : (2 * D + 1 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) ^ d + 1 := by
    have hfloor := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg (k + 1)) d)
    dsimp [D]
    linarith only [hfloor]
  have hrateN : (k + 1 : ℕ) *
      (Real.log ((1 + r) / (1 - r)) - δ * Real.log r) - a * (k + 1 : ℕ) ≤
      -(a / 2) * (k + 1 : ℕ) := by
    have hm := mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg (k + 1) : (0 : ℝ) ≤ (k + 1 : ℕ))
    linarith only [hm]
  have hprod : ((rowFamily k D V).card : ℝ) *
      (2 * q * Real.exp (-a * (k + 1 : ℕ))) ≤
      2 * q * (2 * ((k + 1 : ℕ) : ℝ) ^ d + 1) * Real.exp (-(a / 2) * (k + 1 : ℕ)) := by
    calc ((rowFamily k D V).card : ℝ) * (2 * q * Real.exp (-a * (k + 1 : ℕ)))
        ≤ ((2 * D + 1 : ℝ) * Real.exp ((k + 1 : ℕ) *
          (Real.log ((1 + r) / (1 - r)) - δ * Real.log r))) *
          (2 * q * Real.exp (-a * (k + 1 : ℕ))) :=
            mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = 2 * q * (2 * D + 1 : ℝ) * Real.exp ((k + 1 : ℕ) *
          (Real.log ((1 + r) / (1 - r)) - δ * Real.log r) - a * (k + 1 : ℕ)) := by
            rw [Real.exp_sub, neg_mul, Real.exp_neg]
            ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_left hD (by positivity)) (Real.exp_le_exp.2 hrateN)
        (Real.exp_pos _).le (by positivity)
  have ht := measure_rowBad_le Q W hW B hB0 hB q hind k n hN hε hloss
    (δ := δ) (d := d)
  have hexp : -(ε / 2) ^ 2 * (k + 1 : ℕ) / (4 * q * (B : ℝ) ^ 2) = -a * (k + 1 : ℕ) := by
    dsimp [a]
    ring
  rw [hexp] at ht
  exact ht.trans (ENNReal.ofReal_le_ofReal hprod)

/-- Common row/omission tolerances and a scale threshold for every member
of a fixed finite family, before every probability law. This is the
simultaneous event needed before choosing a law-dependent menu level. -/
theorem law_uniform_row_family {τ : Type*} [Fintype τ]
    (B : ℝ≥0) (hB0 : 0 < B) (q : ℕ+) {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) (d : ℝ) :
    ∃ δ η : ℝ, ∃ N₀ : ℕ, 0 < δ ∧ 0 < η ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
      (W : τ → ℕ → ℕ → ℤ → Ω → ℝ),
      (∀ t n i j, Measurable (W t n i j)) →
      (∀ t n i j ω, |W t n i j ω| ≤ B) →
      (∀ t n (j : ℕ → ℤ) (r : Fin (q : ℕ)),
        iIndepFun (fun i : {i : ℕ // i % (q : ℕ) = (r : ℕ)} => W t n i (j i)) Q) →
      ∀ N : ℕ, N₀ ≤ N → ∀ n : ℕ,
        Q (⋃ t, RowBad Q (W t) N n δ η ε d) ≤ ENNReal.ofReal p := by
  classical
  obtain ⟨δ,η,b,hδ,hη,hb,hbound⟩ := law_uniform_rows_exponential B hB0 q hε d
  have hd := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero d b hb).comp
    tendsto_natCast_atTop_atTop
  have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 b hb).comp
    tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ => (Fintype.card τ : ℝ)*
      (2*q*(2*(N : ℝ)^d+1)*Real.exp (-b*N))) atTop (𝓝 0) := by
    have h := (((hd.const_mul 2).add h0).const_mul (2*(q : ℝ))).const_mul (Fintype.card τ : ℝ)
    convert h using 1 <;> simp only [Function.comp_apply, Real.rpow_zero, one_mul,
      mul_zero, add_zero]
    funext N
    ring
  obtain ⟨M,hM⟩ := (eventually_atTop.1 (hlim.eventually (eventually_lt_nhds hp)))
  refine ⟨δ,η,max M q,hδ,hη,?_⟩
  intro Ω mΩ Q hQ W hW hB hind N hN n
  have hqN : (q : ℕ) ≤ N := (le_max_right M q).trans hN
  have hpN := (hM N ((le_max_left M q).trans hN)).le
  calc
    _ ≤ ∑ t : τ, Q (RowBad Q (W t) N n δ η ε d) := by
      simpa only [tsum_fintype] using measure_iUnion_le (fun t => RowBad Q (W t) N n δ η ε d)
    _ ≤ ∑ _t : τ, ENNReal.ofReal (2*q*(2*(N : ℝ)^d+1)*Real.exp (-b*N)) :=
      Finset.sum_le_sum (fun t _ => hbound Q (W t) (hW t) (hB t) (hind t) N hqN n)
    _ = ENNReal.ofReal ((Fintype.card τ : ℝ)*(2*q*(2*(N : ℝ)^d+1)*Real.exp (-b*N))) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hpN

end AhlbergHoffman.Strict.R415.P7
