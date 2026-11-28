/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Ergodic.Birkhoff

/-!
# The Atkinson counting core and zero-mean consequences of Birkhoff

Abstract ingredients of the induced Atkinson recurrence and of the proof that the corner end
intervals are empty.

* `ae_frequently_abs_birkhoffSum_lt_of_tendsto_div`: if the Birkhoff sums of `F` along a measure-preserving `R` are `o(k)`
  almost everywhere, then almost every point has `|S_k| < ε` for infinitely many `k`.  For each `K` the set
  `E_K = {|S_k| ≥ ε for all k ≥ K}` is null: the visits of an orbit to `E_K` are separated, in the sense that
  two visit times in the same cell `⌊S_i / ε⌋` differ by less than `K`, so there are at most
  `(K + 1)` times the number of occupied cells, which is `O(max_{i<N} |S_i| / ε) = o(N)`; Birkhoff for
  `1_{E_K}` then shows `ν E_K = 0`.
* `condExp_invariants_ae_eq_zero_of_tendsto`: a vanishing Birkhoff limit identifies the conditional
  expectation on the invariant σ-algebra.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartE

variable {β : Type*}

/-! ### Deterministic counting -/

/-- A finite set of naturals in which `j < i + K` whenever `i < j` has at most `K + 1` elements. -/
theorem atkinson_card_le_of_pairwise_lt {K : ℕ} {s : Finset ℕ}
    (h : ∀ i ∈ s, ∀ j ∈ s, i < j → j < i + K) : s.card ≤ K + 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hsub : s ⊆ Finset.Ico (s.min' hs) (s.min' hs + (K + 1)) := by
      intro j hj
      rw [Finset.mem_Ico]
      have hmin := s.min'_le j hj
      refine ⟨hmin, ?_⟩
      rcases hmin.lt_or_eq with hlt | heq
      · have := h _ (s.min'_mem hs) j hj hlt
        omega
      · omega
    calc s.card ≤ (Finset.Ico (s.min' hs) (s.min' hs + (K + 1))).card := Finset.card_le_card hsub
      _ = K + 1 := by simp

/-- A sequence with `u k / k → 0` is bounded by `η k + C` for every `η > 0`. -/
theorem atkinson_exists_abs_le {u : ℕ → ℝ} (hu : Tendsto (fun k : ℕ => u k / k) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, ∀ k : ℕ, |u k| ≤ η * k + C := by
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 (hu.eventually (Metric.ball_mem_nhds 0 hη))
  refine ⟨∑ i ∈ Finset.range (k0 + 1), |u i|, fun k => ?_⟩
  have hC0 : 0 ≤ ∑ i ∈ Finset.range (k0 + 1), |u i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  by_cases hk : k ≤ k0
  · have h1 : |u k| ≤ ∑ i ∈ Finset.range (k0 + 1), |u i| :=
      Finset.single_le_sum (f := fun i => |u i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    have h2 : 0 ≤ η * k := by positivity
    linarith
  · have hk' : k0 < k := not_le.1 hk
    have h := hk0 k hk'.le
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le k0) hk')
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, Nat.abs_cast,
      div_lt_iff₀ hkpos] at h
    linarith

open Classical in
/-- The number of visits `i < N` of the orbit of `y` to a set `E ⊆ E_K` is at most `(K + 1)` times the
number of cells `⌊S_i / ε⌋` available to a sequence bounded by `η i + C`. -/
theorem atkinson_card_visits_le {R : β → β} {F : β → ℝ} {ε : ℝ} (hε : 0 < ε) {K : ℕ} {y : β}
    {E : Set β} (hE : ∀ x ∈ E, ∀ k, K ≤ k → ε ≤ |birkhoffSum R F k x|) {η C : ℝ} (hη : 0 ≤ η)
    (hC : ∀ k : ℕ, |birkhoffSum R F k y| ≤ η * k + C) (N : ℕ) :
    ((((Finset.range N).filter fun i => R^[i] y ∈ E).card : ℕ) : ℝ) ≤
      ((K : ℝ) + 1) * (2 * ((η * N + C) / ε) + 3) := by
  classical
  set J := (Finset.range N).filter fun i => R^[i] y ∈ E with hJ
  set f : ℕ → ℤ := fun i => ⌊birkhoffSum R F i y / ε⌋ with hf
  have hC0 : 0 ≤ C := by simpa using hC 0
  set L : ℝ := η * N + C with hL
  have hL0 : 0 ≤ L := by positivity
  set B : ℤ := ⌈L / ε⌉ with hB
  have hBnn : (0 : ℤ) ≤ B := Int.ceil_nonneg (by positivity)
  have hmaps : ∀ i ∈ J, f i ∈ Finset.Icc (-B) B := by
    intro i hi
    have hiN : i < N := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    have h1 : |birkhoffSum R F i y| ≤ L := by
      calc _ ≤ η * i + C := hC i
        _ ≤ η * N + C := by
          have : (i : ℝ) ≤ N := by exact_mod_cast hiN.le
          nlinarith
    have h2 : |birkhoffSum R F i y / ε| ≤ L / ε := by
      rw [abs_div, abs_of_pos hε]
      exact div_le_div_of_nonneg_right h1 hε.le
    have hceil := Int.le_ceil (L / ε)
    have hfl := Int.floor_le (birkhoffSum R F i y / ε)
    have habs := abs_le.1 h2
    rw [Finset.mem_Icc]
    constructor
    · rw [hf]
      refine Int.le_floor.2 ?_
      push_cast
      linarith [habs.1]
    · have : (f i : ℝ) ≤ B := by
        rw [hf]
        linarith [habs.2]
      exact_mod_cast this
  have hfib : ∀ b ∈ Finset.Icc (-B) B, (J.filter fun i => f i = b).card ≤ K + 1 := by
    intro b _
    apply atkinson_card_le_of_pairwise_lt
    intro i hi j hj hij
    have hi' := Finset.mem_filter.1 hi
    have hj' := Finset.mem_filter.1 hj
    by_contra hcon
    have hKle : K ≤ j - i := by omega
    have hjeq : j = i + (j - i) := by omega
    have hadd := birkhoffSum_add_right_apply R F i (j - i) y
    rw [← hjeq] at hadd
    have hEi : R^[i] y ∈ E := (Finset.mem_filter.1 hi'.1).2
    have hge := hE _ hEi (j - i) hKle
    have hfeq : ⌊birkhoffSum R F i y / ε⌋ = ⌊birkhoffSum R F j y / ε⌋ := by
      have := hi'.2.trans hj'.2.symm
      exact this
    have hlt := Int.abs_sub_lt_one_of_floor_eq_floor hfeq
    rw [← sub_div, abs_div, abs_of_pos hε, div_lt_one hε, hadd] at hlt
    have : |birkhoffSum R F i y - (birkhoffSum R F i y + birkhoffSum R F (j - i) (R^[i] y))| =
        |birkhoffSum R F (j - i) (R^[i] y)| := by
      rw [sub_add_cancel_left, abs_neg]
    linarith
  have hcard : J.card ≤ (K + 1) * (Finset.Icc (-B) B).card :=
    Finset.card_le_mul_card_image_of_maps_to hmaps (K + 1) hfib
  have hcardI : ((Finset.Icc (-B) B).card : ℤ) = 2 * B + 1 := by
    rw [Int.card_Icc]
    omega
  have hcardR : ((Finset.Icc (-B) B).card : ℝ) = 2 * (B : ℝ) + 1 := by
    exact_mod_cast hcardI
  have hBlt : (B : ℝ) < L / ε + 1 := Int.ceil_lt_add_one (L / ε)
  have hcastR : (J.card : ℝ) ≤ ((K : ℝ) + 1) * (Finset.Icc (-B) B).card := by
    exact_mod_cast hcard
  rw [hcardR] at hcastR
  have hK1 : (0 : ℝ) ≤ (K : ℝ) + 1 := by positivity
  calc (J.card : ℝ) ≤ ((K : ℝ) + 1) * (2 * (B : ℝ) + 1) := hcastR
    _ ≤ ((K : ℝ) + 1) * (2 * (L / ε) + 3) := by
      apply mul_le_mul_of_nonneg_left _ hK1
      linarith

/-! ### Null sets of persistent large Birkhoff sums -/

variable [MeasurableSpace β] {ν : Measure β}

/-- The set `E_K` of points whose Birkhoff sums stay at least `ε` in absolute value from time `K` on. -/
private theorem atkinson_measurableSet {R : β → β} (hR : Measurable R) {F : β → ℝ}
    (hF : Measurable F) (ε : ℝ) (K : ℕ) :
    MeasurableSet {y | ∀ k, K ≤ k → ε ≤ |birkhoffSum R F k y|} := by
  have : {y | ∀ k, K ≤ k → ε ≤ |birkhoffSum R F k y|} =
      ⋂ k : ℕ, ⋂ (_ : K ≤ k), {y | ε ≤ |birkhoffSum R F k y|} := by
    ext y
    simp
  rw [this]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp (AhlbergHoffman.measurable_birkhoffSum hR hF k))

/-- If the Birkhoff sums of `F` are `o(k)` almost everywhere, the set `E_K` of points whose sums stay at
least `ε` in absolute value from time `K` on is null. -/
theorem atkinson_measure_persistent_eq_zero [IsFiniteMeasure ν] {R : β → β}
    (hR : MeasurePreserving R ν ν) {F : β → ℝ} (hF : Measurable F)
    (hlim : ∀ᵐ y ∂ν, Tendsto (fun k : ℕ => birkhoffSum R F k y / k) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ν {y | ∀ k, K ≤ k → ε ≤ |birkhoffSum R F k y|} = 0 := by
  classical
  set E : Set β := {y | ∀ k, K ≤ k → ε ≤ |birkhoffSum R F k y|} with hEdef
  have hEm : MeasurableSet E := atkinson_measurableSet hR.measurable hF ε K
  have hind : Integrable (E.indicator (fun _ => (1 : ℝ))) ν := (integrable_const 1).indicator hEm
  have hbirk := AhlbergHoffman.ae_tendsto_birkhoffAverage_condExp hR hind
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hle : ∀ᵐ y ∂ν, ν[E.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.invariants R] y ≤ 0 := by
    filter_upwards [hlim, hbirk] with y hy hby
    set g := ν[E.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.invariants R] y with hg
    have key : ∀ η : ℝ, 0 < η → g ≤ 2 * ((K : ℝ) + 1) * η / ε := by
      intro η hη
      obtain ⟨C, hC⟩ := atkinson_exists_abs_le hy hη
      have hlimr : Tendsto (fun N : ℕ => 2 * ((K : ℝ) + 1) * η / ε +
          ((K : ℝ) + 1) * (2 * (C / ε) + 3) / N) atTop (𝓝 (2 * ((K : ℝ) + 1) * η / ε + 0)) :=
        tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
      rw [add_zero] at hlimr
      refine le_of_tendsto_of_tendsto hby hlimr ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      have hvis := atkinson_card_visits_le hε (K := K) (y := y) (E := E)
        (fun x hx k hk => hx k hk) hη.le hC N
      have havg : birkhoffAverage ℝ R (E.indicator (fun _ => (1 : ℝ))) N y =
          (((Finset.range N).filter fun i => R^[i] y ∈ E).card : ℝ) / N := by
        simp [birkhoffAverage, birkhoffSum, Set.indicator_apply, Finset.sum_boole, div_eq_inv_mul]
      rw [havg, div_le_iff₀ hNpos]
      have hrhs : (2 * ((K : ℝ) + 1) * η / ε + ((K : ℝ) + 1) * (2 * (C / ε) + 3) / N) * N =
          ((K : ℝ) + 1) * (2 * ((η * N + C) / ε) + 3) := by
        field_simp
        ring
      rw [hrhs]
      exact hvis
    by_contra hpos
    push Not at hpos
    have h1 := key (ε * g / (4 * ((K : ℝ) + 1))) (by positivity)
    have h2 : 2 * ((K : ℝ) + 1) * (ε * g / (4 * ((K : ℝ) + 1))) / ε = g / 2 := by
      field_simp
      ring
    linarith
  have hint : ∫ y, E.indicator (fun _ => (1 : ℝ)) y ∂ν ≤ 0 := by
    rw [← integral_condExp (MeasurableSpace.invariants_le R)]
    exact integral_nonpos_of_ae hle
  rw [integral_indicator_const _ hEm, smul_eq_mul, mul_one] at hint
  have h0 : ν.real E = 0 := le_antisymm hint measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top ν E)).1 h0

/-- **Atkinson's counting core.** If the Birkhoff sums of a measurable `F` along a measure-preserving `R` are
`o(k)` almost everywhere, then almost every point has `|S_k| < ε` for infinitely many `k`. -/
theorem ae_frequently_abs_birkhoffSum_lt_of_tendsto_div [IsFiniteMeasure ν] {R : β → β}
    (hR : MeasurePreserving R ν ν) {F : β → ℝ} (hF : Measurable F)
    (hlim : ∀ᵐ y ∂ν, Tendsto (fun k : ℕ => birkhoffSum R F k y / k) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ y ∂ν, ∃ᶠ k in atTop, |birkhoffSum R F k y| < ε := by
  have hall : ∀ᵐ y ∂ν, ∀ K : ℕ, y ∉ {y | ∀ k, K ≤ k → ε ≤ |birkhoffSum R F k y|} :=
    ae_all_iff.2 fun K => measure_eq_zero_iff_ae_notMem.1
      (atkinson_measure_persistent_eq_zero hR hF hlim hε K)
  filter_upwards [hall] with y hy
  rw [Filter.frequently_atTop]
  intro K
  have h := hy K
  simp only [not_forall, not_le] at h
  obtain ⟨k, hk, hlt⟩ := h
  exact ⟨k, hk, hlt⟩

/-! ### Zero-mean consequences of Birkhoff -/

/-- A vanishing almost-everywhere Birkhoff limit forces the conditional expectation on the invariant
σ-algebra to vanish. -/
theorem condExp_invariants_ae_eq_zero_of_tendsto [IsFiniteMeasure ν] {R : β → β}
    (hR : MeasurePreserving R ν ν) {f : β → ℝ} (hf : Integrable f ν)
    (hlim : ∀ᵐ y ∂ν, Tendsto (fun q : ℕ => birkhoffAverage ℝ R f q y) atTop (𝓝 0)) :
    ν[f | MeasurableSpace.invariants R] =ᵐ[ν] 0 := by
  filter_upwards [hlim, AhlbergHoffman.ae_tendsto_birkhoffAverage_condExp hR hf] with y h0 hc
  exact tendsto_nhds_unique hc h0

end AhlbergHoffman.A2.PartE
