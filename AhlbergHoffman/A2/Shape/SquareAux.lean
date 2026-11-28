/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.TwoSidedMax

/-!
# The Dunford–Zygmund iteration (helper for iterated square averages)

Write `S^k_N g = (2N+1)⁻¹ ∑_{|i| ≤ N} g ∘ T_k^i`; the square average of `f` is `S²_N (S¹_N f)`.
With `f₁ = E[f | 𝓘(T₁)]` and `E_N = S¹_N f - f₁`:

1. `E_N → 0` almost everywhere (two-sided Birkhoff for `T₁`), and `|E_N| ≤ G := g + |f₁|` with
   `g ∈ L^r ⊂ L¹` the two-sided maximal function of `f`;
2. `D_K = sup_{M ≥ K} |E_M|` decreases to `0` almost everywhere and `D_K ≤ G`, so `∫ D_K → 0`;
3. for `N ≥ K`, `|S²_N E_N| ≤ S²_N D_K → E[D_K | 𝓘(T₂)]` (Birkhoff for `T₂`), and
   `μ{E[D_K | 𝓘(T₂)] ≥ c} ≤ ∫ D_K / c → 0` (Markov), so `S²_N E_N → 0` almost everywhere;
4. `S²_N f₁ → E[f₁ | 𝓘(T₂)]` (Birkhoff for `T₂`).

Hence the square averages converge to `E[E[f | 𝓘(T₁)] | 𝓘(T₂)]` almost everywhere; no commutation
is used.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The two-sided average `S_N g (y) = (2N+1)⁻¹ ∑_{|i| ≤ N} g (T^i y)`. -/
noncomputable def twoSidedAvg (T : α ≃ᵐ α) (g : α → ℝ) (N : ℕ) (y : α) : ℝ :=
  (∑ i ∈ Finset.Icc (-(N : ℤ)) N, g ((T.toEquiv ^ i) y)) / (2 * N + 1)

theorem twoSidedAvg_sub (T : α ≃ᵐ α) (g h : α → ℝ) (N : ℕ) (y : α) :
    twoSidedAvg T (fun z => g z - h z) N y = twoSidedAvg T g N y - twoSidedAvg T h N y := by
  simp only [twoSidedAvg, Finset.sum_sub_distrib, sub_div]

theorem abs_twoSidedAvg_le (T : α ≃ᵐ α) {g D : α → ℝ} (N : ℕ) (y : α)
    (h : ∀ j ∈ Finset.Icc (-(N : ℤ)) N, |g ((T.toEquiv ^ j) y)| ≤ D ((T.toEquiv ^ j) y)) :
    |twoSidedAvg T g N y| ≤ twoSidedAvg T D N y := by
  have hpos : (0 : ℝ) < 2 * N + 1 := by positivity
  rw [twoSidedAvg, twoSidedAvg, abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum h)) hpos.le

theorem squareAvg_eq (T₁ T₂ : α ≃ᵐ α) (f : α → ℝ) (N : ℕ) (x : α) :
    (∑ i ∈ Finset.Icc (-(N : ℤ)) N, ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        f ((T₁.toEquiv ^ i) ((T₂.toEquiv ^ j) x))) / (2 * N + 1) ^ 2 =
      twoSidedAvg T₂ (twoSidedAvg T₁ f N) N x := by
  have hpos : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
  simp only [twoSidedAvg]
  rw [Finset.sum_comm, ← Finset.sum_div, div_div, sq]

theorem measurable_twoSidedAvg (T : α ≃ᵐ α) {g : α → ℝ} (hg : Measurable g) (N : ℕ) :
    Measurable (twoSidedAvg T g N) :=
  (Finset.measurable_sum _ fun i _ => hg.comp (measurable_zpow T i)).div_const _

/-- The two-sided Birkhoff theorem in terms of `twoSidedAvg`. -/
theorem ae_tendsto_twoSidedAvg [IsFiniteMeasure μ] {T : α ≃ᵐ α} (hT : MeasurePreserving T μ μ)
    {g : α → ℝ} (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (fun N => twoSidedAvg T g N x) atTop
      (𝓝 (μ[g | MeasurableSpace.invariants T] x)) :=
  ae_tendsto_sum_zpow_div_condExp hT hg

/-- **Iterated square averages for measurable `f`.** -/
theorem ae_tendsto_squareAvg_of_measurable [IsProbabilityMeasure μ] {T₁ T₂ : α ≃ᵐ α}
    (h₁ : MeasurePreserving T₁ μ μ) (h₂ : MeasurePreserving T₂ μ μ) {r : ℝ≥0∞} (hr : 1 < r)
    {f : α → ℝ} (hfm : Measurable f) (hf : MemLp f r μ) :
    ∀ᵐ x ∂μ, Tendsto (fun N => twoSidedAvg T₂ (twoSidedAvg T₁ f N) N x) atTop
      (𝓝 (μ[μ[f | MeasurableSpace.invariants T₁] | MeasurableSpace.invariants T₂] x)) := by
  set f₁ := μ[f | MeasurableSpace.invariants T₁] with hf₁
  have hfi : Integrable f μ := hf.integrable hr.le
  have hf₁m : Measurable f₁ := measurable_condExp_invariants (μ := μ) (T := ⇑T₁) f
  have hf₁i : Integrable f₁ μ := integrable_condExp
  -- the errors of the first averaging
  set E : ℕ → α → ℝ := fun N y => twoSidedAvg T₁ f N y - f₁ y with hE
  have hEm : ∀ N, Measurable (E N) := fun N => (measurable_twoSidedAvg T₁ hfm N).sub hf₁m
  obtain ⟨g, hg, hgb⟩ := exists_memLp_twoSided_average_le' h₁ hr hf
  have hgi : Integrable g μ := hg.integrable hr.le
  set G : α → ℝ := fun y => g y + |f₁ y| with hG
  have hGi : Integrable G μ := hgi.add hf₁i.abs
  -- the good points
  set Good : α → Prop := fun y => Tendsto (fun N => E N y) atTop (𝓝 0) ∧ ∀ N, |E N y| ≤ G y
    with hGood
  have hgood : ∀ᵐ y ∂μ, Good y := by
    filter_upwards [ae_tendsto_twoSidedAvg h₁ hfi, hgb] with y hy hyb
    refine ⟨?_, fun N => ?_⟩
    · have := hy.sub_const (f₁ y)
      rwa [sub_self] at this
    · have h1 : |twoSidedAvg T₁ f N y| ≤ g y := by
        have hpos : (0 : ℝ) < 2 * N + 1 := by positivity
        rw [twoSidedAvg, abs_div, abs_of_pos hpos]
        exact (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hpos.le).trans (hyb N)
      calc |E N y| = |twoSidedAvg T₁ f N y - f₁ y| := rfl
        _ ≤ |twoSidedAvg T₁ f N y| + |f₁ y| := abs_sub _ _
        _ ≤ G y := by simp only [hG]; linarith
  -- the tail suprema
  set D : ℕ → α → ℝ := fun K y => ⨆ M : ℕ, |E (M + K) y| with hD
  have hDm : ∀ K, Measurable (D K) := fun K =>
    Measurable.iSup fun M => continuous_abs.measurable.comp (hEm (M + K))
  have hbdd : ∀ y, Good y → ∀ K, BddAbove (Set.range fun M : ℕ => |E (M + K) y|) :=
    fun y hy K => ⟨G y, by rintro _ ⟨M, rfl⟩; exact hy.2 (M + K)⟩
  have hED : ∀ y, Good y → ∀ K N, K ≤ N → |E N y| ≤ D K y := by
    intro y hy K N hKN
    have := le_ciSup (hbdd y hy K) (N - K)
    simp only [Nat.sub_add_cancel hKN] at this
    exact this
  have hDG : ∀ y, Good y → ∀ K, D K y ≤ G y := fun y hy K =>
    ciSup_le fun M => hy.2 (M + K)
  have hD0 : ∀ y, Good y → ∀ K, 0 ≤ D K y := fun y hy K =>
    (abs_nonneg _).trans (hED y hy K K le_rfl)
  have hDlim : ∀ y, Good y → Tendsto (fun K => D K y) atTop (𝓝 0) := by
    intro y hy
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.1 hy.1 (ε / 2) (half_pos hε)
    refine ⟨M₀, fun K hK => ?_⟩
    have hle : D K y ≤ ε / 2 := ciSup_le fun M => by
      have := hM₀ (M + K) (by omega)
      rw [Real.dist_eq, sub_zero] at this
      exact this.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hD0 y hy K)]
    linarith
  have hDi : ∀ K, Integrable (D K) μ := fun K =>
    hGi.mono' (hDm K).aestronglyMeasurable (by
      filter_upwards [hgood] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (hD0 y hy K)]
      exact hDG y hy K)
  have hDint : Tendsto (fun K => ∫ y, D K y ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence G (fun K => (hDm K).aestronglyMeasurable)
      hGi (fun K => by
        filter_upwards [hgood] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg (hD0 y hy K)]
        exact hDG y hy K)
      (by filter_upwards [hgood] with y hy using hDlim y hy)
    simpa only [integral_zero] using h
  -- the conditional expectations of the tail suprema are small somewhere along `K`
  set H : ℕ → α → ℝ := fun K => μ[D K | MeasurableSpace.invariants T₂] with hH
  have hHint : ∀ K, ∫ x, H K x ∂μ = ∫ x, D K x ∂μ := fun K =>
    integral_condExp (MeasurableSpace.invariants_le T₂)
  have hH0 : ∀ K, 0 ≤ᵐ[μ] H K := fun K => condExp_nonneg (by
    filter_upwards [hgood] with y hy using hD0 y hy K)
  have hsmall : ∀ᵐ x ∂μ, ∀ m : ℕ, ∃ K, H K x < 1 / (m + 1) := by
    rw [ae_all_iff]
    intro m
    set c : ℝ := 1 / (m + 1) with hc
    have hc0 : 0 < c := by positivity
    have hnull : μ (⋂ K, {x | c ≤ H K x}) = 0 := by
      have hle : ∀ K, μ.real (⋂ K, {x | c ≤ H K x}) ≤ (∫ x, D K x ∂μ) / c := by
        intro K
        have hm := mul_meas_ge_le_integral_of_nonneg (hH0 K) integrable_condExp c
        rw [hHint K] at hm
        rw [le_div_iff₀ hc0, mul_comm]
        exact (mul_le_mul_of_nonneg_left (measureReal_mono (iInter_subset _ K)) hc0.le).trans hm
      have hlim : Tendsto (fun K => (∫ x, D K x ∂μ) / c) atTop (𝓝 0) := by
        simpa only [zero_div] using hDint.div_const c
      have h0 : μ.real (⋂ K, {x | c ≤ H K x}) ≤ 0 := ge_of_tendsto' hlim hle
      have : μ.real (⋂ K, {x | c ≤ H K x}) = 0 := le_antisymm h0 measureReal_nonneg
      exact (measureReal_eq_zero_iff (measure_ne_top μ _)).1 this
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx
    simp only [mem_iInter, mem_ofPred_eq, not_forall, not_le] at hx
    exact hx
  -- Birkhoff for the tail suprema and for `f₁` along `T₂`
  have hbirkD : ∀ᵐ x ∂μ, ∀ K, Tendsto (fun N => twoSidedAvg T₂ (D K) N x) atTop (𝓝 (H K x)) :=
    ae_all_iff.2 fun K => ae_tendsto_twoSidedAvg h₂ (hDi K)
  have hbirkf : ∀ᵐ x ∂μ, Tendsto (fun N => twoSidedAvg T₂ f₁ N x) atTop
      (𝓝 (μ[f₁ | MeasurableSpace.invariants T₂] x)) := ae_tendsto_twoSidedAvg h₂ hf₁i
  have horbit : ∀ᵐ x ∂μ, ∀ j : ℤ, Good ((T₂.toEquiv ^ j) x) :=
    ae_all_iff.2 fun j => (measurePreserving_zpow h₂ j).quasiMeasurePreserving.ae hgood
  filter_upwards [hsmall, hbirkD, hbirkf, horbit] with x hxs hxD hxf hxo
  -- the second averages of the errors tend to zero
  have herr : Tendsto (fun N => twoSidedAvg T₂ (E N) N x) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨K, hK⟩ := hxs m
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hxD K).eventually (gt_mem_nhds hK))
    refine ⟨max K N₀, fun N hN => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have h1 := abs_twoSidedAvg_le T₂ (g := E N) (D := D K) N x fun j _ =>
      hED _ (hxo j) K N (le_of_max_le_left hN)
    have h2 := hN₀ N (le_of_max_le_right hN)
    linarith
  have hsplit : ∀ N, twoSidedAvg T₂ (twoSidedAvg T₁ f N) N x =
      twoSidedAvg T₂ (E N) N x + twoSidedAvg T₂ f₁ N x := by
    intro N
    rw [hE]
    simp only
    rw [twoSidedAvg_sub]
    ring
  have := herr.add hxf
  rw [zero_add] at this
  exact this.congr fun N => (hsplit N).symm

/-- **Iterated square averages (helper).** Iterated square averages converge to `E[E[f | 𝓘(T₁)] | 𝓘(T₂)]`. -/
theorem ae_tendsto_squareAverage_condExp_condExp' [IsProbabilityMeasure μ] {T₁ T₂ : α ≃ᵐ α}
    (h₁ : MeasurePreserving T₁ μ μ) (h₂ : MeasurePreserving T₂ μ μ) {r : ℝ≥0∞} (hr : 1 < r)
    {f : α → ℝ} (hf : MemLp f r μ) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => (∑ i ∈ Finset.Icc (-(N : ℤ)) N, ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        f ((T₁.toEquiv ^ i) ((T₂.toEquiv ^ j) x))) / (2 * N + 1) ^ 2) atTop
      (𝓝 (μ[μ[f | MeasurableSpace.invariants T₁] | MeasurableSpace.invariants T₂] x)) := by
  set f' := hf.aestronglyMeasurable.mk f with hf'def
  have hff' : f =ᵐ[μ] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hf'm : Measurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hmain := ae_tendsto_squareAvg_of_measurable h₁ h₂ hr hf'm (hf.ae_eq hff')
  have hc1 : μ[f | MeasurableSpace.invariants T₁] =ᵐ[μ] μ[f' | MeasurableSpace.invariants T₁] :=
    condExp_congr_ae hff'
  have hc2 : μ[μ[f | MeasurableSpace.invariants T₁] | MeasurableSpace.invariants T₂] =ᵐ[μ]
      μ[μ[f' | MeasurableSpace.invariants T₁] | MeasurableSpace.invariants T₂] :=
    condExp_congr_ae hc1
  have hall : ∀ᵐ x ∂μ, ∀ i j : ℤ, f ((T₁.toEquiv ^ i) ((T₂.toEquiv ^ j) x)) =
      f' ((T₁.toEquiv ^ i) ((T₂.toEquiv ^ j) x)) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    exact ((measurePreserving_zpow h₁ i).comp (measurePreserving_zpow h₂ j)).quasiMeasurePreserving.ae
      hff'
  filter_upwards [hmain, hc2, hall] with x hx hcx hxa
  rw [hcx]
  refine hx.congr fun N => ?_
  rw [← squareAvg_eq]
  simp only [hxa]

end AhlbergHoffman.A2
