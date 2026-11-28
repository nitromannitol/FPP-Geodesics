/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.CutMassCovariant
public import AhlbergHoffman.Infra.WeakLimit
public import AhlbergHoffman.A2.PartA.EndCongrAux
public import AhlbergHoffman.A2.PartA.TheoremC.SublevelAuxShift
public import Mathlib.Probability.CDF

/-!
# Weak-limit subsequences, atomless windows and the cell-average identity
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

variable {Ωs : Set Config}

/-! ### A window for `Λ` -/

/-- **A window for `Λ`**: if `E` is a Borel event with `P(E) > 0` and
`Λ : Ω → [0, 1]` on `E` is Borel, then for every `η > 0` there are `0 ≤ λ₁ ≤ λ₂ ≤ 1` with `λ₂ - λ₁ ≤ η` and
`P(E ∩ {Λ ∈ [λ₁, λ₂]}) > 0` (partition `[0, 1]` into `⌈1/η⌉` closed intervals; subadditivity). -/
theorem exists_lambda_window_proof (P : Measure Config) [IsProbabilityMeasure P] (E : Set Config)
    (hpos : 0 < P E) (Lam : Config → ℝ)
    (hΛ : ∀ ω ∈ E, Lam ω ∈ Icc (0 : ℝ) 1) {η : ℝ} (hη : 0 < η) :
    ∃ l₁ l₂ : ℝ, 0 ≤ l₁ ∧ l₁ ≤ l₂ ∧ l₂ ≤ 1 ∧ l₂ - l₁ ≤ η ∧ 0 < P (E ∩ Lam ⁻¹' Icc l₁ l₂) := by
  set n : ℕ := ⌈1 / η⌉₊ with hn
  have hn1 : (1 : ℝ) / η ≤ n := Nat.le_ceil _
  have hnpos : 0 < n := by
    rw [hn]; exact Nat.ceil_pos.2 (by positivity)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hcover : E ⊆ ⋃ i ∈ Finset.range n,
      (E ∩ Lam ⁻¹' Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n)) := by
    intro ω hω
    obtain ⟨h0, h1⟩ := hΛ ω hω
    set t := Lam ω
    simp only [mem_iUnion, Finset.mem_range, exists_prop]
    refine ⟨min ⌊t * n⌋₊ (n - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hnpos one_pos), hω, ?_⟩
    simp only [mem_preimage, mem_Icc]
    have ht : 0 ≤ t * n := by positivity
    by_cases h : ⌊t * n⌋₊ ≤ n - 1
    · rw [min_eq_left h]
      have a1 := Nat.floor_le ht
      have a2 := Nat.lt_floor_add_one (t * n)
      constructor
      · rw [div_le_iff₀ hnR]; linarith
      · rw [le_div_iff₀ hnR]; linarith
    · rw [min_eq_right (not_le.1 h).le]
      have h2 : (n : ℝ) ≤ t * n := by
        have := (Nat.le_floor_iff ht).1 (show n ≤ ⌊t * n⌋₊ by omega)
        exact_mod_cast this
      have h3 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [h3]
      constructor
      · rw [div_le_iff₀ hnR]; nlinarith
      · rw [le_div_iff₀ hnR]; nlinarith
  by_contra hcon
  push Not at hcon
  have hzero : ∀ i ∈ Finset.range n, P (E ∩ Lam ⁻¹' Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n)) = 0 := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have hle : ((i : ℝ) + 1) ≤ n := by exact_mod_cast hi'
    refine nonpos_iff_eq_zero.1 (hcon _ _ (by positivity) ?_ ?_ ?_)
    · gcongr; linarith
    · rw [div_le_one hnR]; exact hle
    · have : ((i : ℝ) + 1) / n - (i : ℝ) / n = 1 / n := by field_simp; ring
      rw [this, div_le_iff₀ hnR]
      calc (1 : ℝ) = (1 / η) * η := by field_simp
        _ ≤ n * η := by gcongr
        _ = η * n := mul_comm _ _
  have : P E = 0 := by
    refine nonpos_iff_eq_zero.1 ?_
    calc P E ≤ P (⋃ i ∈ Finset.range n, (E ∩ Lam ⁻¹' Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n))) :=
          measure_mono hcover
      _ ≤ ∑ i ∈ Finset.range n, P (E ∩ Lam ⁻¹' Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n)) :=
          measure_biUnion_finset_le _ _
      _ = 0 := Finset.sum_eq_zero hzero
  exact hpos.ne' this

/-! ### Atomless measures on short intervals -/

private theorem limSel_cdf_leftLim (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ x : ℝ, μ {x} = 0)
    (a : ℝ) : Function.leftLim (cdf μ) a = cdf μ a := by
  have h1 : (cdf μ).measure {a} = 0 := by rw [measure_cdf]; exact hμ a
  rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at h1
  exact le_antisymm ((cdf μ).mono.leftLim_le le_rfl) (by linarith)

private theorem limSel_cdf_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ x : ℝ, μ {x} = 0) : Continuous (cdf μ) := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  rw [(cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim, limSel_cdf_leftLim μ hμ,
    StieltjesFunction.rightLim_eq]

private theorem limSel_measure_Icc_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ x : ℝ, μ {x} = 0) (x y : ℝ) : μ (Icc x y) ≤ ENNReal.ofReal (cdf μ y - cdf μ x) := by
  have := (cdf μ).measure_Icc x y
  rw [measure_cdf, limSel_cdf_leftLim μ hμ] at this
  exact this.le

private theorem limSel_cdf_window (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ x : ℝ, μ {x} = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, y - x ≤ δ → cdf μ y - cdf μ x ≤ 1 / 2 := by
  have hc := limSel_cdf_continuous μ hμ
  have hmono := (cdf μ).mono
  obtain ⟨a, ha⟩ := eventually_atBot.1 ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds
    (show (0 : ℝ) < 1 / 8 by norm_num)))
  obtain ⟨b, hb⟩ := eventually_atTop.1 ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds
    (show (7 / 8 : ℝ) < 1 by norm_num)))
  have hab : a < b := by
    by_contra h
    push Not at h
    have := hmono h
    have h1 := ha a le_rfl
    have h2 := hb b le_rfl
    linarith
  have huc := (isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨δ0, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc (1 / 4) (by norm_num)
  refine ⟨δ0 / 2, by positivity, fun x y hxy => ?_⟩
  have n0 := cdf_nonneg μ
  have n1 := cdf_le_one μ
  rcases le_total y x with hyx | hyx
  · have := hmono hyx; linarith [n0 x]
  by_cases hya : y ≤ a
  · have := ha y hya; linarith [n0 x]
  by_cases hxb : b ≤ x
  · have := hb x hxb; linarith [n1 y]
  push Not at hya hxb
  have hx' : max x a ∈ Icc a b := ⟨le_max_right _ _, max_le hxb.le hab.le⟩
  have hy' : min y b ∈ Icc a b := ⟨le_min hya.le hab.le, min_le_right _ _⟩
  have hd : dist (max x a) (min y b) < δ0 := by
    rw [Real.dist_eq, abs_lt]
    have h1 : x ≤ max x a := le_max_left _ _
    have h2 : min y b ≤ y := min_le_left _ _
    have h3 : max x a ≤ min y b := le_min (max_le hyx hya.le) (max_le hxb.le hab.le)
    constructor <;> linarith
  have hm := hδ _ hx' _ hy' hd
  rw [Real.dist_eq, abs_lt] at hm
  have hlow : cdf μ (max x a) - cdf μ x ≤ 1 / 8 := by
    rcases le_total a x with h | h
    · rw [max_eq_left h]; linarith
    · rw [max_eq_right h]; have := ha a le_rfl; linarith [n0 x]
  have hhigh : cdf μ y - cdf μ (min y b) ≤ 1 / 8 := by
    rcases le_total y b with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; have := hb b le_rfl; linarith [n1 y]
  linarith [hm.1]

/-- **Atomless measures on short intervals**: for an atomless probability measure `μ` on
`ℝ` and `c > 0` there is `η > 0` with `μ(I) ≤ 1/2` for every closed interval `I` of length `≤ η c` (the
distribution function is uniformly continuous: `lim_{η↓0} sup_{|I| ≤ η} μ(I) = 0`). -/
theorem exists_eta_measure_Icc_le_proof (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ x : ℝ, μ {x} = 0) {c : ℝ}
    (hc : 0 < c) : ∃ η : ℝ, 0 < η ∧ ∀ x y : ℝ, y - x ≤ η * c → μ (Icc x y) ≤ 1 / 2 := by
  obtain ⟨δ, hδ, h⟩ := limSel_cdf_window μ hμ
  refine ⟨δ / c, by positivity, fun x y hxy => ?_⟩
  have hxy' : y - x ≤ δ := by rwa [div_mul_cancel₀ _ hc.ne'] at hxy
  calc μ (Icc x y) ≤ ENNReal.ofReal (cdf μ y - cdf μ x) := limSel_measure_Icc_le μ hμ x y
    _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal (h x y hxy')
    _ = 1 / 2 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

/-! ### A weakly convergent subsequence of flow laws -/

/-- **A weakly convergent subsequence of flow laws**, in the variant `_of`: the tightness of the flow laws (they are
probability measures and form a tight family) is an explicit hypothesis. Along any `L`, a subsequence has flow laws
`ν_{L_{φ m}} ⇒ ν` (Prokhorov's theorem). -/
theorem exists_subseq_flowLaw_tendsto_of {Ωs : Set Config} (P : Measure Config) [IsProbabilityMeasure P]
    {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hflow : ∀ N, AEMeasurable (fun p : Config × (ℤ × ℤ) => (p.1, flowN M Gm Ωs N p.1 p.2))
      (P.prod (uniformBox N)))
    (hprob : ∀ N, IsProbabilityMeasure (flowLaw P M Gm Ωs N (hflow N)))
    (htight : IsTightMeasureSet {μ | ∃ N, μ = flowLaw P M Gm Ωs N (hflow N)}) (L : ℕ → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (νs : ℕ → ProbabilityMeasure (Config × FlowSpace)) (ν : ProbabilityMeasure (Config × FlowSpace)),
        (∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L (φ m)) h) ∧
          Tendsto νs atTop (𝓝 ν) := by
  let μs : ℕ → ProbabilityMeasure (Config × FlowSpace) := fun m =>
    ⟨flowLaw P M Gm Ωs (L m) (hflow (L m)), hprob (L m)⟩
  have ht : IsTightMeasureSet (Set.range fun m => (μs m : Measure (Config × FlowSpace))) := by
    refine htight.subset ?_
    rintro _ ⟨m, rfl⟩
    exact ⟨L m, rfl⟩
  obtain ⟨ν, φ, hφ, hlim⟩ := AhlbergHoffman.WeakLimit.exists_subseq_tendsto_of_isTightMeasureSet μs ht
  exact ⟨φ, hφ, fun m => μs (φ m), ν, fun m => ⟨hflow _, rfl⟩, hlim⟩

/-! ### The flow identity -/

private theorem limSel_endsLE_right {E a b c : ℕ → ℤ × ℤ} (hc : Coalesce b c) (h : EndsLE E a b) :
    EndsLE E a c := by
  rcases h with h | h | h
  · exact Or.inl (AhlbergHoffman.A2.PartA.coalesce_trans h hc)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr
      ((AhlbergHoffman.A2.PartA.endsCCW_congr_coalesce_aux hc).1 h.rotate.rotate).rotate)

private theorem limSel_cutMass_congr {m : ProbabilityMeasure (ℕ → ℤ × ℤ)} {ω : Config} {u : ℤ × ℤ}
    {E g g' : ℕ → ℤ × ℤ} (h : Coalesce g g') : cutMass m ω u E g = cutMass m ω u E g' := by
  unfold cutMass
  congr 2
  ext x
  exact and_congr_right fun _ => ⟨limSel_endsLE_right h,
    limSel_endsLE_right (AhlbergHoffman.A2.PartA.coalesce_symmetric h)⟩

private theorem limSel_blockOrigin_zero {N : ℕ} {U : ℤ × ℤ} (hU : U ∈ boxFinset N) :
    blockOrigin N U 0 = U := by
  rw [mem_boxFinset, abs_le, abs_le] at hU
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hU
  have key : ∀ a : ℤ, -(N : ℤ) ≤ a → a ≤ N → (0 - a + N) / (2 * N + 1) = 0 := fun a ha1 ha2 =>
    Int.ediv_eq_zero_of_lt (by linarith) (by linarith)
  simp only [blockOrigin, Prod.fst_zero, Prod.snd_zero, key _ h1 h2, key _ h3 h4]
  simp

/-- **The flow identity**: under A2, almost surely, for every `N`
and offset `U ∈ K_N`, `M_0^N[Γ⋆, end h(ω)] = |K_N|⁻¹ ∑_{u ∈ U + K_N} M_0^{θ_u ω}[Γ⋆, end 𝒢^{(u)}(0)]` with
`𝒢^{(u)}(0) = h(u; ω) - u` (all-root coalescence: `end h(u) = end h(0)`, and the cut mass depends only on the
end; covariance of the cut masses with `z = u`; `cellMass` at `v = 0`, `U ∈ K_N` has block origin `U`). -/
theorem ae_cellMass_eq_avg_shift_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a : Plane →L[ℝ] ℝ}
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm (-a))
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) :
    ∀ᵐ ω ∂P, ∀ (N : ℕ) (U : ℤ × ℤ), U ∈ boxFinset N →
      cellMass M (Gm ω 0) N ω U 0 (H ω 0) = ((boxFinset N).card : ℝ)⁻¹ *
        ∑ k ∈ boxFinset N, cutMass (M (latticeShift (U + k) ω) 0) (latticeShift (U + k) ω) 0
          (Gm (latticeShift (U + k) ω) 0) (fun j => H ω (U + k) j - (U + k)) := by
  filter_upwards [hH, ae_cutMass_latticeShift_proof P hP M hM hGm] with ω hroot hcut
  intro N U hU
  unfold cellMass
  rw [limSel_blockOrigin_zero hU, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  set u : ℤ × ℤ := U + k with hu
  have hg : (fun j => H ω u j - u) ∈ rays (latticeShift u ω) 0 := by
    rw [AhlbergHoffman.A2.PartA.theoremC_mem_rays_latticeShift_iff]
    simpa using hroot.1.1 u
  have h1 := hcut u 0 _ hg
  simp only [zero_add, sub_add_cancel] at h1
  rw [h1]
  exact limSel_cutMass_congr (hroot.1.2 0 u)

end AhlbergHoffman.A2.PartD
