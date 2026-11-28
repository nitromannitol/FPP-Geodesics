/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Interfaces.MI
import AhlbergHoffman.Strict.MI.MetricGraph.Walks
import AhlbergHoffman.Infra.Shape.Cylinder
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # The metric event of the long-geodesic extraction

The event depends on the edge weights only. In microscopic
coordinates, for the target `z = n x_n^⋆` it asks for

1. a geodesic `γ : 0 → z` (cost equal to the passage time) with at most
   `Klen · |z|₁` edges, which is `|γ| ≤ CNn`;
2. the single-pair bound `|T(0,z) - μ(z)| ≤ |z|₁^α`, which gives
   `|Q_n(γ)| ≤ q_n N` after the deterministic endpoint rounding;
3. the all-pairs lower bound `T(u,v) ≥ μ(v-u) - n^α - 2μ_max` for lattice pairs in
   the box `[-n^b, n^b]²` at `ℓ¹`-distance at most `C₀ n` (at vertices).

`metricEvent_compl_eventually_le` proves `ρ_n = P(M_nᶜ) → 0` from the three
proved metric inputs `MISinglePair`, `MIAllPairsLower`, `MILength`
(`AhlbergHoffman.Strict.MI.mi_holds`). No edge maximum is used. The length
constant `lengthConstant P F μ p = 4 m₁/ε₀ + 1` is the law-dependent constant of
`MILength`; constants may depend on the law.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.R415.Recipes.Extraction

open scoped Classical in
/-- The law-dependent geodesic-length factor `4 m₁/ε₀ + 1` of `MILength`,
and `1` if it is unavailable. -/
def lengthConstant (P : Measure Config) (F : Measure ℝ≥0) (μ : PlaneNorm) (p : ℝ) : ℝ :=
  if h : MILength P F μ p then 4 * meanWeight F / h.choose + 1 else 1

/-- The metric event `M_n` in microscopic coordinates,
for the target `z`, scale `n`, single-pair exponent `α` (`χ_L`),
geodesic-length factor `Klen`, box exponent `b` and distance constant `C₀`. -/
def MetricEvent (μ : PlaneNorm) (z : ℤ × ℤ) (n : ℕ) (α Klen b C₀ : ℝ) : Set Config :=
  {ω | (∃ γ : grid.Walk 0 z, walkCost ω γ = passageTime ω 0 z ∧
        (γ.length : ℝ) ≤ Klen * latticeL1 z) ∧
      |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| ≤ latticeL1 z ^ α ∧
      ∀ u v : ℤ × ℤ, (∀ i, |toPlane u i| ≤ (n : ℝ) ^ b) → (∀ i, |toPlane v i| ≤ (n : ℝ) ^ b) →
        planeL1 (toPlane v - toPlane u) ≤ C₀ * n →
        μ.1 (toPlane v - toPlane u) - (n : ℝ) ^ α - 2 * muMax μ ≤ passageTime ω u v}

theorem latticeL1_zero : latticeL1 0 = 0 := by
  simp [latticeL1, planeL1, toPlane]

theorem clippedWalkCost_top (ω : Config) {u v : ℤ × ℤ} (γ : grid.Walk u v) :
    clippedWalkCost ω ⊤ γ = (walkCost ω γ : ℝ) := by
  unfold clippedWalkCost walkCost
  rw [NNReal.coe_list_sum, List.map_map]
  congr 1

/-- A selected unclipped geodesic realizes the passage time. -/
theorem walkCost_eq_passageTime_of_selected {ω : Config} {z : ℤ × ℤ} {γ : grid.Walk 0 z}
    (h : IsSelectedGeodesic ω ⊤ γ) : walkCost ω γ = passageTime ω 0 z := by
  apply le_antisymm _ (Shape.passageTime_le_walkCost ω γ)
  have := MetricGraph.nonempty_latticeWalk 0 z
  apply le_ciInf
  intro other
  have h2 := h.2.1 other
  rw [clippedWalkCost_top, clippedWalkCost_top] at h2
  exact_mod_cast h2

/-- The vertex form of the all-pairs event is contained in the metric-graph one. -/
theorem allPairs_vertex_subset (μ : PlaneNorm) (n : ℕ) (α b C₀ : ℝ) :
    {ω : Config | ¬ ∀ u v : ℤ × ℤ, (∀ i, |toPlane u i| ≤ (n : ℝ) ^ b) →
        (∀ i, |toPlane v i| ≤ (n : ℝ) ^ b) → planeL1 (toPlane v - toPlane u) ≤ C₀ * n →
        μ.1 (toPlane v - toPlane u) - (n : ℝ) ^ α - 2 * muMax μ ≤ passageTime ω u v} ⊆
      {ω | ∃ xy : MetricGraphPairs n b C₀,
        (metricGraphPassageTime ω xy.val.1 xy.val.2 : ℝ) <
          μ.1 (xy.val.2.val - xy.val.1.val) - (n : ℝ) ^ α - 2 * muMax μ} := by
  intro ω hω
  simp only [mem_ofPred_eq, not_forall, not_le] at hω ⊢
  obtain ⟨u, v, hu, hv, hd, hlt⟩ := hω
  refine ⟨⟨(MetricGraph.vertex u, MetricGraph.vertex v), hu, hv, hd⟩, ?_⟩
  change (metricGraphPassageTime ω (MetricGraph.vertex u) (MetricGraph.vertex v) : ℝ) <
    μ.1 (toPlane v - toPlane u) - (n : ℝ) ^ α - 2 * muMax μ
  rw [MetricGraph.passageTime_vertex]
  exact hlt

/-- `C x^s e^{-c x^r} → 0` along the integers, for `0 < r`, `0 < c`. -/
theorem tendsto_rpow_mul_exp_neg_rpow {s r c C : ℝ} (hr : 0 < r) (hc : 0 < c) :
    Tendsto (fun n : ℕ => C * ((n : ℝ) ^ s * Real.exp (-c * (n : ℝ) ^ r))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ r) atTop atTop :=
    (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s / r) c hc).comp h1
  have h3 := h2.const_mul C
  rw [mul_zero] at h3
  apply h3.congr'
  filter_upwards [eventually_ge_atTop 0] with n _
  simp only [Function.comp_apply]
  rw [← Real.rpow_mul (Nat.cast_nonneg n), show r * (s / r) = s by field_simp]

section Probability

variable {P : Measure Config}

/-- The all-pairs failure probability tends to zero. -/
theorem allPairs_compl_tendsto {μ : PlaneNorm} {p : ℝ} (hAP : MIAllPairsLower P μ p)
    {α b C₀ : ℝ} (hb : 1 ≤ b) (hC₀ : 1 ≤ C₀) (hα : chi p < α) (hα1 : α < 1)
    (hα0 : 0 < α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, P {ω : Config | ¬ ∀ u v : ℤ × ℤ, (∀ i, |toPlane u i| ≤ (n : ℝ) ^ b) →
        (∀ i, |toPlane v i| ≤ (n : ℝ) ^ b) → planeL1 (toPlane v - toPlane u) ≤ C₀ * n →
        μ.1 (toPlane v - toPlane u) - (n : ℝ) ^ α - 2 * muMax μ ≤ passageTime ω u v} ≤
      ENNReal.ofReal ε := by
  obtain ⟨C, c, _, hc, n₀, _, hbound⟩ := hAP b C₀ α hb hC₀ hα hα1
  have ht := tendsto_rpow_mul_exp_neg_rpow (s := 4 * b + 4) (C := C) (by positivity : 0 < α / 8) hc
  filter_upwards [eventually_ge_atTop n₀, ht.eventually (eventually_le_nhds hε)] with n hn hsmall
  refine (measure_mono (allPairs_vertex_subset μ n α b C₀)).trans ?_
  refine (hbound n hn).1.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← mul_assoc] at hsmall
  exact hsmall

/-- The single-pair failure probability tends to zero. -/
theorem singlePair_compl_tendsto {μ : PlaneNorm} {p : ℝ} (hp : 1 < p)
    (hSP : MISinglePair P μ p) {α : ℝ} (hα : chi p < α) (hα1 : α < 1)
    (z : ℕ → ℤ × ℤ) (hz : Tendsto (fun n => latticeL1 (z n)) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      P {ω : Config | ¬ |(passageTime ω 0 (z n) : ℝ) - μ.1 (toPlane (z n))| ≤
        latticeL1 (z n) ^ α} ≤ ENNReal.ofReal ε := by
  obtain ⟨C, c, Cα, _, hc, _, hbound⟩ := hSP α hα hα1
  have hq : 0 < (p - 1) / 8 := by linarith
  have hf : Tendsto (fun x : ℝ => C * Real.exp (-c * x ^ (1 / 4 : ℝ)) + Cα * x ^ (-((p - 1) / 8)))
      atTop (𝓝 0) := by
    have he : Tendsto (fun x : ℝ => Real.exp (-c * x ^ (1 / 4 : ℝ))) atTop (𝓝 0) := by
      have h1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul_atTop hc
      have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
      refine h2.congr (fun x => ?_)
      simp only [Function.comp_apply, neg_mul]
    have h3 := (he.const_mul C).add ((tendsto_rpow_neg_atTop hq).const_mul Cα)
    simpa only [mul_zero, add_zero] using h3
  filter_upwards [hz.eventually (hf.eventually (eventually_le_nhds hε)),
    hz.eventually (eventually_gt_atTop 0)] with n hsmall hpos
  have hz0 : z n ≠ 0 := by
    rintro h
    rw [h, latticeL1_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨hlo, hhi⟩ := hbound (z n) hz0
  have hsub : {ω : Config | ¬ |(passageTime ω 0 (z n) : ℝ) - μ.1 (toPlane (z n))| ≤
      latticeL1 (z n) ^ α} ⊆
      {ω | (passageTime ω 0 (z n) : ℝ) < μ.1 (toPlane (z n)) - latticeL1 (z n) ^ α} ∪
      {ω | (passageTime ω 0 (z n) : ℝ) > μ.1 (toPlane (z n)) + latticeL1 (z n) ^ α} := by
    intro ω hω
    simp only [mem_ofPred_eq, abs_le, not_and_or, not_le] at hω
    rcases hω with h | h
    · exact Or.inl (by simp only [mem_ofPred_eq]; linarith)
    · exact Or.inr (by simp only [mem_ofPred_eq]; linarith)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hlo hhi).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hneg : -(p - 1) / 8 = -((p - 1) / 8) := by ring
  rw [hneg]
  exact hsmall

/-- A geodesic with at most `Klen |z|₁` edges exists with
probability tending to one, for the law-dependent `Klen` of `MILength`. -/
theorem length_compl_tendsto {F : Measure ℝ≥0} [IsProbabilityMeasure F] {μ : PlaneNorm}
    {p : ℝ} (hp : 1 < p) (hL : MILength P F μ p)
    (z : ℕ → ℤ × ℤ) (hz : Tendsto (fun n => latticeL1 (z n)) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      P {ω : Config | ¬ ∃ γ : grid.Walk 0 (z n), walkCost ω γ = passageTime ω 0 (z n) ∧
        (γ.length : ℝ) ≤ lengthConstant P F μ p * latticeL1 (z n)} ≤ ENNReal.ofReal ε := by
  have hK : lengthConstant P F μ p = 4 * meanWeight F / hL.choose + 1 := by
    unfold lengthConstant
    exact dite_eq_left hL
  obtain ⟨cCheap, Ccheap, Cℓ, cLen, Clen, hε₀, _, _, _, hcLen, hClen, M₀, _, γ, hsel, _,
    htail, _, _⟩ := hL.choose_spec
  set ε₀ := hL.choose
  have hm₁ : 0 ≤ meanWeight F := integral_nonneg (fun t => NNReal.coe_nonneg t)
  have hK0 : 0 ≤ 4 * meanWeight F / ε₀ := by positivity
  have hf : Tendsto (fun x : ℝ => Clen * x ^ (1 - p) + Clen * Real.exp (-cLen * x))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (1 - p)) atTop (𝓝 0) := by
      have := tendsto_rpow_neg_atTop (show 0 < p - 1 by linarith)
      simpa only [neg_sub] using this
    have h2 : Tendsto (fun x : ℝ => Real.exp (-cLen * x)) atTop (𝓝 0) := by
      have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hcLen)
      refine h.congr (fun x => ?_)
      simp only [Function.comp_apply, id, neg_mul]
    have h3 := (h1.const_mul Clen).add (h2.const_mul Clen)
    simpa only [mul_zero, add_zero] using h3
  filter_upwards [hz.eventually (hf.eventually (eventually_le_nhds hε)),
    hz.eventually (eventually_ge_atTop 1)] with n hsmall hone
  set L := latticeL1 (z n)
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hone
  have hz0 : z n ≠ 0 := by
    rintro h
    have : L = 0 := by simp only [L, h, latticeL1_zero]
    linarith
  let m : ℕ := ⌊(4 * meanWeight F / ε₀ + 1) * L⌋₊ + 1
  have hmL : (4 * meanWeight F / ε₀ + 1) * L < m := by
    simp only [m]
    push_cast
    exact Nat.lt_floor_add_one _
  have hmK : (4 * meanWeight F / ε₀) * L ≤ (m : ℝ) := by nlinarith
  have hmL' : L ≤ (m : ℝ) := by nlinarith
  have hsub : {ω : Config | ¬ ∃ γ : grid.Walk 0 (z n), walkCost ω γ = passageTime ω 0 (z n) ∧
        (γ.length : ℝ) ≤ lengthConstant P F μ p * L} ⊆
      {ω | ¬ IsSelectedGeodesic ω (⟨⊤, le_top⟩ : ClippingLevel M₀).val
        (γ ⟨⊤, le_top⟩ (z n) ω)} ∪ {ω | m ≤ (γ ⟨⊤, le_top⟩ (z n) ω).length} := by
    intro ω hω
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_le] at hc
    apply hω
    refine ⟨γ ⟨⊤, le_top⟩ (z n) ω, walkCost_eq_passageTime_of_selected hc.1, ?_⟩
    have hlt : ((γ ⟨⊤, le_top⟩ (z n) ω).length : ℝ) < m := by exact_mod_cast hc.2
    have hfl : ((γ ⟨⊤, le_top⟩ (z n) ω).length : ℝ) ≤ ⌊(4 * meanWeight F / ε₀ + 1) * L⌋₊ := by
      have h1 : (γ ⟨⊤, le_top⟩ (z n) ω).length < m := hc.2
      have h2 : (γ ⟨⊤, le_top⟩ (z n) ω).length ≤ ⌊(4 * meanWeight F / ε₀ + 1) * L⌋₊ := by omega
      exact_mod_cast h2
    rw [hK]
    exact hfl.trans (Nat.floor_le (by positivity))
  have hnull : P {ω | ¬ IsSelectedGeodesic ω (⟨⊤, le_top⟩ : ClippingLevel M₀).val
      (γ ⟨⊤, le_top⟩ (z n) ω)} = 0 := by
    have h := (hsel ⟨⊤, le_top⟩ (z n)).2
    rw [ae_iff] at h
    exact h
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [hnull, zero_add]
  refine (htail (z n) hz0 m hmK).trans (ENNReal.ofReal_le_ofReal ?_)
  refine le_trans ?_ hsmall
  have hmpos : 0 < (m : ℝ) := hL0.trans_le hmL'
  have hpow : (m : ℝ) ^ (-p) ≤ L ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos hL0 hmL' (by linarith)
  have hexp : Real.exp (-cLen * m) ≤ Real.exp (-cLen * L) := by
    apply Real.exp_le_exp.2
    nlinarith
  have hLp : L * L ^ (-p) = L ^ (1 - p) := by
    rw [Real.rpow_sub hL0, Real.rpow_one, Real.rpow_neg hL0.le, div_eq_mul_inv]
  calc Clen * L * (m : ℝ) ^ (-p) + Clen * Real.exp (-cLen * m)
      ≤ Clen * L * L ^ (-p) + Clen * Real.exp (-cLen * L) := by
        gcongr
    _ = Clen * L ^ (1 - p) + Clen * Real.exp (-cLen * L) := by rw [mul_assoc, hLp]

/-- **The metric event fails with vanishing probability.** The failure probability `ρ_n`
of the metric event tends to zero, for every target sequence with `|z_n|₁ → ∞`. -/
theorem metricEvent_compl_eventually_le {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {μ : PlaneNorm} {p : ℝ} (hp : 1 < p)
    (hSP : MISinglePair P μ p) (hAP : MIAllPairsLower P μ p) (hL : MILength P F μ p)
    {α b C₀ : ℝ} (hα : chi p < α) (hα1 : α < 1) (hα0 : 0 < α) (hb : 1 ≤ b) (hC₀ : 1 ≤ C₀)
    (z : ℕ → ℤ × ℤ) (hz : Tendsto (fun n => latticeL1 (z n)) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      P (MetricEvent μ (z n) n α (lengthConstant P F μ p) b C₀)ᶜ ≤ ENNReal.ofReal ε := by
  have hε3 : 0 < ε / 3 := by positivity
  filter_upwards [length_compl_tendsto hp hL z hz hε3,
    singlePair_compl_tendsto hp hSP hα hα1 z hz hε3,
    allPairs_compl_tendsto (μ := μ) hAP hb hC₀ hα hα1 hα0 hε3] with n h1 h2 h3
  have hsub : (MetricEvent μ (z n) n α (lengthConstant P F μ p) b C₀)ᶜ ⊆
      ({ω : Config | ¬ ∃ γ : grid.Walk 0 (z n), walkCost ω γ = passageTime ω 0 (z n) ∧
        (γ.length : ℝ) ≤ lengthConstant P F μ p * latticeL1 (z n)} ∪
      {ω : Config | ¬ |(passageTime ω 0 (z n) : ℝ) - μ.1 (toPlane (z n))| ≤
        latticeL1 (z n) ^ α}) ∪
      {ω : Config | ¬ ∀ u v : ℤ × ℤ, (∀ i, |toPlane u i| ≤ (n : ℝ) ^ b) →
        (∀ i, |toPlane v i| ≤ (n : ℝ) ^ b) → planeL1 (toPlane v - toPlane u) ≤ C₀ * n →
        μ.1 (toPlane v - toPlane u) - (n : ℝ) ^ α - 2 * muMax μ ≤ passageTime ω u v} := by
    intro ω hω
    simp only [MetricEvent, mem_compl_iff, mem_ofPred_eq, not_and_or] at hω
    simp only [mem_union, mem_ofPred_eq]
    tauto
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add ((measure_union_le _ _).trans (add_le_add h1 h2)) h3).trans ?_
  rw [← ENNReal.ofReal_add hε3.le hε3.le, ← ENNReal.ofReal_add (by positivity) hε3.le]
  apply ENNReal.ofReal_le_ofReal
  linarith

end Probability

end AhlbergHoffman.Strict.R415.Recipes.Extraction
