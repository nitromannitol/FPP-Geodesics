/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.FlowLaw
public import AhlbergHoffman.A2.PartD.Route.CutMassMeasurable
public import AhlbergHoffman.A2.PartD.Route.MetricEventMeasurable
public import Mathlib.Analysis.Convex.Integral

/-!
# The concentration limit of the mixtures and the tail of the non-affinity argument

`ConcLimit` packages what the chain of weak-limit statements and the mean gap mass deliver
for Borel sets `S_m ⊆ E_* × K_{L_m}` of mass at least `q_* > 0`: along a subsequence the normalized
integrals `q_m⁻¹ E[1_{S_m} M_0^{L_m}[Γ⋆, end h]]` converge to a value in `[c_a + λ₁ (c_b - c_a),
c_a + λ₂ (c_b - c_a)]`. From it, `conc_tendsto_zero_of` proves that a convex set of values disjoint from this
interval is visited by the cell mass with vanishing probability.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

/-- The concentration limit interface: for every `L_m → ∞` along which the
affine estimate holds on `E_*`, every sequence of Borel sets `S_m ⊆ E_* × K_{L_m}` of mass at least `q_* > 0`
has a subsequence along which `q_m⁻¹ E[1_{S_m} M_0^{L_m}[Γ⋆, end h]]` converges to a value in `[lo, hi]`
(`lo = c_a + λ₁ (c_b - c_a)`, `hi = c_a + λ₂ (c_b - c_a)`). -/
def ConcLimit (P : Measure Config) (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (a b : Plane →L[ℝ] ℝ) (Es : Set Config) (Lam : Config → ℝ)
    (l₁ l₂ lo hi : ℝ) : Prop :=
  ∀ L : ℕ → ℕ, Tendsto L atTop atTop →
    (∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂ ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |B ω 0 z - a (toPlane z) - Lam ω * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0)) →
    ∀ S : ℕ → Set (Config × (ℤ × ℤ)), (∀ m, MeasurableSet (S m)) → (∀ m, ∀ p ∈ S m, p.1 ∈ Es) →
      ∀ {qs : ℝ}, 0 < qs → (∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ℓ ∈ Icc lo hi,
          Tendsto (fun m => ((P.prod (uniformBox (L (φ m)))) (S (φ m))).toReal⁻¹ *
            ∫ p in S (φ m), cellMass M (Gm p.1 0) (L (φ m)) p.1 p.2 0 (H p.1 0)
              ∂(P.prod (uniformBox (L (φ m))))) atTop (𝓝 ℓ)

/-- The cell mass at the end of `H`, set to `0` off the metric event, as a function of `(ω, U)`. -/
noncomputable def cmPlus (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (Gm H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (N : ℕ) (p : Config × (ℤ × ℤ)) : ℝ :=
  (∑ k ∈ boxFinset N, {ω : Config | IsMetricConfig ω}.indicator
      (fun ω => cutMass (M ω (blockOrigin N p.2 0 + k)) ω (blockOrigin N p.2 0 + k) (Gm ω 0) (H ω 0))
      p.1) / ((boxFinset N).card : ℝ)

theorem cmPlus_eq {M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ)}
    {Gm H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {N : ℕ} {p : Config × (ℤ × ℤ)} (hp : IsMetricConfig p.1) :
    cmPlus M Gm H N p = cellMass M (Gm p.1 0) N p.1 p.2 0 (H p.1 0) := by
  unfold cmPlus cellMass
  have : p.1 ∈ {ω : Config | IsMetricConfig ω} := hp
  simp only [Set.indicator_of_mem this]

theorem measurable_cmPlus {M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ)}
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : ∀ x k, Measurable fun ω => Gm ω x k)
    {H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hHm : ∀ x k, Measurable fun ω => H ω x k) (N : ℕ) :
    Measurable (cmPlus M Gm H N) := by
  refine measurable_from_prod_countable_left fun U => ?_
  unfold cmPlus
  refine Measurable.div_const (Finset.measurable_sum _ fun k _ => ?_) _
  have h0 : Measurable fun ω : Config => H ω 0 := measurable_pi_iff.2 (hHm 0)
  have := (measurable_cutMass_indicator_metric M hM hGm (blockOrigin N U 0 + k)).comp
    (measurable_id.prodMk h0)
  exact this

theorem measurableSet_cmPlus_preimage {M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ)}
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : ∀ x k, Measurable fun ω => Gm ω x k)
    {H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hHm : ∀ x k, Measurable fun ω => H ω x k) (N : ℕ)
    {Es : Set Config} (hEs : MeasurableSet Es) {Rs : Set ℝ} (hRm : MeasurableSet Rs) :
    MeasurableSet {p : Config × (ℤ × ℤ) | p.1 ∈ Es ∧ IsMetricConfig p.1 ∧ cmPlus M Gm H N p ∈ Rs} :=
  (hEs.preimage measurable_fst).inter
    ((measurableSet_isMetricConfig_proof.preimage measurable_fst).inter
      ((measurable_cmPlus hM hGm hHm N) hRm))

/-- Almost every `(ω, U)` for `P ⊗ Unif(K_N)` has `ω` on the metric event. -/
theorem measure_prod_not_metric (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (N : ℕ) : (P.prod (uniformBox N)) {p : Config × (ℤ × ℤ) | ¬ IsMetricConfig p.1} = 0 := by
  have h : {p : Config × (ℤ × ℤ) | ¬ IsMetricConfig p.1} =
      {ω : Config | ¬ IsMetricConfig ω} ×ˢ (univ : Set (ℤ × ℤ)) := by
    ext p; simp
  rw [h, Measure.prod_prod]
  have : P {ω : Config | ¬ IsMetricConfig ω} = 0 := ae_iff.1 (ae_isMetricConfig P hP)
  rw [this, zero_mul]

/-- **The tail of the concentration claim**: given the
concentration limit, a convex measurable set `Rs` of values whose closure misses `[lo, hi]` is visited by the
cell mass `M_0^{L_m}[Γ⋆, end h]` on `E_*` with probability tending to `0`. -/
theorem conc_tendsto_zero_of (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ)}
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : ∀ x k, Measurable fun ω => Gm ω x k)
    {H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hHm : ∀ x k, Measurable fun ω => H ω x k)
    {B : Config → ℤ × ℤ → ℤ × ℤ → ℝ} {a b : Plane →L[ℝ] ℝ} {Es : Set Config}
    (hEs : MeasurableSet Es) {Lam : Config → ℝ} {l₁ l₂ lo hi : ℝ}
    (hconc : ConcLimit P M Gm H B a b Es Lam l₁ l₂ lo hi) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    (hEΛ : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂ ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |B ω 0 z - a (toPlane z) - Lam ω * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0))
    {Rs : Set ℝ} (hRc : Convex ℝ Rs) (hRm : MeasurableSet Rs) (hdisj : Disjoint (closure Rs) (Icc lo hi)) :
    Tendsto (fun m => (P.prod (uniformBox (L m)))
      {p | p.1 ∈ Es ∧ cellMass M (Gm p.1 0) (L m) p.1 p.2 0 (H p.1 0) ∈ Rs}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  by_contra hcon
  push Not at hcon
  obtain ⟨ε, hε, hfreq⟩ := hcon
  obtain ⟨ψ, hψ, hψq⟩ := Filter.extraction_of_frequently_atTop hfreq
  set qs : ℝ := (min ε 1).toReal with hqs_def
  have hmin : min ε 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hqs : 0 < qs := ENNReal.toReal_pos (lt_min hε one_pos).ne' hmin
  have hq : ENNReal.ofReal qs = min ε 1 := ENNReal.ofReal_toReal hmin
  -- the measurable version of the sets
  let Tp : ℕ → Set (Config × (ℤ × ℤ)) := fun m =>
    {p | p.1 ∈ Es ∧ IsMetricConfig p.1 ∧ cmPlus M Gm H (L m) p ∈ Rs}
  have hTpm : ∀ m, MeasurableSet (Tp m) := fun m =>
    measurableSet_cmPlus_preimage hM hGm hHm (L m) hEs hRm
  have hTp_sub : ∀ m, Tp m ⊆ {p | p.1 ∈ Es ∧
      cellMass M (Gm p.1 0) (L m) p.1 p.2 0 (H p.1 0) ∈ Rs} := by
    rintro m p ⟨h1, h2, h3⟩
    exact ⟨h1, by rw [← cmPlus_eq h2]; exact h3⟩
  have hTp_eq : ∀ m, (P.prod (uniformBox (L m))) (Tp m) = (P.prod (uniformBox (L m)))
      {p | p.1 ∈ Es ∧ cellMass M (Gm p.1 0) (L m) p.1 p.2 0 (H p.1 0) ∈ Rs} := by
    intro m
    refine le_antisymm (measure_mono (hTp_sub m)) ?_
    have hsub : {p : Config × (ℤ × ℤ) | p.1 ∈ Es ∧
        cellMass M (Gm p.1 0) (L m) p.1 p.2 0 (H p.1 0) ∈ Rs} ⊆
        Tp m ∪ {p | ¬ IsMetricConfig p.1} := by
      rintro p ⟨h1, h2⟩
      by_cases hp : IsMetricConfig p.1
      · exact Or.inl ⟨h1, hp, by rw [cmPlus_eq hp]; exact h2⟩
      · exact Or.inr hp
    calc _ ≤ (P.prod (uniformBox (L m))) (Tp m ∪ {p | ¬ IsMetricConfig p.1}) := measure_mono hsub
      _ ≤ (P.prod (uniformBox (L m))) (Tp m) + (P.prod (uniformBox (L m)))
            {p | ¬ IsMetricConfig p.1} := measure_union_le _ _
      _ = _ := by rw [measure_prod_not_metric P hP, add_zero]
  have hqTp : ∀ j, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L (ψ j)))) (Tp (ψ j)) := by
    intro j
    rw [hTp_eq, hq]
    exact (min_le_left _ _).trans (hψq j).le
  obtain ⟨φ, hφ, ℓ, hℓ, hlim⟩ := hconc (L ∘ ψ) (hL.comp hψ.tendsto_atTop)
    (fun ω hω => ⟨(hEΛ ω hω).1, (hEΛ ω hω).2.comp hψ.tendsto_atTop⟩) (fun j => Tp (ψ j))
    (fun j => hTpm _) (fun j p hp => hp.1) hqs hqTp
  refine Set.disjoint_left.1 hdisj ?_ hℓ
  refine isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun j => ?_)
  set m := ψ (φ j) with hm
  have hS : MeasurableSet (Tp m) := hTpm m
  have hpos : (P.prod (uniformBox (L m))) (Tp m) ≠ 0 := by
    have := hqTp (φ j)
    intro h0
    rw [h0] at this
    exact (ENNReal.ofReal_pos.2 hqs).not_ge this
  have hfin : (P.prod (uniformBox (L m))) (Tp m) ≠ ∞ := measure_ne_top _ _
  have hint : IntegrableOn (fun p : Config × (ℤ × ℤ) => cmPlus M Gm H (L m) p) (Tp m)
      (P.prod (uniformBox (L m))) := by
    refine Measure.integrableOn_of_bounded (M := 1) hfin
      (measurable_cmPlus hM hGm hHm (L m)).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem hS fun p hp => ?_
    rw [cmPlus_eq hp.2.1, Real.norm_eq_abs, abs_of_nonneg (cellMass_mem_Icc _ _ _ _ _ _ _).1]
    exact (cellMass_mem_Icc _ _ _ _ _ _ _).2
  have hav := hRc.set_average_mem_closure hpos hfin (f := fun p => cmPlus M Gm H (L m) p)
    (ae_restrict_of_forall_mem hS fun p hp => hp.2.2) hint
  rw [setAverage_eq, smul_eq_mul] at hav
  have hcongr : ∫ p in Tp m, cellMass M (Gm p.1 0) (L m) p.1 p.2 0 (H p.1 0)
      ∂(P.prod (uniformBox (L m))) =
      ∫ p in Tp m, cmPlus M Gm H (L m) p ∂(P.prod (uniformBox (L m))) :=
    setIntegral_congr_fun hS fun p hp => (cmPlus_eq hp.2.1).symm
  simp only [Function.comp_apply]
  rw [hcongr]
  exact hav

end AhlbergHoffman.A2.PartD
