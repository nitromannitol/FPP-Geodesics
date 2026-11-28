/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.FlowMeasurableAux
public import AhlbergHoffman.A2.PartD.Route.FlowMeasurableSup

/-!
# The flow is Borel and covariant
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartD

variable {Ωs : Set Config}

/-- **Covariance of the flow**: under A2, for an equal-splitting family `M` and a
canonical cut family `Gm`, almost surely, for every shift `z` and offset `U ∈ K_N`, writing
`U - z = U' + (2N + 1) q₀` with `U' ∈ K_N`, `φ_N(θ_z ω, U') = θ_z φ_N(ω, U)` (covariance of the blocks, of
the equal-splitting measures, of the cut masses, and of the rays). -/
theorem ae_flowN_latticeShift_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r)
    {Ωs : Set Config} (hΩs : IsOmegaStar P Gm Ωs) (N : ℕ) :
    ∀ᵐ ω ∂P, ∀ (z U U' q₀ : ℤ × ℤ), U ∈ boxFinset N → U' ∈ boxFinset N →
      U - z = U' + (2 * (N : ℤ) + 1) • q₀ →
      flowN M Gm Ωs N (latticeShift z ω) U' = flowShift z (flowN M Gm Ωs N ω U) := by
  obtain ⟨⟨_, hray, hcov, hco⟩, _⟩ := hGm
  filter_upwards [ae_isMetricConfig P hP, hray, hcov, hco, hΩs.ae_mem] with ω hω hr hc hco hωs
  intro z U U' q₀ _ _ hq
  have hθ : IsMetricConfig (latticeShift z ω) :=
    AhlbergHoffman.A2.PartC.isMetricConfig_latticeShift hω z
  have hE0 : Gm (latticeShift z ω) 0 = fun k => Gm ω z k - z := by
    rw [hc 0 z, zero_add]
  have hEz : (fun k => Gm (latticeShift z ω) 0 k + z) = Gm ω z := by
    funext k; rw [hE0]; simp
  have hEE : Coalesce (fun k => Gm (latticeShift z ω) 0 k + z) (Gm ω 0) := by
    rw [hEz]; exact hco z 0
  have hGr : Gm (latticeShift z ω) 0 ∈ rays (latticeShift z ω) 0 := by
    rw [hE0, AhlbergHoffman.A2.PartA.theoremC_mem_rays_latticeShift_iff]
    simpa using hr z
  funext v e
  apply Subtype.ext
  change (flowN M Gm Ωs N (latticeShift z ω) U' v e : ℝ) = flowN M Gm Ωs N ω U (v + z) (e.shift z)
  rw [coe_flowN_of_mem ((hΩs.2.2.1 z ω).2 hωs), coe_flowN_of_mem hωs]
  congr 1
  have hcm : ∀ g : ℕ → ℤ × ℤ, g ∈ rays (latticeShift z ω) v →
      cellMass M (Gm (latticeShift z ω) 0) N (latticeShift z ω) U' v g =
        cellMass M (Gm ω 0) N ω U (v + z) (fun k => g k + z) := by
    intro g hg
    have hg0 : g ∈ rays (latticeShift z ω) (g 0) := by rw [hg.1]; exact hg
    unfold cellMass
    rw [flowAux_blockOrigin_shift N z v hq]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have := flowAux_cutMass_shift hω z (blockOrigin N U' v + k) (M ω _)
      (M (latticeShift z ω) _) (hM ω hω _) (hM _ hθ _) hGr hEE hg0
    rw [this, show blockOrigin N U' v + z + k = blockOrigin N U' v + k + z by abel]
  ext x
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨fun k => g k + z, (flowAux_raysThrough_shift ω z v e g).1 hg, hcm g hg.1⟩
  · rintro ⟨g, hg, rfl⟩
    have hgz : (fun k => (fun k => g k - z) k + z) = g := by funext k; simp
    have hmem : (fun k => g k - z) ∈ raysThrough (latticeShift z ω) v e := by
      rw [flowAux_raysThrough_shift, hgz]; exact hg
    refine ⟨_, hmem, ?_⟩
    rw [hcm _ hmem.1, hgz]

/-- For fixed offset, vertex and directed edge the flow value is a.e. equal to a Borel function. -/
theorem flowB_exists_measurable (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r) (hΩs : IsOmegaStar P Gm Ωs) (N : ℕ)
    (U v : ℤ × ℤ) (e : DirEdge) :
    ∃ g : Config → unitInterval, Measurable g ∧ ∀ᵐ ω ∂P, flowN M Gm Ωs N ω U v e = g ω := by
  obtain ⟨gmax, hgmaxm, hgmax⟩ := exists_measurable_cylMax_proof P hP hGm
  have hG := hGm
  obtain ⟨⟨hmeas, hray, -, hco⟩, -⟩ := hG
  have hGk : ∀ x k, Measurable fun ω => Gm ω x k := fun x k =>
    (measurable_pi_apply k).comp ((measurable_pi_apply x).comp hmeas)
  set f : Config → ℝ := fun ω => ⨆ i, flowB_W M Gm N U v e (gmax v) i ω with hf
  have hfm : Measurable f :=
    Measurable.iSup fun i => flowB_measurable_W M hM hGk N U v e (hgmaxm v) i
  have hmem : ∀ ω, max 0 (min 1 (f ω)) ∈ unitInterval := fun ω =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨fun ω => ⟨max 0 (min 1 (f ω)), hmem ω⟩, ?_, ?_⟩
  · exact Measurable.subtype_mk ((measurable_const.max (measurable_const.min hfm)))
  · filter_upwards [ae_isMetricConfig P hP, hray, hco, hgmax, hΩs.ae_mem] with ω hω hr hc hg hωs
    apply Subtype.ext
    have h1 := coe_flowN_of_mem (M := M) (Gm := Gm) (N := N) hωs U v e
    have h2 : (flowN M Gm Ωs N ω U v e : ℝ) = f ω := by
      rw [h1, hf]
      exact flowB_sSup_eq hω hr hc (fun Q hQ hne => hg v Q hQ hne)
    have h3 := (flowN M Gm Ωs N ω U v e).2
    show _ = max 0 (min 1 (f ω))
    rw [h2] at h3 ⊢
    rw [min_eq_right h3.2, max_eq_right h3.1]

/-- **The flow is Borel**: under A2, for an equal-splitting family `M` and a
canonical cut family `Gm`, `(ω, U) ↦ (ω, φ_N(ω, U))` is almost everywhere measurable for `P ⊗ Unif(K_N)`, so
`ν_N = flowLaw P M Gm Ωs N` is its law (on a full event `ℛ_v(ω; e⃗)` is a cylinder; off the prefixes of the cut
ray its sup is attained at the Borel cylinder maximum; on those prefixes it is a countable supremum over the
subcylinders branching off the cut ray). -/
theorem aemeasurable_flowN_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r)
    {Ωs : Set Config} (hΩs : IsOmegaStar P Gm Ωs) (N : ℕ) :
    AEMeasurable (fun p : Config × (ℤ × ℤ) => (p.1, flowN M Gm Ωs N p.1 p.2)) (P.prod (uniformBox N)) := by
  choose gf hgfm hgf using flowB_exists_measurable P hP M hM hGm hΩs N
  have hF : Measurable fun p : Config × (ℤ × ℤ) => (p.1, fun v e => gf p.2 v e p.1) := by
    refine measurable_fst.prodMk ?_
    refine measurable_from_prod_countable_left fun U => ?_
    exact measurable_pi_iff.2 fun v => measurable_pi_iff.2 fun e => hgfm U v e
  refine ⟨_, hF, ?_⟩
  have hnull : ∀ U : ℤ × ℤ, ∀ᵐ ω ∂P, flowN M Gm Ωs N ω U = fun v e => gf U v e ω := by
    intro U
    have := (ae_all_iff.2 fun v : ℤ × ℤ => ae_all_iff.2 fun e : DirEdge => hgf U v e)
    filter_upwards [this] with ω hω
    funext v e
    exact hω v e
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {p : Config × (ℤ × ℤ) | ¬ (p.1, flowN M Gm Ωs N p.1 p.2) = (p.1, fun v e => gf p.2 v e p.1)} ⊆
      ⋃ U : ℤ × ℤ, ({ω | ¬ flowN M Gm Ωs N ω U = fun v e => gf U v e ω} ×ˢ ({U} : Set (ℤ × ℤ))) := by
    rintro ⟨ω, U⟩ hp
    refine mem_iUnion.2 ⟨U, ?_, rfl⟩
    intro h
    exact hp (by simp only [h])
  refine measure_mono_null hsub (measure_iUnion_null fun U => ?_)
  rw [Measure.prod_prod]
  have : P {ω | ¬ flowN M Gm Ωs N ω U = fun v e => gf U v e ω} = 0 := ae_iff.1 (hnull U)
  rw [this, zero_mul]

end AhlbergHoffman.A2.PartD
