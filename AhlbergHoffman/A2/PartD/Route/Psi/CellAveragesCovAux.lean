/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.SplitFamily
public import AhlbergHoffman.A2.PartD.Route.ContinuumRays
public import AhlbergHoffman.A2.PartB.GapSetAux.B10Order
public import AhlbergHoffman.A2.PartB.GapSetAux.B10Cov
public import AhlbergHoffman.A2.PartB.IdealAux.BracketLimit
public import AhlbergHoffman.A2.PartC.BracketAux.Shift

/-!
# Covariance of the half-open cut mass under lattice shifts

The equal-splitting measure at `(u + z, ω)`, translated by `-z`, is the equal-splitting measure at
`(u, θ_z ω)`; with covariance of the canonical family this gives the covariance of the cut mass.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartD

private theorem cellAvgCov_cyl_iff (z u : ℤ × ℤ) (ω : Config) (P : List (ℤ × ℤ)) (g : ℕ → ℤ × ℤ) :
    g ∈ cyl (latticeShift z ω) u P ↔
      (fun k => g k + z) ∈ cyl ω (u + z) (P.map fun p => p + z) := by
  unfold cyl
  simp only [mem_ofPred_eq, AhlbergHoffman.A2.PartA.theoremC_mem_rays_latticeShift_iff,
    List.length_map, List.getElem_map]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => ?_
  exact (add_left_inj z).symm

private theorem cellAvgCov_childCount (z u : ℤ × ℤ) (ω : Config) (P : List (ℤ × ℤ)) :
    childCount (latticeShift z ω) u P = childCount ω (u + z) (P.map fun p => p + z) := by
  unfold childCount
  have : childSet ω (u + z) (P.map fun p => p + z) =
      (fun p => p + z) '' childSet (latticeShift z ω) u P := by
    ext y
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨y - z, ?_, by simp⟩
      refine ⟨fun k => g k - z, ?_⟩
      rw [cellAvgCov_cyl_iff]
      simpa [List.map_append] using hg
    · rintro ⟨y, ⟨g, hg⟩, rfl⟩
      refine ⟨fun k => g k + z, ?_⟩
      have := (cellAvgCov_cyl_iff z u ω (P ++ [y]) g).1 hg
      simpa [List.map_append] using this
  rw [this, Set.ncard_image_of_injective _ (add_left_injective z)]

private theorem cellAvgCov_splitMass (z u : ℤ × ℤ) (ω : Config) (P : List (ℤ × ℤ))
    (hP : (cyl (latticeShift z ω) u P).Nonempty)
    (hP' : (cyl ω (u + z) (P.map fun p => p + z)).Nonempty) :
    splitMass (latticeShift z ω) u P hP = splitMass ω (u + z) (P.map fun p => p + z) hP' := by
  unfold splitMass
  rw [List.length_map]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [cellAvgCov_childCount, List.map_take]

/-- Translation of path space by `-z`. -/
private noncomputable def cellAvgCovShift (z : ℤ × ℤ) : (ℕ → ℤ × ℤ) ≃ᵐ (ℕ → ℤ × ℤ) :=
  MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.addRight (-z)

private theorem cellAvgCov_shift_apply (z : ℤ × ℤ) (g : ℕ → ℤ × ℤ) (k : ℕ) :
    cellAvgCovShift z g k = g k - z := by
  rw [sub_eq_add_neg]; rfl

private theorem cellAvgCov_isSplit (z u : ℤ × ℤ) (ω : Config) {m : Measure (ℕ → ℤ × ℤ)}
    (hm : IsSplitMeasure ω (u + z) m) : IsSplitMeasure (latticeShift z ω) u (m.map (cellAvgCovShift z)) := by
  obtain ⟨hp, hr, hc⟩ := hm
  have hpre : ∀ S : Set (ℕ → ℤ × ℤ), (m.map (cellAvgCovShift z)) S = m (cellAvgCovShift z ⁻¹' S) :=
    fun S => MeasurableEquiv.map_apply _ _
  refine ⟨?_, ?_, ?_⟩
  · exact (Measure.isProbabilityMeasure_map_iff (cellAvgCovShift z).measurable.aemeasurable).2 hp
  · rw [hpre]
    refine measure_mono_null (fun h hh => ?_) hr
    intro hmem
    apply hh
    show cellAvgCovShift z h ∈ rays (latticeShift z ω) u
    rw [AhlbergHoffman.A2.PartA.theoremC_mem_rays_latticeShift_iff]
    convert hmem using 2 with k
    simp [cellAvgCov_shift_apply]
  · intro P hP
    rw [hpre]
    have hset : cellAvgCovShift z ⁻¹' cyl (latticeShift z ω) u P = cyl ω (u + z) (P.map fun p => p + z) := by
      ext h
      rw [mem_preimage, cellAvgCov_cyl_iff]
      have : (fun k => cellAvgCovShift z h k + z) = h := by
        funext k; simp [cellAvgCov_shift_apply]
      rw [this]
    rw [hset, cellAvgCov_splitMass]
    refine hc _ ?_
    obtain ⟨g, hg⟩ := hP
    exact ⟨_, (cellAvgCov_cyl_iff z u ω P g).1 hg⟩

private theorem cellAvgCov_endsLT_iff {ω : Config} {z : ℤ × ℤ} (hθ : IsMetricConfig (latticeShift z ω))
    {E0 E g' g : ℕ → ℤ × ℤ} (hE0 : E0 ∈ rays (latticeShift z ω) (E0 0))
    (hg' : g' ∈ rays (latticeShift z ω) (g' 0)) (hg : g ∈ rays (latticeShift z ω) (g 0))
    (hEE : Coalesce (fun k => E0 k + z) E) :
    EndsLT E (fun k => g' k + z) (fun k => g k + z) ↔ EndsLT E0 g' g := by
  have hs := AhlbergHoffman.A2.PartA.coalesce_symmetric hEE
  unfold EndsLT
  have h1 : Coalesce (fun k => g k + z) E ↔ Coalesce g E0 := by
    rw [← AhlbergHoffman.A2.PartB.B10.coalesce_add_iff z (a := g) (b := E0)]
    exact ⟨fun h => AhlbergHoffman.A2.PartA.coalesce_trans h hs,
      fun h => AhlbergHoffman.A2.PartA.coalesce_trans h hEE⟩
  have h2 : Coalesce (fun k => g' k + z) E ↔ Coalesce g' E0 := by
    rw [← AhlbergHoffman.A2.PartB.B10.coalesce_add_iff z (a := g') (b := E0)]
    exact ⟨fun h => AhlbergHoffman.A2.PartA.coalesce_trans h hs,
      fun h => AhlbergHoffman.A2.PartA.coalesce_trans h hEE⟩
  have h3 : EndsCCW E (fun k => g' k + z) (fun k => g k + z) ↔ EndsCCW E0 g' g := by
    rw [← AhlbergHoffman.A2.PartB.B10.endsCCW_shift_iff hθ hE0 hg' hg]
    constructor
    · intro h
      exact (AhlbergHoffman.A2.PartB.Ideal.endsCCW_congr_thd hs h.rotate).rotate.rotate
    · intro h
      exact (AhlbergHoffman.A2.PartB.Ideal.endsCCW_congr_thd hEE h.rotate).rotate.rotate
  rw [h1, h2, h3]

/-- Covariance of the half-open cut mass (the analogue of the covariance of the closed cut mass): under A2,
almost surely `M_u^{θ_z ω}[Γ⋆(θ_z ω), end(g)) = M_{u+z}^ω[Γ⋆(ω), end(g + z))`. -/
theorem ae_cutMassLT_latticeShift (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r) :
    ∀ᵐ ω ∂P, ∀ (z u : ℤ × ℤ) (g : ℕ → ℤ × ℤ), g ∈ rays (latticeShift z ω) u →
      cutMassLT (M (latticeShift z ω) u) (latticeShift z ω) u (Gm (latticeShift z ω) 0) g =
        cutMassLT (M ω (u + z)) ω (u + z) (Gm ω 0) (fun k => g k + z) := by
  obtain ⟨⟨_, hray, hcov, hco⟩, _⟩ := hGm
  filter_upwards [ae_isMetricConfig P hP, hray, hcov, hco] with ω hω hr hc hco
  intro z u g hg
  have hθ : IsMetricConfig (latticeShift z ω) := AhlbergHoffman.A2.PartC.isMetricConfig_latticeShift hω z
  have hsplit := cellAvgCov_isSplit z u ω (hM ω hω (u + z))
  have huniq : ((M (latticeShift z ω) u : ProbabilityMeasure _) : Measure (ℕ → ℤ × ℤ)) =
      (M ω (u + z) : Measure (ℕ → ℤ × ℤ)).map (cellAvgCovShift z) :=
    isSplitMeasure_unique_proof (hM _ hθ u) hsplit
  have hE0 : Gm (latticeShift z ω) 0 = fun k => Gm ω z k - z := by
    rw [hc 0 z, zero_add]
  have hEz : (fun k => Gm (latticeShift z ω) 0 k + z) = Gm ω z := by
    funext k; rw [hE0]; simp
  have hEE : Coalesce (fun k => Gm (latticeShift z ω) 0 k + z) (Gm ω 0) := by
    rw [hEz]; exact hco z 0
  have hGr : Gm (latticeShift z ω) 0 ∈ rays (latticeShift z ω) 0 := by
    rw [hE0, AhlbergHoffman.A2.PartA.theoremC_mem_rays_latticeShift_iff]
    simpa using hr z
  have hset : cellAvgCovShift z ⁻¹' {g' | g' ∈ rays (latticeShift z ω) u ∧
      EndsLT (Gm (latticeShift z ω) 0) g' g} =
      {g' | g' ∈ rays ω (u + z) ∧ EndsLT (Gm ω 0) g' (fun k => g k + z)} := by
    ext h
    have hh : (fun k => cellAvgCovShift z h k + z) = h := by
      funext k; simp [cellAvgCov_shift_apply]
    have hmem : cellAvgCovShift z h ∈ rays (latticeShift z ω) u ↔ h ∈ rays ω (u + z) := by
      rw [AhlbergHoffman.A2.PartA.theoremC_mem_rays_latticeShift_iff, hh]
    simp only [mem_preimage, mem_ofPred_eq, hmem]
    refine and_congr_right fun hhm => ?_
    have hg0 : g 0 = u := (hg.1 : g 0 = u)
    have hh0 : cellAvgCovShift z h ∈ rays (latticeShift z ω) (cellAvgCovShift z h 0) := by
      have : cellAvgCovShift z h 0 = u := by
        rw [cellAvgCov_shift_apply]; have := hhm.1; rw [this]; simp
      rw [this]; exact hmem.2 hhm
    have := cellAvgCov_endsLT_iff hθ (by rw [show Gm (latticeShift z ω) 0 0 = 0 from hGr.1]; exact hGr) hh0 (hg0 ▸ hg) hEE
    rw [hh] at this
    exact this.symm
  have key : ((M (latticeShift z ω) u : ProbabilityMeasure _) : Measure (ℕ → ℤ × ℤ))
      {g' | g' ∈ rays (latticeShift z ω) u ∧ EndsLT (Gm (latticeShift z ω) 0) g' g} =
      ((M ω (u + z) : ProbabilityMeasure _) : Measure (ℕ → ℤ × ℤ))
      {g' | g' ∈ rays ω (u + z) ∧ EndsLT (Gm ω 0) g' (fun k => g k + z)} := by
    rw [huniq, MeasurableEquiv.map_apply, hset]
  unfold cutMassLT
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at key
  have := congrArg ENNReal.toReal key
  simpa only [ENNReal.coe_toReal] using this

end AhlbergHoffman.A2.PartD
