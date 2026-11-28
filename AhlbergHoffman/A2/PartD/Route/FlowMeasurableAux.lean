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
# Covariance helpers for the flow

The cut mass of an arbitrary path `g` (not necessarily a ray from the root `u`) is covariant under
lattice shifts; the block origin of the shifted offset; shifts of the rays through a directed edge.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartD

private theorem flowAux_cyl_iff (z u : ℤ × ℤ) (ω : Config) (P : List (ℤ × ℤ)) (g : ℕ → ℤ × ℤ) :
    g ∈ cyl (latticeShift z ω) u P ↔
      (fun k => g k + z) ∈ cyl ω (u + z) (P.map fun p => p + z) := by
  unfold cyl
  simp only [mem_ofPred_eq, AhlbergHoffman.A2.PartA.theoremC_mem_rays_latticeShift_iff,
    List.length_map, List.getElem_map]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => ?_
  exact (add_left_inj z).symm

private theorem flowAux_childCount (z u : ℤ × ℤ) (ω : Config) (P : List (ℤ × ℤ)) :
    childCount (latticeShift z ω) u P = childCount ω (u + z) (P.map fun p => p + z) := by
  unfold childCount
  have : childSet ω (u + z) (P.map fun p => p + z) =
      (fun p => p + z) '' childSet (latticeShift z ω) u P := by
    ext y
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨y - z, ?_, by simp⟩
      refine ⟨fun k => g k - z, ?_⟩
      rw [flowAux_cyl_iff]
      simpa [List.map_append] using hg
    · rintro ⟨y, ⟨g, hg⟩, rfl⟩
      refine ⟨fun k => g k + z, ?_⟩
      have := (flowAux_cyl_iff z u ω (P ++ [y]) g).1 hg
      simpa [List.map_append] using this
  rw [this, Set.ncard_image_of_injective _ (add_left_injective z)]

private theorem flowAux_splitMass (z u : ℤ × ℤ) (ω : Config) (P : List (ℤ × ℤ))
    (hP : (cyl (latticeShift z ω) u P).Nonempty)
    (hP' : (cyl ω (u + z) (P.map fun p => p + z)).Nonempty) :
    splitMass (latticeShift z ω) u P hP = splitMass ω (u + z) (P.map fun p => p + z) hP' := by
  unfold splitMass
  rw [List.length_map]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [flowAux_childCount, List.map_take]

/-- Translation of path space by `-z`. -/
private noncomputable def flowAuxShift (z : ℤ × ℤ) : (ℕ → ℤ × ℤ) ≃ᵐ (ℕ → ℤ × ℤ) :=
  MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.addRight (-z)

private theorem flowAux_shift_apply (z : ℤ × ℤ) (g : ℕ → ℤ × ℤ) (k : ℕ) :
    flowAuxShift z g k = g k - z := by
  rw [sub_eq_add_neg]; rfl

private theorem flowAux_isSplit (z u : ℤ × ℤ) (ω : Config) {m : Measure (ℕ → ℤ × ℤ)}
    (hm : IsSplitMeasure ω (u + z) m) :
    IsSplitMeasure (latticeShift z ω) u (m.map (flowAuxShift z)) := by
  obtain ⟨hp, hr, hc⟩ := hm
  have hpre : ∀ S : Set (ℕ → ℤ × ℤ), (m.map (flowAuxShift z)) S = m (flowAuxShift z ⁻¹' S) :=
    fun S => MeasurableEquiv.map_apply _ _
  refine ⟨?_, ?_, ?_⟩
  · exact (Measure.isProbabilityMeasure_map_iff (flowAuxShift z).measurable.aemeasurable).2 hp
  · rw [hpre]
    refine measure_mono_null (fun h hh => ?_) hr
    intro hmem
    apply hh
    show flowAuxShift z h ∈ rays (latticeShift z ω) u
    rw [AhlbergHoffman.A2.PartA.theoremC_mem_rays_latticeShift_iff]
    convert hmem using 2 with k
    simp [flowAux_shift_apply]
  · intro P hP
    rw [hpre]
    have hset : flowAuxShift z ⁻¹' cyl (latticeShift z ω) u P =
        cyl ω (u + z) (P.map fun p => p + z) := by
      ext h
      rw [mem_preimage, flowAux_cyl_iff]
      have : (fun k => flowAuxShift z h k + z) = h := by
        funext k; simp [flowAux_shift_apply]
      rw [this]
    rw [hset, flowAux_splitMass]
    refine hc _ ?_
    obtain ⟨g, hg⟩ := hP
    exact ⟨_, (flowAux_cyl_iff z u ω P g).1 hg⟩

private theorem flowAux_endsLE_iff {ω : Config} {z : ℤ × ℤ} (hθ : IsMetricConfig (latticeShift z ω))
    {E0 E g' g : ℕ → ℤ × ℤ} (hE0 : E0 ∈ rays (latticeShift z ω) (E0 0))
    (hg' : g' ∈ rays (latticeShift z ω) (g' 0)) (hg : g ∈ rays (latticeShift z ω) (g 0))
    (hEE : Coalesce (fun k => E0 k + z) E) :
    EndsLE E (fun k => g' k + z) (fun k => g k + z) ↔ EndsLE E0 g' g := by
  have hs := AhlbergHoffman.A2.PartA.coalesce_symmetric hEE
  unfold EndsLE
  have h1 : Coalesce (fun k => g' k + z) (fun k => g k + z) ↔ Coalesce g' g :=
    AhlbergHoffman.A2.PartB.B10.coalesce_add_iff z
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

/-- The cut mass of a path `g` that is a ray from its own root (not necessarily the root `u` of the
measure) is covariant under lattice shifts; this is the form of the covariance of cut masses needed for the
flow, whose test rays start at the vertex `v` while the measures live at the roots `u` of the block of `v`. -/
theorem flowAux_cutMass_shift {ω : Config} (hω : IsMetricConfig ω) (z u : ℤ × ℤ)
    (m m' : ProbabilityMeasure (ℕ → ℤ × ℤ)) (hm : IsSplitMeasure ω (u + z) m)
    (hm' : IsSplitMeasure (latticeShift z ω) u m') {E0 E : ℕ → ℤ × ℤ}
    (hE0 : E0 ∈ rays (latticeShift z ω) 0) (hEE : Coalesce (fun k => E0 k + z) E)
    {g : ℕ → ℤ × ℤ} (hg : g ∈ rays (latticeShift z ω) (g 0)) :
    cutMass m' (latticeShift z ω) u E0 g = cutMass m ω (u + z) E (fun k => g k + z) := by
  have hθ : IsMetricConfig (latticeShift z ω) :=
    AhlbergHoffman.A2.PartC.isMetricConfig_latticeShift hω z
  have hsplit := flowAux_isSplit z u ω hm
  have huniq : (m' : Measure (ℕ → ℤ × ℤ)) = (m : Measure (ℕ → ℤ × ℤ)).map (flowAuxShift z) :=
    isSplitMeasure_unique_proof hm' hsplit
  have hset : flowAuxShift z ⁻¹' {g' | g' ∈ rays (latticeShift z ω) u ∧ EndsLE E0 g' g} =
      {g' | g' ∈ rays ω (u + z) ∧ EndsLE E g' (fun k => g k + z)} := by
    ext h
    have hh : (fun k => flowAuxShift z h k + z) = h := by
      funext k; simp [flowAux_shift_apply]
    have hmem : flowAuxShift z h ∈ rays (latticeShift z ω) u ↔ h ∈ rays ω (u + z) := by
      rw [AhlbergHoffman.A2.PartA.theoremC_mem_rays_latticeShift_iff, hh]
    simp only [mem_preimage, mem_ofPred_eq, hmem]
    refine and_congr_right fun hhm => ?_
    have hh0 : flowAuxShift z h ∈ rays (latticeShift z ω) (flowAuxShift z h 0) := by
      have : flowAuxShift z h 0 = u := by
        rw [flowAux_shift_apply]; have := hhm.1; rw [this]; simp
      rw [this]; exact hmem.2 hhm
    have := flowAux_endsLE_iff hθ (by rw [show E0 0 = 0 from hE0.1]; exact hE0) hh0 hg hEE
    rw [hh] at this
    exact this.symm
  have key : (m' : Measure (ℕ → ℤ × ℤ))
      {g' | g' ∈ rays (latticeShift z ω) u ∧ EndsLE E0 g' g} =
      (m : Measure (ℕ → ℤ × ℤ)) {g' | g' ∈ rays ω (u + z) ∧ EndsLE E g' (fun k => g k + z)} := by
    rw [huniq, MeasurableEquiv.map_apply, hset]
  unfold cutMass
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at key
  have := congrArg ENNReal.toReal key
  simpa only [ENNReal.coe_toReal] using this

/-- The block origin of the shifted offset. -/
theorem flowAux_blockOrigin_shift (N : ℕ) {U U' q₀ : ℤ × ℤ} (z v : ℤ × ℤ)
    (hq : U - z = U' + (2 * (N : ℤ) + 1) • q₀) :
    blockOrigin N U (v + z) = blockOrigin N U' v + z := by
  have hc : (2 * (N : ℤ) + 1) ≠ 0 := by positivity
  have h1 : U.1 = U'.1 + z.1 + (2 * (N : ℤ) + 1) * q₀.1 := by
    have := congrArg Prod.fst hq; simp at this; linarith
  have h2 : U.2 = U'.2 + z.2 + (2 * (N : ℤ) + 1) * q₀.2 := by
    have := congrArg Prod.snd hq; simp at this; linarith
  have e1 : (v.1 + z.1 - U.1 + N) / (2 * N + 1) = (v.1 - U'.1 + N) / (2 * N + 1) - q₀.1 := by
    have : v.1 + z.1 - U.1 + N = (v.1 - U'.1 + N) + (2 * (N : ℤ) + 1) * (-q₀.1) := by rw [h1]; ring
    rw [this, Int.add_mul_ediv_left _ _ hc]; ring
  have e2 : (v.2 + z.2 - U.2 + N) / (2 * N + 1) = (v.2 - U'.2 + N) / (2 * N + 1) - q₀.2 := by
    have : v.2 + z.2 - U.2 + N = (v.2 - U'.2 + N) + (2 * (N : ℤ) + 1) * (-q₀.2) := by rw [h2]; ring
    rw [this, Int.add_mul_ediv_left _ _ hc]; ring
  unfold blockOrigin
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [e1, h1]; ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [e2, h2]; ring

/-- Rays through a directed edge transform under lattice shifts. -/
theorem flowAux_raysThrough_shift (ω : Config) (z v : ℤ × ℤ) (e : DirEdge) (g : ℕ → ℤ × ℤ) :
    g ∈ raysThrough (latticeShift z ω) v e ↔
      (fun k => g k + z) ∈ raysThrough ω (v + z) (e.shift z) := by
  unfold raysThrough DirEdge.shift
  simp only [mem_ofPred_eq, AhlbergHoffman.A2.PartA.theoremC_mem_rays_latticeShift_iff]
  refine and_congr_right fun _ => exists_congr fun n => ?_
  simp only [add_left_inj]

end AhlbergHoffman.A2.PartD
