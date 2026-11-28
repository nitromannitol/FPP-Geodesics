/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Common
public import AhlbergHoffman.A2.PartB.IdealAux.Covariance
public import AhlbergHoffman.Infra.Analytic

/-! # The positive-probability nonempty-gap event has full probability -/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- Almost invariant null-measurable events have probability zero or one under full-group
translation ergodicity. A countable intersection provides an exactly invariant Borel version. -/
theorem measure_zero_or_one_of_ae_invariant (P : Measure Config)
    (hP : IsTranslationErgodic P) {E : Set Config} (hE : NullMeasurableSet E P)
    (hinv : ∀ z : Vertex, latticeShift z ⁻¹' E =ᵐ[P] E) :
    P E = 0 ∨ P E = 1 := by
  let S := toMeasurable P E
  have hSE : S =ᵐ[P] E := hE.toMeasurable_ae_eq
  have hS (z : Vertex) : latticeShift z ⁻¹' S =ᵐ[P] S :=
    ((hP.1 z).quasiMeasurePreserving.preimage_ae_eq hSE).trans ((hinv z).trans hSE.symm)
  let F := ⋂ z : Vertex, latticeShift z ⁻¹' S
  have hFm : MeasurableSet F := MeasurableSet.iInter
    (fun z => (measurableSet_toMeasurable P E).preimage (measurable_latticeShift z))
  have hFS : F =ᵐ[P] S := by
    filter_upwards [ae_all_iff.mpr hS] with ω hω
    apply propext
    simp only [F, mem_iInter, mem_preimage]
    constructor
    · intro h
      exact (hω 0).mp (h 0)
    · intro h z
      exact (hω z).mpr h
  have hFinv (z : Vertex) : latticeShift z ⁻¹' F = F := by
    ext ω
    simp only [F, mem_preimage, mem_iInter]
    simp only [latticeShift_latticeShift]
    constructor
    · intro h u
      have h' := h (u - z)
      simpa only [show z + (u - z) = u by abel] using h'
    · intro h u
      exact h (z + u)
  have hFE : P F = P E := measure_congr (hFS.trans hSE)
  rw [← hFE]
  exact hP.2 F hFm hFinv

/-- Existence of an interior ray is a null-measurable event, via analytic projection. -/
theorem nullMeasurableSet_interior_nonempty (P : Measure Config) [SFinite P]
    {Ga Gb : Config → Vertex → Ray} (hGa : Measurable Ga) (hGb : Measurable Gb) :
    NullMeasurableSet {ω | ∃ x g, Interior Ga Gb ω x g} P := by
  have hx (x : Vertex) : NullMeasurableSet {ω | ∃ g, Interior Ga Gb ω x g} P := by
    let S : Set (Config × Ray) := {p | Interior Ga Gb p.1 x p.2}
    have hSm : MeasurableSet S :=
      (Transfer.measurableSet_mem_rays measurable_fst measurable_snd x).inter
        (Transfer.measurableSet_endsCCW
          (((measurable_pi_apply x).comp hGa).comp measurable_fst) measurable_snd
          (((measurable_pi_apply x).comp hGb).comp measurable_fst))
    have heq : Prod.fst '' S = {ω | ∃ g, Interior Ga Gb ω x g} := by
      ext ω
      simp only [S, mem_image, Prod.exists, mem_ofPred_eq, exists_and_right, exists_eq_right]
    rw [← heq]
    exact nullMeasurableSet_image_fst hSm P
  simpa only [ofPred_exists] using NullMeasurableSet.iUnion hx

private theorem interior_nonempty_shift_iff {ω : Config} {z : Vertex}
    {Ga Gb : Config → Vertex → Ray} (hω : IsMetricConfig ω)
    (hs : IsMetricConfig (latticeShift z ω))
    (ha : ∀ x, Ga (latticeShift z ω) x ∈ rays (latticeShift z ω) x)
    (hb : ∀ x, Gb (latticeShift z ω) x ∈ rays (latticeShift z ω) x)
    (hca : ∀ x, Ga (latticeShift z ω) x = fun k => Ga ω (x + z) k - z)
    (hcb : ∀ x, Gb (latticeShift z ω) x = fun k => Gb ω (x + z) k - z) :
    (∃ x g, Interior Ga Gb (latticeShift z ω) x g) ↔
      ∃ x g, Interior Ga Gb ω x g := by
  have hGa (x : Vertex) : (fun k => Ga (latticeShift z ω) x k + z) = Ga ω (x + z) := by
    funext k
    rw [hca x]
    exact sub_add_cancel _ _
  have hGb (x : Vertex) : (fun k => Gb (latticeShift z ω) x k + z) = Gb ω (x + z) := by
    funext k
    rw [hcb x]
    exact sub_add_cancel _ _
  constructor
  · rintro ⟨x, g, hg, ho⟩
    refine ⟨x + z, fun k => g k + z, (Ideal.mem_rays_latticeShift_iff z ω x g).mp hg, ?_⟩
    have h := (Ideal.endsCCW_add_iff hω hs (ha x) hg (hb x)).mpr ho
    rwa [hGa x, hGb x] at h
  · rintro ⟨x, g, hg, ho⟩
    let g' : Ray := fun k => g k - z
    have hg' : g' ∈ rays (latticeShift z ω) (x - z) := by
      apply (Ideal.mem_rays_latticeShift_iff z ω (x - z) g').mpr
      simpa only [g', sub_add_cancel] using hg
    refine ⟨x - z, g', hg', ?_⟩
    apply (Ideal.endsCCW_add_iff hω hs (ha (x - z)) hg' (hb (x - z))).mp
    simpa only [hGa (x - z), hGb (x - z), g', sub_add_cancel] using ho

/-- The nonempty branch in the path-construction theorem holds almost surely. -/
theorem ae_interior_nonempty_of_pos (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Ga Gb : Config → Vertex → Ray}
    {a b : Plane →L[ℝ] ℝ} (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (hpos : 0 < P {ω | ∃ x g, Interior Ga Gb ω x g}) :
    ∀ᵐ ω ∂P, ∃ x g, Interior Ga Gb ω x g := by
  let E : Set Config := {ω | ∃ x g, Interior Ga Gb ω x g}
  have hEm := nullMeasurableSet_interior_nonempty P hGa.1.1 hGb.1.1
  have hinv (z : Vertex) : latticeShift z ⁻¹' E =ᵐ[P] E := by
    have hmetric := A2.ae_isMetricConfig P hP
    filter_upwards [hmetric, (hP.ergodic.1 z).quasiMeasurePreserving.ae hmetric,
      (hP.ergodic.1 z).quasiMeasurePreserving.ae hGa.1.2.1,
      (hP.ergodic.1 z).quasiMeasurePreserving.ae hGb.1.2.1,
      hGa.1.2.2.1, hGb.1.2.2.1] with ω hω hs ha hb hca hcb
    exact propext (interior_nonempty_shift_iff hω hs ha hb (fun x => hca x z) (fun x => hcb x z))
  have hone : P E = 1 := by
    rcases measure_zero_or_one_of_ae_invariant P hP.ergodic hEm hinv with hzero | hone
    · exact (ne_of_gt hpos hzero).elim
    · exact hone
  have heq : P (toMeasurable P E) = 1 := by
    rw [measure_toMeasurable, hone]
  have hfull : ∀ᵐ ω ∂P, ω ∈ toMeasurable P E :=
    (prob_compl_eq_zero_iff (measurableSet_toMeasurable P E)).mpr heq
  filter_upwards [hfull, hEm.toMeasurable_ae_eq] with ω hω he
  exact he.mp hω

end AhlbergHoffman.A2.PartB.CornerFlux
