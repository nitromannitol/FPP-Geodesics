/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Route.CanonicalDiverge

/-!
# The event `Ω_**` from the almost sure conclusion of the divergence of the excess

The event `Ω_**` is built with the canonical family `G_{-a}` and the almost sure excess hypothesis as hypotheses.

* `exists_isContourEvent_of_excess`: an invariant Borel event `Ω` of probability one on which the configuration is
  metric, the variation path, the covariance of `b` and `r_z`, the tight interior graph rays and the divergence of the canonical rays hold
  at every point.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
open AhlbergHoffman AhlbergHoffman.A2

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux

/-- The pointwise content of an environmental coalescing family holds almost surely. -/
theorem contourEvent_ae_isFamilyAt {P : Measure Config} {H : Config → Vertex → Ray}
    (hH : IsCoalescingFamily P H) : ∀ᵐ ω ∂P, IsFamilyAt H ω := by
  obtain ⟨-, hray, hcov, hcoal⟩ := hH
  filter_upwards [hray, hcov, hcoal] with ω h1 h2 h3
  exact ⟨h1, h3, fun z x => h2 x z⟩

/-- The event `Ω_**` from the almost sure divergence of the excess and the almost sure
covariance of the parameter set `K` and of the good times `𝒟`. -/
theorem exists_isContourEvent_of_excess (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → Vertex → Ray} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G)
    (hexc : ∀ᵐ ω ∂P, ∀ (x : Vertex) (P₁ : List Vertex),
      ω ∈ excessEvent univ Gm Ga Gb x P₁ → excessPhi Ga ω x P₁ = ⊤)
    (hnodes : ∀ᵐ ω ∂P, ∀ z : Vertex,
      rParam D.L D.b ω z '' D.nodes ω = D.nodes (latticeShift z ω))
    (hgood : ∀ᵐ ω ∂P, ∀ z : Vertex,
      rParam D.L D.b ω z '' D.goodTimes ω = D.goodTimes (latticeShift z ω)) :
    ∃ Ω : Set Config, IsContourEvent P Gm Ga Gb D G Ω := by
  have hdiv := ae_canonicalDiverge_of_excess P hP hab hGa hGb hGm hD
    (Filter.Eventually.of_forall fun ω => Set.mem_univ ω) hexc
  have hcov : ∀ᵐ ω ∂P, ∀ z : Vertex,
      (∀ t ∈ Icc 0 (D.L ω), ∀ x y : Vertex,
        D.b (latticeShift z ω) (rParam D.L D.b ω z t) x y = D.b ω t (x + z) (y + z)) ∧
      rParam D.L D.b ω z 0 = 0 ∧ rParam D.L D.b ω z (D.L ω) = D.L (latticeShift z ω) ∧
      MonotoneOn (rParam D.L D.b ω z) (Icc 0 (D.L ω)) ∧
      ∀ u ∈ D.nodes ω ∩ Ioo 0 (D.L ω), ∀ x : Vertex,
        G (latticeShift z ω) (rParam D.L D.b ω z u) x = G ω u (x + z) := by
    have h1 := ae_all_iff.2 hD.family.coordinate_covariant
    have h2 := ae_all_iff.2 hD.family.param_zero
    have h3 := ae_all_iff.2 hD.family.param_length
    have h4 := ae_all_iff.2 hD.family.param_monotone
    have h5 := ae_all_iff.2 hG.covariant
    filter_upwards [h1, h2, h3, h4, h5] with ω a1 a2 a3 a4 a5 z
    exact ⟨fun t ht x y => a1 z t ht x y, a2 z, a3 z, a4 z, a5 z⟩
  have hfam : ∀ᵐ ω ∂P, IsFamilyAt Gm ω ∧ IsFamilyAt Ga ω ∧ IsFamilyAt Gb ω := by
    filter_upwards [contourEvent_ae_isFamilyAt hGm.1, contourEvent_ae_isFamilyAt hGa.1,
      contourEvent_ae_isFamilyAt hGb.1] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨E, hEm, hE0, hEinv, hEsub⟩ := PartD.exists_invariant_measurableSet_of_ae hP.ergodic.1
    (hdiv.and (hcov.and (hG.tight.and (hfam.and (hnodes.and hgood)))))
  refine ⟨E,
    { measurableSet := hEm
      full := hE0
      invariant := fun z ω => ?_
      metric := fun ω hω => (hEsub ω hω).1.2.1
      families := fun ω hω => (hEsub ω hω).2.2.2.1
      path := fun ω hω => (hEsub ω hω).1.2.2.1
      cocycle_covariant := fun ω hω z => ((hEsub ω hω).2.1 z).1
      param_zero := fun ω hω z => ((hEsub ω hω).2.1 z).2.1
      param_length := fun ω hω z => ((hEsub ω hω).2.1 z).2.2.1
      param_monotone := fun ω hω z => ((hEsub ω hω).2.1 z).2.2.2.1
      nodes_covariant := fun ω hω => (hEsub ω hω).2.2.2.2.1
      goodTimes_covariant := fun ω hω => (hEsub ω hω).2.2.2.2.2
      graph_tight := fun ω hω => (hEsub ω hω).2.2.1
      graph_covariant := fun ω hω z => ((hEsub ω hω).2.1 z).2.2.2.2
      diverge := fun ω hω => (hEsub ω hω).1.2.2.2 }⟩
  have := Set.ext_iff.1 (hEinv z) ω
  simpa using this

end AhlbergHoffman.A2.PartE
