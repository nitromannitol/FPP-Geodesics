/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Route.T2GraphMeasurable
public import AhlbergHoffman.A2.PartE.Route.T2GraphTraj
public import AhlbergHoffman.A2.PartE.Route.T2GraphCov
public import AhlbergHoffman.A2.PartE.Route.FusionCollectionFinal

/-!
# The contour graph

The existence of the contour graph, using the definitions of `Core/TightGraph.lean`.

* `exists_isContourGraph_route`: take a covariant fusion collection `F` (`exists_covariant_fusionCollection_route`), a Borel event `Ω₀` of probability one inside the event `T2GraphGood`, and
  `G = istarField Ga D F Ω₀` (the arrow field `𝒢_u(ω)(x)` = first neighbour of `𝓘_u^*(x; ω)` for `ω ∈ Ω₀` and
  `u ∈ K(ω) ∩ (0, 𝔏(ω))`, and `0` otherwise). Then `G` is Borel (by the Borel measurability of the arrow field), its trajectories lie in `𝓘_u^*(x)` (by the trajectory lemma), so
  they are `b_u`-tight rays of `𝒪_J(x)`, and `G` is `(θ_z, r_z)`-covariant: `r_z` maps the domain at `ω` to the
  domain at `θ_z ω` (by `ae_nodes_covariant_route` and the length covariance) and the arrow field is covariant there (by the covariance of `𝓘_u^*` at the level of first
  neighbours, with the parameter match).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- On `Ω₀` and the domain, the trajectories of `istarField` and of `istarArrow` agree. -/
theorem t2Graph_fieldRay_istarField {Ga : Config → Vertex → Ray} {D : VarData} {F : Config → ℕ → Vertex → Ray}
    {Ω₀ : Set Config} {ω : Config} (hω : ω ∈ Ω₀) {u : ℝ} (hu : u ∈ D.nodes ω ∩ Ioo 0 (D.L ω)) (x : Vertex) :
    fieldRay (istarField Ga D F Ω₀) ω u x = fieldRay (istarArrow Ga D F) ω u x := by
  unfold fieldRay
  congr 1
  funext y
  unfold istarField
  rw [ite_eq_left (And.intro hω hu)]

/-- There is a contour graph, the arrow field `istarField Ga D F Ω₀` of a covariant fusion collection `F` on a
Borel event `Ω₀` of probability one. -/
theorem exists_isContourGraph_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) :
    ∃ G : ContourField, IsContourGraph P Ga Gb D G := by
  obtain ⟨F, hF⟩ := exists_covariant_fusionCollection_route P hP hGa hGb
  obtain ⟨Ω₀, hΩm, hΩP, hΩ⟩ := t2Graph_exists_measurableSet_of_ae (ae_t2GraphGood P hP hab hGa hGb hD hF)
  have hΩae : ∀ᵐ ω ∂P, ω ∈ Ω₀ := mem_ae_iff.2 hΩP
  refine ⟨istarField Ga D F Ω₀, fun x => t2Graph_measurable_istarField hGa hD hF hΩm hΩ x, ?_, fun z => ?_⟩
  · filter_upwards [hΩae] with ω hω u hu x
    rw [t2Graph_fieldRay_istarField hω hu x]
    have hmem := t2Graph_fieldRay_mem_tightInterval (hΩ ω hω) hu x
    exact ⟨hmem.2.1, t2Graph_tightInterval_subset_gapRays (hΩ ω hω) hu.2 x hmem⟩
  · obtain ⟨π, hπ⟩ := hF.2.1 z
    have hΩae' : ∀ᵐ ω ∂P, latticeShift z ω ∈ Ω₀ := (hP.ergodic.1 z).quasiMeasurePreserving.ae hΩae
    filter_upwards [hΩae, hΩae', ae_rParam_tau_match_route P hP hGa hGb hD z,
      hD.family.coordinate_covariant z, ae_nodes_covariant_route P hP hGa hGb hD z,
      hD.family.param_length z] with ω hω hω' hmatch hcoord hnodes hlen u hu x
    have hu' := t2Graph_rParam_mem_domain (hΩ ω hω) hnodes hlen hu
    unfold istarField
    rw [ite_eq_left (And.intro hω' hu'), ite_eq_left (And.intro hω hu)]
    exact t2Graph_istarArrow_covariant (hΩ ω hω) (hΩ _ hω') (hD.covariant_rays z ω) hmatch hcoord (hπ ω)
      ⟨hu.2.1.le, hu.2.2.le⟩ x

end AhlbergHoffman.A2.PartE
