/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Route.SidePhase
public import AhlbergHoffman.A2.PartE.Route.CrossVelocity
public import AhlbergHoffman.A2.PartB.CornerFlux.Direction2
public import AhlbergHoffman.A2.PartB.CornerFlux.Separation
public import AhlbergHoffman.A2.PartB.Obligations.Corner

/-!
# The velocity of the crossing sequence is parallel to `u_J`

`M`-almost surely every velocity `v` of the crossing sequence satisfies `v = (v · u_J) u_J`.

* `velPar_phaseAt`: for `ω ∈ Ω` and a good time `t`, the phase-ray property `PhaseAt` of the corner-flux development
  holds at every level, with the graph rays (`sideRay_phase_route`, tightness `hΩ.graph_tight`, interior
  `gapRays`);
* `velPar_eq_inner_smul`: if `V` is a multiple of a unit vector `θ` and `u = ±θ`, then `-V = ⟪-V, u⟫ u`;
* `ae_crossVelocity_parallel_route`: the parallelism. The cell current is carried by `Σ_cross` and the environmental marginal
  of the current is absolutely continuous with respect to `P` (`currentMeasure_env_ac`), so the direction set of
  every interior ray is `{u_J}` almost surely (`PartB.ae_gap_dir_eq_corner`); a state whose Birkhoff velocity `V` is
  nonzero then has `{u_J} ⊆ {±V/|V|}` (`subset_pm_of_lattice`, from `orbitSeparation` and the phase rays), and the
  velocity of the crossing sequence is `-V`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD CrossingState Cur
open AhlbergHoffman.A2.PartB

section Phase

variable {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField}
  {Ω : Set Config}

/-- The phase-ray property of the corner-flux development at a good time of `ω ∈ Ω`, with the graph rays. -/
theorem velPar_phaseAt (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ω : Config} (hω : ω ∈ Ω) {t : ℝ}
    (ht : t ∈ D.goodTimes ω) (s : ℝ) : PhaseAt D.b D.τ Ga Gb ω t s := by
  have hV := hΩ.path ω hω
  have hti : t ∈ Icc 0 (D.L ω) := Ioo_subset_Icc_self ht.1
  obtain ⟨⟨hlow, -⟩, ⟨hup, -⟩⟩ := tLower_tUpper_mem_nodes_route hΩ hω ht
  intro _ x
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · refine ⟨fieldRay G ω (D.tUpper ω t hti) x, (hΩ.graph_tight ω hω _ hup x).2, ?_,
      (sideRay_phase_route hΩ hω ht s x).1 hs⟩
    rw [sidePhase_rightParam_eq_tUpper hV hti]
    exact (hΩ.graph_tight ω hω _ hup x).1
  · refine ⟨fieldRay G ω (D.tLower ω t hti) x, (hΩ.graph_tight ω hω _ hlow x).2, ?_,
      (sideRay_phase_route hΩ hω ht s x).2 hs⟩
    rw [sidePhase_leftParam_eq_tLower hV hti]
    exact (hΩ.graph_tight ω hω _ hlow x).1

end Phase

/-- If `V = c • θ` for a unit vector `θ` and `u = θ` or `u = -θ`, then `-V = ⟪-V, u⟫ u`. -/
theorem velPar_eq_inner_smul {θ u V : Plane} (hθ : ‖θ‖ = 1) (hu : u = θ ∨ u = -θ) {c : ℝ}
    (hV : V = c • θ) : -V = inner ℝ (-V) u • u := by
  have hθ2 : inner ℝ θ θ = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hθ]; norm_num
  rcases hu with rfl | rfl
  · rw [hV, ← neg_smul, inner_smul_left, hθ2]
    simp
  · rw [hV, ← neg_smul, inner_smul_left, inner_neg_right, hθ2, smul_neg]
    simp

/-- `M`-almost surely every velocity `v` of the crossing sequence satisfies `v = (v · u_J) u_J`. -/
theorem ae_crossVelocity_parallel_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    ∀ᵐ ξ ∂(crossMeasure P D Ω), ∀ v : Plane, HasCrossVelocity D ξ v → v = inner ℝ v u • u := by
  have hfam := hD.family
  have hpath := hD.path
  have hd := hfam.deriv_measurable
  have hL := hfam.length_measurable
  have hfull := crossFlux_currentMeasure_compl_crossSet hP hD hΩ
  have hM : crossMeasure P D Ω = currentMeasure P D.L D.b :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hfull)
  rw [hM]
  have hshift := measurePreserving_markedShift P hP hfam hpath
  have := crossFlux_isFiniteMeasure_current hP hfam hpath
  have hS := measurePreserving_translatedSuccessor P hP hfam hpath hshift
  have hR := measurePreserving_translatedPredecessor P hP hfam hpath hshift
  have hG' := crossFlux_ae_goodAt_current hP hfam hpath
  obtain ⟨V, -, -, hVae, -, -⟩ := crossVel_exists_orbitVelocity hd hL
    (M := currentMeasure P D.L D.b) (X := OrbitSet D.L D.b) (measurableSet_orbitSet hd hL)
    (currentMeasure_orbitSet_compl P hP hfam hpath hshift) (fun ξ h => (h 0).1.1)
    bijOn_orbitSet bijOn_orbitSet_pred (fun ξ h => ⟨(h 0).1.2.1, (h 0).1.2.2⟩) hS hR hG'
  -- the direction set of every interior ray is `{u_J}`
  have hdir : ∀ᵐ ω ∂P, ∀ x g, Interior Ga Gb ω x g → dir g = {u} := by
    obtain ⟨p, hp1, hp2, rfl⟩ := hu
    filter_upwards [PartB.ae_gap_dir_eq_corner P hP μ hμ hab hGa hGb] with ω h x g hg
    exact h p hp1 hp2 x g hg.1 hg.2
  have hωdir : ∀ᵐ ξ ∂currentMeasure P D.L D.b, ∀ x g, Interior Ga Gb ξ.ω x g → dir g = {u} :=
    ae_of_ae_map (measurable_crossingEnvironment (L := D.L) (B := D.b)).aemeasurable
      ((currentMeasure_env_ac P hd hL).ae_le hdir)
  filter_upwards [hVae, hωdir, mem_ae_iff.2 hfull] with ξ hV hdirξ hcs v hv
  obtain ⟨hq, hOV⟩ := hV
  obtain ⟨-, hωΩ, hgt⟩ := hcs
  have hvv : v = -V ξ :=
    tendsto_nhds_unique hv.1 (crossVel_hasCrossVelocity_of_orbitVelocity hq hOV).1
  by_cases h0 : V ξ = 0
  · rw [hvv, h0]; simp
  · have hpos : ∀ e : Edge, 0 < ξ.ω e := (hΩ.metric ξ.ω hωΩ).1
    have hsub := subset_pm_of_lattice (orbitSeparation D.L D.b) ξ V hOV h0 hpos hdirξ
      (velPar_phaseAt hΩ hωΩ hgt ξ.s)
    have hθ := norm_unit_smul h0
    have hu' : u = (‖V ξ‖)⁻¹ • V ξ ∨ u = -((‖V ξ‖)⁻¹ • V ξ) := hsub (mem_singleton u)
    have hnorm : ‖V ξ‖ ≠ 0 := norm_ne_zero_iff.2 h0
    have hVc : V ξ = ‖V ξ‖ • ((‖V ξ‖)⁻¹ • V ξ) := by
      rw [smul_inv_smul₀ hnorm]
    rw [hvv]
    exact velPar_eq_inner_smul hθ hu' hVc

end AhlbergHoffman.A2.PartE
