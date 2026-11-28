/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.ClassesBorelCovariant
public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.ClassesBorelCovariantVelocity
public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.SigmaVarConstructionFibre
public import AhlbergHoffman.A2.Extension.Surface.AllRaysBusemannLinear
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.PartB.CornerFlux.Separation
public import AhlbergHoffman.A2.PartE.Route.VelocityParallel

/-!
# Parallelism of marked crossing velocities

Phase rays at the two ends of the crossed edge avoid
the entire level orbit. Lattice separation and their singleton direction sets
force the velocity to be parallel to the contact direction.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour
namespace MarkedCrossingAux

/-- Endpoint velocity gives the orbit velocity of the fixed-environment slice. -/
theorem slice_orbit_velocity_of_marked {D : MarkedVarData} {ρ : Slope}
    {ξ : CrossingState (D.lAt ρ) (D.bAt ρ)} {v : Plane} (hq : ξ.q = 0)
    (hv : HasMarkedVelocity D ⟨ρ, ξ⟩ v) :
    PartB.OrbitVelocity (crossingSuccessor (D.lAt ρ) (D.bAt ρ))
      (crossingPredecessor (D.lAt ρ) (D.bAt ρ))
      (crossingDisplacement (D.lAt ρ) (D.bAt ρ)) (fun _ => -v) ξ := by
  let E := crossingSlice D ρ
  have hx (n : ℤ) : markedXMinus D ⟨ρ, ξ⟩ n =
      corner (PartE.crossAt E ξ n).q (PartE.crossAt E ξ n).i := by
    simp only [markedXMinus, markedAt_mk, E]
    rfl
  have hf : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (PartE.crossAt E ξ n).q)
      atTop (𝓝 v) := by
    apply PartE.crossVel_tendsto_of_bounded hv.1
    intro n
    rw [hx, norm_sub_rev]
    exact PartE.crossVel_norm_toPlane_corner_sub_le _ _
  have hb : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (PartE.crossAt E ξ (-(n : ℤ))).q)
      atTop (𝓝 (-v)) := by
    apply PartE.crossVel_tendsto_of_bounded hv.2
    intro n
    rw [hx, norm_sub_rev]
    exact PartE.crossVel_norm_toPlane_corner_sub_le _ _
  have hsumf (n : ℕ) := PartE.crossVel_toPlane_iterate_successor_q (D := E) ξ n
  have hsumb (n : ℕ) := PartE.crossVel_toPlane_iterate_predecessor_q (D := E) ξ n
  have hqP : toPlane ξ.q = 0 := by simp [hq, toPlane]
  simp only [hqP, zero_add, zero_sub] at hsumf hsumb
  constructor
  · simpa only [PartE.crossVel_crossAt_neg_natCast, hsumf, E, crossingSlice] using hb
  · simpa only [PartE.crossVel_crossAt_natCast, hsumb, E, crossingSlice, neg_neg] using hf

end MarkedCrossingAux

open MarkedCrossingAux in
theorem Route.F811 (hF807 : Stmt.F807) (hF806 : Stmt.F806)
    (hF747 : Stmt.F747) (hF744 : Stmt.F744) (hF802 : Stmt.F802)
    (hF801 : Stmt.F801) : Stmt.F811 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM
  let ν := markedMeasure P μ J O Ms Xb D M
  have hbound := hF802 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  have hac : ν.map (fun ξ : MarkedState D => ξ.ω) ≪ P :=
    (Measure.absolutelyContinuous_of_le hbound.1).trans (withDensity_absolutelyContinuous _ _)
  have henv : ∀ᵐ ω ∂P,
      IsMetricConfig ω ∧
      (∀ y, ∀ g ∈ rays ω y, ∃! ρ : Slope, ρ ∈ slopeSet P ∧ IsSupporting μ ρ ∧
        BusemannLinearTo ω g ρ ∧ dir g ⊆ contactArc μ ρ) ∧
      (∀ ξ : MarkedState D, ξ.ω = ω → ξ.ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω →
        markedSideDomain C J O D true ξ ∧ markedSideDomain C J O D false ξ) ∧
      (∀ ξ : MarkedState D, ξ.ω = ω → ξ ∈ markedSigma P μ J O Ms Xb D →
        ∀ (hl : (varNodes C J O ω ξ.ρ ∩ Icc 0 ξ.t).Nonempty)
          (hu : (varNodes C J O ω ξ.ρ ∩ Icc ξ.t (D.L ω ξ.ρ)).Nonempty) (x : Vertex),
          (ξ.s < Profile (D.bAt ξ.ρ) ω ξ.t x → ∀ k : ℕ, ξ.s < Profile (D.bAt ξ.ρ) ω ξ.t
            (markedRay G ω ξ.ρ (tPlus D C J O ω ξ.ρ ξ.t hu) x k)) ∧
          (Profile (D.bAt ξ.ρ) ω ξ.t x < ξ.s → ∀ k : ℕ, Profile (D.bAt ξ.ρ) ω ξ.t
            (markedRay G ω ξ.ρ (tMinus C J O ω ξ.ρ ξ.t hl) x k) < ξ.s)) ∧
      (∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω, ∀ u ∈ varNodes C J O ω ρ, ∀ x,
        markedRay G ω ρ u x ∈ tightRaysFrom ω (D.b ω ρ u) x) ∧
      (∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω, ∀ u ∈ Icc 0 (D.L ω ρ), ∀ x,
        ∀ g ∈ tightRaysFrom ω (D.b ω ρ u) x, g ∈ labelRays ω x ρ) := by
    filter_upwards [ae_isMetricConfig P hP, all_rays_busemann_linear P hP μ hμ,
      hF806 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD,
      hF807 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG,
      hF747 P hP hμ hQ hC hJ hO Ms Xb D hD G hG 0,
      hF744 P hP hμ hQ hC hJ hO Ms Xb D hD] with ω hm ha hd hp ht hl
    exact ⟨hm, ha.1, hd, hp, fun ρ hρ u hu x => (ht ρ hρ u hu x).2.1,
      fun ρ hρ u hu x g hg => ((hl ρ hρ u hu x).2 g hg).1⟩
  have hsigma := (hF801 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM).1
  have henvν := ae_of_ae_map (measurable_marked_env D).aemeasurable (hac.ae_le henv)
  filter_upwards [henvν, ae_restrict_mem₀ hsigma] with ζ hω hζ v hv u hu
  obtain ⟨hmet, hall, hdomain, hphase, htight, hlabel⟩ := hω
  obtain ⟨hl, hr⟩ := hdomain ζ rfl hζ.2.1
  let gh := markedRay G ζ.ω ζ.ρ (tPlus D C J O ζ.ω ζ.ρ ζ.t hr) (markedXMinus D ζ 0)
  let gl := markedRay G ζ.ω ζ.ρ (tMinus C J O ζ.ω ζ.ρ ζ.t hl) (markedXPlus D ζ 0)
  have htP := tPlus_mem D C J O ζ.ω ζ.ρ ζ.t hr
  have htM := tMinus_mem C J O ζ.ω ζ.ρ ζ.t hl
  have hgH := htight ζ.ρ hζ.2.1 _ htP.1 (markedXMinus D ζ 0)
  have hgL := htight ζ.ρ hζ.2.1 _ htM.1 (markedXPlus D ζ 0)
  change contactArc μ ζ.ρ = {u} at hu
  have hdirection {x : Vertex} {g : Ray} (hg : g ∈ rays ζ.ω x)
      (hl : BusemannLinearTo ζ.ω g ζ.ρ) : u ∈ dir g := by
    obtain ⟨σ, ⟨_, _, hσ, hd⟩, _⟩ := hall x g hg
    have he := PartA.busemannLinearTo_unique hσ hl
    have hsub : dir g ⊆ {u} := by simpa only [he, hu] using hd
    obtain ⟨w, hw⟩ := (PartA.dir_nonempty_isCompact_isConnected hmet hg).1
    have hw' : w = u := hsub hw
    exact hw' ▸ hw
  have hdH : u ∈ dir gh := hdirection (by simpa only [hgH.1] using hgH.2.1)
    (hlabel ζ.ρ hζ.2.1 _ ⟨ζ.time_window.1.le.trans htP.2.1, htP.2.2⟩ _ _ hgH).2
  have hdL : u ∈ dir gl := hdirection (by simpa only [hgL.1] using hgL.2.1)
    (hlabel ζ.ρ hζ.2.1 _ ⟨htM.2.1, htM.2.2.trans ζ.time_window.2.le⟩ _ _ hgL).2
  have hp := hphase ζ rfl hζ hl hr
  have hpH : ∀ n, ζ.s < Profile (D.bAt ζ.ρ) ζ.ω ζ.t (gh n) :=
    (hp (markedXMinus D ζ 0)).1 (by simpa only [markedXMinus, markedAt_zero] using ζ.outgoing.1)
  have hpL : ∀ n, Profile (D.bAt ζ.ρ) ζ.ω ζ.t (gl n) < ζ.s :=
    (hp (markedXPlus D ζ 0)).2 (by simpa only [markedXPlus, markedAt_zero] using ζ.outgoing.2)
  rcases ζ with ⟨ρ, ξ⟩
  have hvel := slice_orbit_velocity_of_marked hζ.1 hv
  by_cases hv0 : v = 0
  · simp [hv0]
  · have hn : -v ≠ 0 := neg_ne_zero.mpr hv0
    have hescape {g : Ray} (hg : g ∈ rays ξ.ω (g 0)) :
        Tendsto (fun n => ‖toPlane (g n)‖) atTop atTop :=
      R418.tendsto_norm_toPlane_cofinite.comp (R418.Trap.tendsto_cofinite_of_mem_rays hmet.1 hg)
    have hsplit := orbitSeparation (D.lAt ρ) (D.bAt ρ) ξ (fun _ => -v) hvel hn gh gl
      (by change corner (markedAt D ⟨ρ, ξ⟩ 0).q (markedAt D ⟨ρ, ξ⟩ 0).i = _
          rw [markedAt_zero]; rfl)
      (by change corner (markedAt D ⟨ρ, ξ⟩ 0).q ((markedAt D ⟨ρ, ξ⟩ 0).i + 1) = _
          rw [markedAt_zero]; rfl)
      hgH.2.1.2.1 hgL.2.1.2.1 (hescape hgH.2.1) (hescape hgL.2.1)
      (fun n => PartB.CornerFlux.not_orbitCrosses_of_above ξ (hpH n) (hpH (n + 1)))
      (fun n => PartB.CornerFlux.not_orbitCrosses_of_below ξ (hpL n) (hpL (n + 1)))
    have hθ := PartB.CornerFlux.norm_unit_smul hn
    have hpm : u = ‖-v‖⁻¹ • -v ∨ u = -(‖-v‖⁻¹ • -v) := by
      rcases hsplit with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact PartB.CornerFlux.eq_or_eq_neg_of_mem_arcs hθ (h1 hdH) (h2 hdL)
      · exact PartB.CornerFlux.eq_or_eq_neg_of_mem_arcs hθ (h2 hdL) (h1 hdH)
    have he : -v = ‖-v‖ • (‖-v‖⁻¹ • -v) := (smul_inv_smul₀ (norm_ne_zero_iff.mpr hn) _).symm
    simpa only [neg_neg] using PartE.velPar_eq_inner_smul hθ hpm he

end AhlbergHoffman.A2.PartF
