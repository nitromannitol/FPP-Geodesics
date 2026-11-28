/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.VelocityOrbit

/-!
# Two-sided crossing velocity

Birkhoff averaging on the finite crossing measure,
endpoint limits by bounded corner offsets, and the midpoint flux identity.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner OneCornerCrossingAux

theorem Route.F112 (hF105 : Stmt.F105) (hF106 : Stmt.F106) (hF107 : Stmt.F107)
    (hF108 : Stmt.F108) (hF111 : Stmt.F111) : Stmt.F112 := by
  intro P inst hP μ hμ C hC p u hu a b r₁ r₂ ha hb hr₁ hr₂ hord
  let A := level C r₁ r₂
  let M := crossMeasure A P
  have hfin := (hF105 P hP hC hr₁.1 hr₂.1).1
  have : IsFiniteMeasure M := hfin
  have hm := hF107 P hP hC hr₁.1 hr₂.1
  have hi := (hF106 P hP hC hr₁.1 hr₂.1).mono fun ξ h => h.symm
  obtain ⟨V, hVm, hVi, hVae, hVinv, hVint⟩ := exists_ae_orbit_velocity
    hm.2.1 hm.1.1 hm.2.2 hm.1.2 hi outwardStep measurable_outwardStep
    ⟨∑ i : Fin 4, ‖toPlane (step i)‖, fun ξ =>
      Finset.single_le_sum (fun i _ => norm_nonneg (toPlane (step i))) (Finset.mem_univ ξ.i)⟩
  refine ⟨fun ξ => -V ξ, hVm.neg, hVi.neg, ?_, ?_, ?_⟩
  · filter_upwards [hVae, hF108 P hP hC hr₁.1 hr₂.1,
      ae_mem_crossSet (aemeasurable_level_coordinate hC hr₁.1 hr₂.1)] with ξ hv hc hξ
    obtain ⟨hs, hr⟩ := velocity_position_sums
      (fun j n => ((hc.1 j).2 n).1) (fun j n => ((hc.2 j).2 n).1)
    apply velocity_endpoint_of_position hξ.1
    · simpa only [hs] using hv.2
    · simpa only [hr, neg_neg] using hv.1
  · filter_upwards [hVinv] with ξ h using congrArg Neg.neg h
  · have hmflux := (integral_midDisp_eq_neg_step
      (aemeasurable_level_coordinate hC hr₁.1 hr₂.1) hm.1.1 hm.1.2).2
    rw [integral_neg, hVint, ← hmflux]
    exact (hF111 P hP hμ hC hu ha hb hr₁ hr₂ hord).2

end AhlbergHoffman.A2.PartF
