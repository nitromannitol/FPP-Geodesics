/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Route.AeInverse
public import AhlbergHoffman.A2.PartE.Route.CrossVelocity

/-!
# Birkhoff velocities for maps inverted almost everywhere

A measurable equivalence representing two almost everywhere measurable inverse maps,
followed by the bounded planar Birkhoff theorem. This is the measure theoretic step of the two-sided crossing velocity.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF.OneCornerCrossingAux

/-- Iteration respects almost everywhere equality of preserving maps. -/
theorem ae_iterates_eq {X : Type*} [MeasurableSpace X] {M : Measure X}
    {S T : X → X} (hS : Measure.QuasiMeasurePreserving S M M) (he : S =ᵐ[M] T) :
    ∀ᵐ x ∂M, ∀ n : ℕ, S^[n] x = T^[n] x := by
  apply ae_all_iff.mpr
  intro n
  induction n with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ n ih =>
    filter_upwards [ih, (hS.iterate n).ae he] with x hx heq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← hx, heq]

/-- A measurable, preserving equivalence representing almost everywhere inverse maps. -/
theorem exists_equiv_of_ae_inverse {X : Type*} [MeasurableSpace X] {M : Measure X}
    {S R : X → X} (hS : AEMeasurable S M) (hR : AEMeasurable R M)
    (hmS : M.map S = M) (hmR : M.map R = M)
    (hi : ∀ᵐ x ∂M, R (S x) = x ∧ S (R x) = x) :
    ∃ T : X ≃ᵐ X, MeasurePreserving T M M ∧
      (⇑T =ᵐ[M] S) ∧ (⇑T.symm =ᵐ[M] R) := by
  let S' := hS.mk S
  let R' := hR.mk R
  have hs : S =ᵐ[M] S' := hS.ae_eq_mk
  have hr : R =ᵐ[M] R' := hR.ae_eq_mk
  have hpS : MeasurePreserving S' M M :=
    ⟨hS.measurable_mk, (Measure.map_congr hs).symm.trans hmS⟩
  have hpR : MeasurePreserving R' M M :=
    ⟨hR.measurable_mk, (Measure.map_congr hr).symm.trans hmR⟩
  have hi' : ∀ᵐ x ∂M, R' (S' x) = x ∧ S' (R' x) = x := by
    filter_upwards [hs, hr, hpS.quasiMeasurePreserving.ae hr,
      hpR.quasiMeasurePreserving.ae hs, hi] with x hsx hrx hrs hsr hix
    exact ⟨(hrs.symm.trans (congrArg R hsx.symm)).trans hix.1,
      (hsr.symm.trans (congrArg S hrx.symm)).trans hix.2⟩
  refine ⟨PartE.aeInvEquiv hpS hpR, PartE.measurePreserving_aeInvEquiv hpS hpR hi', ?_, ?_⟩
  · filter_upwards [PartE.ae_mem_aeInvSet hpS hpR hi', hs] with x hx hsx
    exact (PartE.aeInvEquiv_apply_of_mem hpS hpR hx).trans hsx.symm
  · filter_upwards [PartE.ae_mem_aeInvSet hpS hpR hi', hr] with x hx hrx
    exact (PartE.aeInvEquiv_symm_apply_of_mem hpS hpR hx).trans hrx.symm

/-- Bounded planar Birkhoff averages, including invariance of the velocity. -/
theorem exists_ae_orbit_velocity {X : Type*} [MeasurableSpace X] {M : Measure X}
    [IsFiniteMeasure M] {S R : X → X}
    (hS : AEMeasurable S M) (hR : AEMeasurable R M)
    (hmS : M.map S = M) (hmR : M.map R = M)
    (hi : ∀ᵐ x ∂M, R (S x) = x ∧ S (R x) = x)
    (d : X → Plane) (hd : Measurable d) (hb : ∃ C, ∀ x, ‖d x‖ ≤ C) :
    ∃ V : X → Plane, Measurable V ∧ Integrable V M ∧
      (∀ᵐ x ∂M, PartB.OrbitVelocity S R d V x) ∧
      (∀ᵐ x ∂M, V (R x) = V x) ∧ ∫ x, V x ∂M = ∫ x, d x ∂M := by
  obtain ⟨T, hT, heS, heR⟩ := exists_equiv_of_ae_inverse hS hR hmS hmR hi
  have hTr := hT.symm T
  obtain ⟨V, hm, hint, hv, he⟩ := PartB.exists_orbitVelocity M T T.symm
    ⟨T.left_inv, T.right_inv⟩ hT hTr d hd hb
  have hf := ae_iterates_eq hT.quasiMeasurePreserving heS
  have hr := ae_iterates_eq hTr.quasiMeasurePreserving heR
  refine ⟨V, hm, hint, ?_, ?_, he⟩
  · filter_upwards [hv, hf, hr] with x hx hfx hrx
    simpa only [PartB.OrbitVelocity, hfx, hrx] using hx
  · filter_upwards [hv, hTr.quasiMeasurePreserving.ae hv, heR] with x hx hy hRx
    rw [← hRx]
    exact PartE.crossVel_orbitVelocity_fst_eq T d V (T.apply_symm_apply x) hx.1 hy.1

end AhlbergHoffman.A2.PartF.OneCornerCrossingAux
