/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FiniteNetAuxAngle
public import AhlbergHoffman.Infra.Convex.Circle
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform control of supporting functionals by their directions
-/

@[expose] public section

open Set Metric
open scoped Topology

namespace AhlbergHoffman.A2.PartA

noncomputable def slopeAnglePhase (t : ℝ) : ℂ :=
  Complex.exp ((t - Real.pi) * Complex.I)

theorem slopeAnglePhase_zero : slopeAnglePhase 0 = -1 := by
  unfold slopeAnglePhase
  calc
    Complex.exp ((↑(0 : ℝ) - ↑Real.pi) * Complex.I) =
        Complex.exp (-(Real.pi * Complex.I)) := by
      congr 1
      push_cast
      ring
    _ = -1 := Complex.exp_neg_pi_mul_I

theorem slopeAnglePhase_two_pi : slopeAnglePhase (2 * Real.pi) = -1 := by
  unfold slopeAnglePhase
  calc
    Complex.exp ((↑(2 * Real.pi : ℝ) - ↑Real.pi) * Complex.I) =
        Complex.exp (Real.pi * Complex.I) := by
      congr 1
      push_cast
      ring
    _ = -1 := Complex.exp_pi_mul_I

theorem slopeAnglePhase_eq_turn {μ : PlaneNorm} {q r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) :
    slopeAnglePhase (slopeAngle q r) = slopeTurn q r :=
  (slopeTurn_eq_exp_angle hr).symm

theorem exists_slope_turn_modulus (μ : PlaneNorm) {q : Plane →L[ℝ] ℝ}
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ r s : Plane →L[ℝ] ℝ, IsSupporting μ r → IsSupporting μ s →
      dist (slopeTurn q r) (slopeTurn q s) < η → ‖r - s‖ < ε := by
  classical
  let E := {r : Plane →L[ℝ] ℝ // IsSupporting μ r}
  have hEcompact : IsCompact {r : Plane →L[ℝ] ℝ | IsSupporting μ r} :=
    AhlbergHoffman.Convex.isCompact_setOf_isSupporting μ.2
  have : CompactSpace E := isCompact_iff_compactSpace.mp hEcompact
  let f : E → ℂ := fun r => slopeTurn q r.1
  have hfcont : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro r
    exact (continuousAt_slopeTurn r.2).comp continuousAt_subtype_val
  have hfinj : Function.Injective f := by
    intro r s hrs
    apply Subtype.ext
    exact slopeTurn_injective r.2 s.2 hrs
  let Y := Set.range f
  let g : E → Y := fun r => ⟨f r, ⟨r, rfl⟩⟩
  have hgbij : Function.Bijective g := by
    constructor
    · intro r s hrs
      exact hfinj (congrArg Subtype.val hrs)
    · intro y
      rcases y.2 with ⟨r, hr⟩
      exact ⟨r, Subtype.ext hr⟩
  let e := Equiv.ofBijective g hgbij
  have hgcont : Continuous g := hfcont.subtype_mk fun r => ⟨r, rfl⟩
  let H : E ≃ₜ Y := Continuous.homeoOfEquivCompactToT2 (f := e) hgcont
  have : CompactSpace Y := isCompact_iff_compactSpace.mp (isCompact_range hfcont)
  have hYcompact : IsCompact (Set.univ : Set Y) := isCompact_univ
  let inv : Y → E := H.symm
  have hinvCont : Continuous inv := H.symm.continuous
  have hinvUC := hYcompact.uniformContinuousOn_of_continuous hinvCont.continuousOn
  obtain ⟨η, hη, hcontrol⟩ := Metric.uniformContinuousOn_iff.mp hinvUC ε hε
  refine ⟨η, hη, ?_⟩
  intro r s hr hs hdist
  let rE : E := ⟨r, hr⟩
  let sE : E := ⟨s, hs⟩
  let rY : Y := ⟨f rE, ⟨rE, rfl⟩⟩
  let sY : Y := ⟨f sE, ⟨sE, rfl⟩⟩
  have hrInv : (inv rY).1 = r := by
    have hval : f (inv rY) = f rE := by
      have h := H.apply_symm_apply rY
      exact congrArg Subtype.val h
    exact congrArg Subtype.val (hfinj hval)
  have hsInv : (inv sY).1 = s := by
    have hval : f (inv sY) = f sE := by
      have h := H.apply_symm_apply sY
      exact congrArg Subtype.val h
    exact congrArg Subtype.val (hfinj hval)
  have hYdist : dist rY sY < η := by
    change dist (slopeTurn q r) (slopeTurn q s) < η
    exact hdist
  have hdistInv := hcontrol rY (Set.mem_univ _) sY (Set.mem_univ _) hYdist
  have hri : inv rY = rE := Subtype.ext hrInv
  have hsi : inv sY = sE := Subtype.ext hsInv
  rw [hri, hsi] at hdistInv
  change dist r s < ε at hdistInv
  simpa [dist_eq_norm] using hdistInv

theorem exists_slope_angle_coordinate_modulus (μ : PlaneNorm) {q : Plane →L[ℝ] ℝ}
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ r s : Plane →L[ℝ] ℝ, IsSupporting μ r → IsSupporting μ s →
      ∀ x y : ℝ, x ∈ Icc 0 (2 * Real.pi) → y ∈ Icc 0 (2 * Real.pi) →
      slopeAnglePhase x = slopeTurn q r → slopeAnglePhase y = slopeTurn q s →
      |x - y| < δ → ‖r - s‖ < ε := by
  obtain ⟨η, hη, hturn⟩ := exists_slope_turn_modulus μ (q := q) hε
  have hphaseCont : Continuous slopeAnglePhase := by
    unfold slopeAnglePhase
    fun_prop
  have hphaseUC : UniformContinuousOn slopeAnglePhase (Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hphaseCont.continuousOn
  obtain ⟨δ, hδ, hcontrol⟩ :=
    Metric.uniformContinuousOn_iff.mp hphaseUC η hη
  refine ⟨δ, hδ, ?_⟩
  intro r s hr hs x y hx hy hxr hys hxy
  have hdist : dist x y < δ := by simpa [Real.dist_eq] using hxy
  have hphaseDist := hcontrol x hx y hy hdist
  have hturnDist : dist (slopeTurn q r) (slopeTurn q s) < η := by
    simpa only [← hxr, ← hys] using hphaseDist
  exact hturn r s hr hs hturnDist

end AhlbergHoffman.A2.PartA
