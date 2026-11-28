/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.GapCountAux
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Angles
public import AhlbergHoffman.A2.PartA.CyclicOrderAux
public import AhlbergHoffman.A2.PartA.LabelAuxOrder
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Topology.UniformSpace.HeineCantor

import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# An angle coordinate cut at a supporting functional
-/

@[expose] public section

open Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

noncomputable def slopeUnit (r : Plane →L[ℝ] ℝ) : ℂ :=
  slopeComplex r / ‖slopeComplex r‖

noncomputable def slopeTurn (q r : Plane →L[ℝ] ℝ) : ℂ :=
  (-Complex.exp (-(slopeComplex q).arg * Complex.I)) * slopeUnit r

noncomputable def slopeAngle (q r : Plane →L[ℝ] ℝ) : ℝ :=
  (slopeTurn q r).arg + Real.pi

theorem slopeUnit_arg {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) : (slopeUnit r).arg = (slopeComplex r).arg := by
  have hz : slopeComplex r ≠ 0 := isSupporting_ne_zero_slopeComplex hr
  have hn : 0 < ‖slopeComplex r‖ := norm_pos_iff.mpr hz
  unfold slopeUnit
  rw [div_eq_mul_inv, ← Complex.ofReal_inv]
  rw [mul_comm]
  exact Complex.arg_real_mul _ (inv_pos.mpr hn)

theorem slopeUnit_exp_arg {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) :
    slopeUnit r = Complex.exp ((slopeComplex r).arg * Complex.I) := by
  have hz : slopeComplex r ≠ 0 := isSupporting_ne_zero_slopeComplex hr
  have hn : ‖slopeComplex r‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  unfold slopeUnit
  calc
    slopeComplex r / ‖slopeComplex r‖ =
        (‖slopeComplex r‖ * Complex.exp ((slopeComplex r).arg * Complex.I)) /
          ‖slopeComplex r‖ := by rw [Complex.norm_mul_exp_arg_mul_I]
    _ = Complex.exp ((slopeComplex r).arg * Complex.I) := by field_simp [hn]

theorem slopeTurn_norm {μ : PlaneNorm} {q r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) : ‖slopeTurn q r‖ = 1 := by
  have hu : ‖slopeUnit r‖ = 1 := by
    simp [slopeUnit, norm_ne_zero_iff.mpr
      (isSupporting_ne_zero_slopeComplex hr)]
  have hc : ‖-Complex.exp (-(slopeComplex q).arg * Complex.I)‖ = 1 := by
    rw [norm_neg, Complex.norm_exp]
    simp
  rw [slopeTurn, norm_mul, hc, hu]
  norm_num

theorem slopeTurn_self {μ : PlaneNorm} {q : Plane →L[ℝ] ℝ}
    (hq : IsSupporting μ q) : slopeTurn q q = -1 := by
  rw [slopeTurn, slopeUnit_exp_arg hq]
  calc
    (-Complex.exp (-(slopeComplex q).arg * Complex.I)) *
        Complex.exp ((slopeComplex q).arg * Complex.I) =
        -(Complex.exp (-(slopeComplex q).arg * Complex.I) *
          Complex.exp ((slopeComplex q).arg * Complex.I)) := by ring
    _ = -1 := by
      rw [← Complex.exp_add]
      have harg : -(slopeComplex q).arg * Complex.I +
          (slopeComplex q).arg * Complex.I = 0 := by ring
      rw [harg]
      simp

theorem slopeTurn_injective {μ : PlaneNorm} {q r s : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) (hs : IsSupporting μ s)
    (he : slopeTurn q r = slopeTurn q s) : r = s := by
  have hc : -(Complex.exp (-(slopeComplex q).arg * Complex.I)) ≠ 0 :=
    neg_ne_zero.mpr (Complex.exp_ne_zero _)
  have hu : slopeUnit r = slopeUnit s := by
    exact (mul_left_cancel₀ hc) (by simpa [slopeTurn] using he)
  have harg : (slopeComplex r).arg = (slopeComplex s).arg := by
    calc
      (slopeComplex r).arg = (slopeUnit r).arg := (slopeUnit_arg hr).symm
      _ = (slopeUnit s).arg := congrArg Complex.arg hu
      _ = (slopeComplex s).arg := slopeUnit_arg hs
  exact eq_of_slopeComplex_arg_eq hr hs harg

theorem slopeAngle_mem {μ : PlaneNorm} {q r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) :
    slopeAngle q r ∈ Ioc 0 (2 * Real.pi) := by
  have hw : ‖slopeTurn q r‖ = 1 := slopeTurn_norm hr
  have hw0 : slopeTurn q r ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  have harg := Complex.arg_mem_Ioc (slopeTurn q r)
  constructor
  · dsimp [slopeAngle]
    linarith [harg.1]
  · dsimp [slopeAngle]
    linarith [harg.2]

theorem slopeAngle_eq_two_pi_iff {μ : PlaneNorm} {q r : Plane →L[ℝ] ℝ}
    (hq : IsSupporting μ q) (hr : IsSupporting μ r) :
    slopeAngle q r = 2 * Real.pi ↔ r = q := by
  constructor
  · intro h
    have harg : (slopeTurn q r).arg = Real.pi := by
      dsimp [slopeAngle] at h
      linarith
    have hturn : slopeTurn q r = -1 := by
      have harg' : (slopeTurn q r).arg = (-1 : ℂ).arg := by simpa using harg
      have hray : SameRay ℝ (slopeTurn q r) (-1) :=
        Complex.sameRay_of_arg_eq harg'
      have hcoeff := hray.norm_smul_eq
      rw [slopeTurn_norm hr] at hcoeff
      have hcoeff' : (-1 : ℂ) = slopeTurn q r := by simpa using hcoeff
      exact hcoeff'.symm
    have : slopeTurn q r = slopeTurn q q := by rw [slopeTurn_self hq, hturn]
    exact (slopeTurn_injective hr hq this)
  · rintro rfl
    simp only [slopeAngle, slopeTurn_self hq, Complex.arg_neg_one]
    ring

theorem slopeAngle_ne_two_pi {μ : PlaneNorm} {q r : Plane →L[ℝ] ℝ}
    (hq : IsSupporting μ q) (hr : IsSupporting μ r) (hne : r ≠ q) :
    slopeAngle q r < 2 * Real.pi := by
  have hmem := slopeAngle_mem (q := q) hr
  have hne' : slopeAngle q r ≠ 2 * Real.pi := fun h => hne (slopeAngle_eq_two_pi_iff hq hr |>.mp h)
  exact lt_of_le_of_ne hmem.2 hne'

theorem slopeTurn_eq_exp_arg {μ : PlaneNorm} {q r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) :
    slopeTurn q r = Complex.exp ((slopeTurn q r).arg * Complex.I) := by
  have hn := slopeTurn_norm (q := q) hr
  calc
    slopeTurn q r = (‖slopeTurn q r‖ : ℝ) *
        Complex.exp ((slopeTurn q r).arg * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I (slopeTurn q r)).symm
    _ = Complex.exp ((slopeTurn q r).arg * Complex.I) := by rw [hn]; simp

theorem slopeTurn_eq_exp_angle {μ : PlaneNorm} {q r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) :
    slopeTurn q r = Complex.exp ((slopeAngle q r - Real.pi) * Complex.I) := by
  have h := slopeTurn_eq_exp_arg (q := q) hr
  unfold slopeAngle
  rw [show ((↑((slopeTurn q r).arg + Real.pi) : ℂ) - ↑Real.pi) =
    (↑(slopeTurn q r).arg : ℂ) by exact_mod_cast (show
      (slopeTurn q r).arg + Real.pi - Real.pi = (slopeTurn q r).arg by ring)]
  exact h

theorem slopeCCW_iff_cyclic_slopeAngle {μ : PlaneNorm}
    {q a r b : Plane →L[ℝ] ℝ} (ha : IsSupporting μ a)
    (hr : IsSupporting μ r) (hb : IsSupporting μ b) :
    SlopeCCW a r b ↔ cyclicAngle (slopeAngle q a) (slopeAngle q r) (slopeAngle q b) := by
  have hRaw := slopeCCW_iff_cyclicAngle
    (isSupporting_ne_zero_slopeComplex ha) (isSupporting_ne_zero_slopeComplex hr)
    (isSupporting_ne_zero_slopeComplex hb)
  have hUnitArgs (x : Plane →L[ℝ] ℝ) (hx : IsSupporting μ x) :
      (slopeUnit x).arg = (slopeComplex x).arg := slopeUnit_arg hx
  have hArg : ArgCCW (slopeUnit a) (slopeUnit r) (slopeUnit b) ↔
      ArgCCW (slopeTurn q a) (slopeTurn q r) (slopeTurn q b) := by
    let c : ℂ := -Complex.exp (-(slopeComplex q).arg * Complex.I)
    have hc : c ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
    have hca : slopeTurn q a = slopeUnit a * c := by
      simp [slopeTurn, c, mul_comm]
    have hcr : slopeTurn q r = slopeUnit r * c := by
      simp [slopeTurn, c, mul_comm]
    have hcb : slopeTurn q b = slopeUnit b * c := by
      simp [slopeTurn, c, mul_comm]
    rw [hca, hcr, hcb]
    exact (argCCW_mul_right_iff
      (norm_ne_zero_iff.mp (by simp [slopeUnit, isSupporting_ne_zero_slopeComplex ha]))
      (norm_ne_zero_iff.mp (by simp [slopeUnit, isSupporting_ne_zero_slopeComplex hr]))
      (norm_ne_zero_iff.mp (by simp [slopeUnit, isSupporting_ne_zero_slopeComplex hb])) hc).symm
  have hTurn : ArgCCW (slopeTurn q a) (slopeTurn q r) (slopeTurn q b) ↔
      cyclicAngle (slopeAngle q a) (slopeAngle q r) (slopeAngle q b) := by
    have hta : slopeTurn q a ≠ 0 := norm_ne_zero_iff.mp (by
      rw [slopeTurn_norm ha]; norm_num)
    have htr : slopeTurn q r ≠ 0 := norm_ne_zero_iff.mp (by
      rw [slopeTurn_norm hr]; norm_num)
    have htb : slopeTurn q b ≠ 0 := norm_ne_zero_iff.mp (by
      rw [slopeTurn_norm hb]; norm_num)
    have hcyc : cyclicAngle (slopeTurn q a).arg (slopeTurn q r).arg
        (slopeTurn q b).arg ↔
        cyclicAngle (slopeAngle q a) (slopeAngle q r) (slopeAngle q b) := by
      unfold cyclicAngle
      simp only [slopeAngle]
      constructor <;> intro h <;> rcases h with h | h | h
      · exact Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩
      · exact Or.inr (Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩)
      · exact Or.inr (Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩)
      · exact Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩
      · exact Or.inr (Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩)
      · exact Or.inr (Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩)
    unfold AhlbergHoffman.A2.ArgCCW
    change (slopeTurn q a ≠ 0 ∧ slopeTurn q r ≠ 0 ∧ slopeTurn q b ≠ 0 ∧
      cyclicAngle (slopeTurn q a).arg (slopeTurn q r).arg (slopeTurn q b).arg) ↔ _
    constructor
    · rintro ⟨_, _, _, h⟩
      exact hcyc.mp h
    · intro h
      exact ⟨hta, htr, htb, hcyc.mpr h⟩
  have hUnit : cyclicAngle (slopeUnit a).arg (slopeUnit r).arg (slopeUnit b).arg ↔
      ArgCCW (slopeUnit a) (slopeUnit r) (slopeUnit b) := by
    have hUa : slopeUnit a ≠ 0 := by
      rw [slopeUnit_exp_arg ha]
      exact Complex.exp_ne_zero _
    have hUr : slopeUnit r ≠ 0 := by
      rw [slopeUnit_exp_arg hr]
      exact Complex.exp_ne_zero _
    have hUb : slopeUnit b ≠ 0 := by
      rw [slopeUnit_exp_arg hb]
      exact Complex.exp_ne_zero _
    unfold AhlbergHoffman.A2.ArgCCW
    change cyclicAngle (slopeUnit a).arg (slopeUnit r).arg (slopeUnit b).arg ↔
      (slopeUnit a ≠ 0 ∧ slopeUnit r ≠ 0 ∧ slopeUnit b ≠ 0 ∧
        cyclicAngle (slopeUnit a).arg (slopeUnit r).arg (slopeUnit b).arg)
    constructor
    · intro h
      exact ⟨hUa, hUr, hUb, h⟩
    · rintro ⟨_, _, _, h⟩
      exact h
  have hRawUnit : cyclicAngle (slopeComplex a).arg (slopeComplex r).arg
      (slopeComplex b).arg ↔
      cyclicAngle (slopeUnit a).arg (slopeUnit r).arg (slopeUnit b).arg := by
    rw [hUnitArgs a ha, hUnitArgs r hr, hUnitArgs b hb]
  exact hRaw.trans (hRawUnit.trans (hUnit.trans (hArg.trans hTurn)))

theorem slopeAngle_injective {μ : PlaneNorm} {q r s : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) (hs : IsSupporting μ s)
    (h : slopeAngle q r = slopeAngle q s) : r = s := by
  apply slopeTurn_injective (q := q) hr hs
  calc
    slopeTurn q r = Complex.exp ((slopeAngle q r - Real.pi) * Complex.I) :=
      slopeTurn_eq_exp_angle hr
    _ = Complex.exp ((slopeAngle q s - Real.pi) * Complex.I) := by rw [h]
    _ = slopeTurn q s := (slopeTurn_eq_exp_angle hs).symm

theorem continuousAt_slopeTurn {μ : PlaneNorm} {q r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) :
    ContinuousAt (slopeTurn q) r := by
  have hs : ContinuousAt slopeComplex r := by
    change ContinuousAt slopeNormal r
    exact continuous_slopeNormal.continuousAt
  have hden : ‖slopeComplex r‖ ≠ 0 := norm_ne_zero_iff.mpr
    (isSupporting_ne_zero_slopeComplex hr)
  have hdenC : (‖slopeComplex r‖ : ℂ) ≠ 0 := by exact_mod_cast hden
  have hcden : ContinuousAt (fun x => (‖slopeComplex x‖ : ℂ)) r :=
    Complex.continuous_ofReal.continuousAt.comp
      (continuous_norm.continuousAt.comp hs)
  have hu : ContinuousAt slopeUnit r := by
    unfold slopeUnit
    exact hs.div hcden hdenC
  change ContinuousAt (fun x => (-Complex.exp (-(slopeComplex q).arg * Complex.I)) *
    slopeUnit x) r
  exact continuousAt_const.mul hu

theorem slopeTurn_mem_slitPlane {μ : PlaneNorm} {q r : Plane →L[ℝ] ℝ}
    (hq : IsSupporting μ q) (hr : IsSupporting μ r) (hne : r ≠ q) :
    slopeTurn q r ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff_arg.mpr
  constructor
  · intro harg
    have htop : slopeAngle q r = 2 * Real.pi := by
      dsimp [slopeAngle]
      rw [harg]
      ring
    exact hne ((slopeAngle_eq_two_pi_iff hq hr).mp htop)
  · intro hzero
    have hn := slopeTurn_norm (q := q) hr
    rw [hzero] at hn
    norm_num at hn

theorem continuousAt_slopeAngle {μ : PlaneNorm} {q r : Plane →L[ℝ] ℝ}
    (hq : IsSupporting μ q) (hr : IsSupporting μ r) (hne : r ≠ q) :
    ContinuousAt (slopeAngle q) r := by
  have hs : ContinuousAt slopeComplex r := by
    change ContinuousAt slopeNormal r
    exact continuous_slopeNormal.continuousAt
  have hden : ‖slopeComplex r‖ ≠ 0 := norm_ne_zero_iff.mpr
    (isSupporting_ne_zero_slopeComplex hr)
  have hdenC : (‖slopeComplex r‖ : ℂ) ≠ 0 := by exact_mod_cast hden
  have hcden : ContinuousAt (fun x => (‖slopeComplex x‖ : ℂ)) r :=
    Complex.continuous_ofReal.continuousAt.comp
      (continuous_norm.continuousAt.comp hs)
  have hu : ContinuousAt slopeUnit r := by
    unfold slopeUnit
    exact hs.div hcden hdenC
  have hw : ContinuousAt (slopeTurn q) r := by
    change ContinuousAt (fun x => (-Complex.exp (-(slopeComplex q).arg * Complex.I)) *
      slopeUnit x) r
    exact continuousAt_const.mul hu
  have harg : ContinuousAt (fun x => (slopeTurn q x).arg) r :=
    Complex.continuousAt_arg (slopeTurn_mem_slitPlane hq hr hne) |>.comp hw
  change ContinuousAt (fun x => (slopeTurn q x).arg + Real.pi) r
  exact harg.add_const Real.pi

end AhlbergHoffman.A2.PartA
