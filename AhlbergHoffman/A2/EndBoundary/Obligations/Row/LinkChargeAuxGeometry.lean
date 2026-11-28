/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAuxAngles
public import AhlbergHoffman.A2.Surface.ArgCCW
public import AhlbergHoffman.Infra.Planar.Square
public import AhlbergHoffman.Statements.ToPlane

/-!
# Helpers for the link charge (B2-link-charge): angular keys of directions

In the frame of a nonzero normal `n` a direction `u` with `⟨n, u⟩ > 0` has rotated coordinate
`linkChargeRot n u` in the open right half plane, and the slope `σ u` is its tangent. A forward
direction `u` gets the key `arg (rot u)` in `(-π/2, π/2)` and the opposite direction `-u` gets the
key `arg (rot u) + π` in `(π/2, 3π/2)`. Three directions whose keys increase inside this window of
length `2π` are in strict counterclockwise cyclic order.
-/

@[expose] public section

namespace AhlbergHoffman.A2.EndBoundary

/-- The coordinate of `v` in the frame of `n`: `conj ν * (v 0 + i v 1)` with `ν = n 1 + i n 2`. -/
noncomputable def linkChargeRot (n : ℤ × ℤ) (v : Plane) : ℂ :=
  ⟨(n.1 : ℝ) * v 0 + (n.2 : ℝ) * v 1, (n.1 : ℝ) * v 1 - (n.2 : ℝ) * v 0⟩

/-- The forward direction `v` (flag `false`) or the backward direction `-v` (flag `true`). -/
noncomputable def linkChargeDir (b : Bool) (v : Plane) : Plane := if b then -v else v

/-- The angular key of a direction: `arg` of the rotated coordinate, shifted by `π` for a
backward direction. -/
noncomputable def linkChargeAng (n : ℤ × ℤ) (b : Bool) (v : Plane) : ℝ :=
  (linkChargeRot n v).arg + if b then Real.pi else 0

theorem linkChargeRot_re (n : ℤ × ℤ) (v : Plane) :
    (linkChargeRot n v).re = inner ℝ (toPlane n) v := by
  simp [linkChargeRot, toPlane, PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem linkChargeRot_im (n : ℤ × ℤ) (v : Plane) :
    (linkChargeRot n v).im = inner ℝ (toPlane (-n.2, n.1)) v := by
  simp [linkChargeRot, toPlane, PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem linkChargeRot_neg (n : ℤ × ℤ) (v : Plane) :
    linkChargeRot n (-v) = -linkChargeRot n v := by
  apply Complex.ext <;> simp [linkChargeRot] <;> ring

theorem linkChargeRot_eq_mul (n : ℤ × ℤ) (v : Plane) :
    linkChargeRot n v = (⟨v 0, v 1⟩ : ℂ) * starRingEnd ℂ ⟨(n.1 : ℝ), (n.2 : ℝ)⟩ := by
  apply Complex.ext <;> simp [linkChargeRot] <;> ring

theorem linkChargeRot_ne_zero {n : ℤ × ℤ} {v : Plane} (h : 0 < (linkChargeRot n v).re) :
    linkChargeRot n v ≠ 0 := by
  intro h0
  rw [h0] at h
  simp at h

theorem linkChargeRot_dir_ne_zero {n : ℤ × ℤ} {v : Plane} (b : Bool)
    (h : 0 < (linkChargeRot n v).re) : linkChargeRot n (linkChargeDir b v) ≠ 0 := by
  cases b
  · simpa [linkChargeDir] using linkChargeRot_ne_zero h
  · simpa [linkChargeDir, linkChargeRot_neg] using linkChargeRot_ne_zero h

theorem linkCharge_arg_mem {w : ℂ} (h : 0 < w.re) : -(Real.pi / 2) < w.arg ∧ w.arg < Real.pi / 2 :=
  abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h))

theorem linkCharge_arg_lt_iff {w w' : ℂ} (h : 0 < w.re) (h' : 0 < w'.re) :
    w.arg < w'.arg ↔ w.im / w.re < w'.im / w'.re := by
  have := Real.strictMonoOn_tan.lt_iff_lt (linkCharge_arg_mem h) (linkCharge_arg_mem h')
  simpa [Complex.tan_arg] using this.symm

/-- Keys of forward directions lie in `(-π/2, π/2)`. -/
theorem linkChargeAng_false_mem {n : ℤ × ℤ} {v : Plane} (h : 0 < (linkChargeRot n v).re) :
    -(Real.pi / 2) < linkChargeAng n false v ∧ linkChargeAng n false v < Real.pi / 2 := by
  simpa [linkChargeAng] using linkCharge_arg_mem h

/-- Keys of backward directions lie in `(π/2, 3π/2)`. -/
theorem linkChargeAng_true_mem {n : ℤ × ℤ} {v : Plane} (h : 0 < (linkChargeRot n v).re) :
    Real.pi / 2 < linkChargeAng n true v ∧ linkChargeAng n true v < 3 * Real.pi / 2 := by
  have := linkCharge_arg_mem h
  simp only [linkChargeAng, ite_true]
  constructor <;> linarith [this.1, this.2]

/-- Keys of two directions of the same sign are ordered like the slopes. -/
theorem linkChargeAng_lt_iff {n : ℤ × ℤ} {v v' : Plane} (b : Bool)
    (h : 0 < (linkChargeRot n v).re) (h' : 0 < (linkChargeRot n v').re) :
    linkChargeAng n b v < linkChargeAng n b v' ↔
      (linkChargeRot n v).im / (linkChargeRot n v).re <
        (linkChargeRot n v').im / (linkChargeRot n v').re := by
  rw [← linkCharge_arg_lt_iff h h']
  cases b <;> simp [linkChargeAng]

/-- Keys are bounded by `3π/2` and below by `-π/2`. -/
theorem linkChargeAng_bounds {n : ℤ × ℤ} {v : Plane} (b : Bool) (h : 0 < (linkChargeRot n v).re) :
    -(Real.pi / 2) < linkChargeAng n b v ∧ linkChargeAng n b v < 3 * Real.pi / 2 := by
  cases b
  · have := linkChargeAng_false_mem h
    constructor <;> linarith [this.1, this.2, Real.pi_pos]
  · have := linkChargeAng_true_mem h
    constructor <;> linarith [this.1, this.2, Real.pi_pos]

/-- The angle of the rotated direction is its key. -/
theorem linkChargeRot_dir_arg_coe {n : ℤ × ℤ} {v : Plane} (b : Bool)
    (h : 0 < (linkChargeRot n v).re) :
    (((linkChargeRot n (linkChargeDir b v)).arg : ℝ) : Real.Angle) =
      ((linkChargeAng n b v : ℝ) : Real.Angle) := by
  cases b
  · simp [linkChargeDir, linkChargeAng]
  · simp only [linkChargeDir, linkChargeAng, ite_true, linkChargeRot_neg,
      Complex.arg_neg_coe_angle (linkChargeRot_ne_zero h), Real.Angle.coe_add]

/-- **Directions whose keys increase are in counterclockwise order.** -/
theorem linkCharge_argCCW {n : ℤ × ℤ} (hn : n ≠ 0) {v₁ v₂ v₃ : Plane} {b₁ b₂ b₃ : Bool}
    (h₁ : 0 < (linkChargeRot n v₁).re) (h₂ : 0 < (linkChargeRot n v₂).re)
    (h₃ : 0 < (linkChargeRot n v₃).re)
    (h₁₂ : linkChargeAng n b₁ v₁ < linkChargeAng n b₂ v₂)
    (h₂₃ : linkChargeAng n b₂ v₂ < linkChargeAng n b₃ v₃) :
    ArgCCW (⟨(linkChargeDir b₁ v₁) 0, (linkChargeDir b₁ v₁) 1⟩ : ℂ)
      ⟨(linkChargeDir b₂ v₂) 0, (linkChargeDir b₂ v₂) 1⟩
      ⟨(linkChargeDir b₃ v₃) 0, (linkChargeDir b₃ v₃) 1⟩ := by
  have hν : (⟨(n.1 : ℝ), (n.2 : ℝ)⟩ : ℂ) ≠ 0 := by
    intro h
    apply hn
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Complex.zero_re, Complex.zero_im] at h1 h2
    exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
  have hd : starRingEnd ℂ ⟨(n.1 : ℝ), (n.2 : ℝ)⟩ ≠ 0 := by simpa using hν
  have e₁ := linkChargeRot_dir_ne_zero b₁ h₁
  have e₂ := linkChargeRot_dir_ne_zero b₂ h₂
  have e₃ := linkChargeRot_dir_ne_zero b₃ h₃
  rw [linkChargeRot_eq_mul] at e₁ e₂ e₃
  refine (PartA.argCCW_mul_right_iff (left_ne_zero_of_mul e₁) (left_ne_zero_of_mul e₂)
    (left_ne_zero_of_mul e₃) hd).mp ?_
  rw [← linkChargeRot_eq_mul, ← linkChargeRot_eq_mul, ← linkChargeRot_eq_mul]
  rw [← linkChargeRot_eq_mul] at e₁ e₂ e₃
  rw [PartA.argCCW_iff_sbtw_arg e₁ e₂ e₃, linkChargeRot_dir_arg_coe b₁ h₁,
    linkChargeRot_dir_arg_coe b₂ h₂, linkChargeRot_dir_arg_coe b₃ h₃]
  refine Planar.sbtw_coe_angle h₁₂ h₂₃ ?_
  have := (linkChargeAng_bounds b₁ h₁).1
  have := (linkChargeAng_bounds b₃ h₃).2
  linarith [Real.pi_pos]

end AhlbergHoffman.A2.EndBoundary
