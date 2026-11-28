/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FiniteNetAuxModulus
public import AhlbergHoffman.A2.PartA.GapCornerAux

/-!
# Angle coordinate cut at a supporting functional (helpers for `exists_bracket_in_skeleton`)

For a supporting functional `c` the coordinate `slopeAngle c` takes supporting functionals to
`(0, 2π]`, with `c` itself at `2π`. This file records the facts used by the skeleton bracket:
every angle is realized by a supporting functional, a small change of angle is a small change of
functional, and counterclockwise order is the order of the coordinate.
-/

public section

open Set Filter Topology

namespace AhlbergHoffman.A2.Prescribed

open AhlbergHoffman.A2.PartA

/-- Every angle in `(0, 2π]` is the coordinate of a supporting functional. -/
theorem skelBr_exists_slopeAngle_eq (μ : PlaneNorm) (c : Plane →L[ℝ] ℝ)
    {t : ℝ} (ht : t ∈ Ioc 0 (2 * Real.pi)) :
    ∃ x : Plane →L[ℝ] ℝ, IsSupporting μ x ∧ slopeAngle c x = t := by
  have hp2 : 0 < 2 * Real.pi := by positivity
  set A : ℝ := (slopeComplex c).arg with hA
  set ψ : ℝ := toIocMod hp2 (-Real.pi) (t + A) with hψ
  set n : ℤ := toIocDiv hp2 (-Real.pi) (t + A) with hn
  have hψmem : ψ ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
    toIocMod_mem_Ioc hp2 (-Real.pi) _
  have hψn : ψ + n • (2 * Real.pi) = t + A := toIocMod_add_toIocDiv_zsmul hp2 _ _
  obtain ⟨x, hx, hxarg⟩ := exists_supporting_arg μ (θ := ψ)
    ⟨hψmem.1, by linarith [hψmem.2]⟩
  refine ⟨x, hx, ?_⟩
  have hunit : slopeUnit x = Complex.exp ((ψ : ℂ) * Complex.I) := by
    rw [slopeUnit_exp_arg hx]
    have : (slopeComplex x).arg = ψ := hxarg
    rw [this]
  set w : ℝ := Real.pi - A + ψ with hw
  have hturn : slopeTurn c x = Complex.exp ((w : ℂ) * Complex.I) := by
    unfold slopeTurn
    rw [hunit]
    have e1 : (w : ℂ) * Complex.I =
        (Real.pi : ℂ) * Complex.I + (-(A : ℂ) * Complex.I) + (ψ : ℂ) * Complex.I := by
      rw [hw]; push_cast; ring
    rw [e1, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hwt : w = (t - Real.pi) + (1 - n) • (2 * Real.pi) := by
    rw [sub_smul, one_smul]
    have : ψ = t + A - n • (2 * Real.pi) := by linarith
    rw [hw, this]
    ring
  have harg : (slopeTurn c x).arg = t - Real.pi := by
    rw [hturn, Complex.arg_exp_mul_I]
    refine (toIocMod_eq_iff hp2).2 ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, 1 - n, hwt⟩
  unfold slopeAngle
  rw [harg]
  ring

/-- Close angles give close supporting functionals. -/
theorem skelBr_norm_sub_lt_of_angle_close (μ : PlaneNorm) {c : Plane →L[ℝ] ℝ} {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : Plane →L[ℝ] ℝ, IsSupporting μ x → IsSupporting μ y →
      |slopeAngle c x - slopeAngle c y| < δ → ‖x - y‖ < ε := by
  obtain ⟨δ, hδ, h⟩ := exists_slope_angle_coordinate_modulus μ (q := c) hε
  exact ⟨δ, hδ, fun x y hx hy hxy =>
    h x y hx hy _ _ (Ioc_subset_Icc_self (slopeAngle_mem (q := c) hx))
      (Ioc_subset_Icc_self (slopeAngle_mem (q := c) hy))
      (slopeAnglePhase_eq_turn hx) (slopeAnglePhase_eq_turn hy) hxy⟩

/-- Order of the angle coordinate implies counterclockwise order. -/
theorem skelBr_slopeCCW_of_lt {μ : PlaneNorm} {c a r b : Plane →L[ℝ] ℝ}
    (ha : IsSupporting μ a) (hr : IsSupporting μ r) (hb : IsSupporting μ b)
    (h₁ : slopeAngle c a < slopeAngle c r) (h₂ : slopeAngle c r < slopeAngle c b) :
    SlopeCCW a r b :=
  (slopeCCW_iff_cyclic_slopeAngle ha hr hb).2 (Or.inl ⟨h₁, h₂⟩)

/-- Counterclockwise order from `a` to `b` with `a` before `b` is the order of the angle
coordinate. -/
theorem skelBr_lt_of_slopeCCW {μ : PlaneNorm} {c a r b : Plane →L[ℝ] ℝ}
    (ha : IsSupporting μ a) (hr : IsSupporting μ r) (hb : IsSupporting μ b)
    (hab : slopeAngle c a < slopeAngle c b) (h : SlopeCCW a r b) :
    slopeAngle c a < slopeAngle c r ∧ slopeAngle c r < slopeAngle c b := by
  rcases (slopeCCW_iff_cyclic_slopeAngle (q := c) ha hr hb).1 h with h | h | h
  · exact h
  · exact absurd hab (not_lt.2 h.2.le)
  · exact absurd hab (not_lt.2 h.1.le)

end AhlbergHoffman.A2.Prescribed
