/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux
public import AhlbergHoffman.A2.PartA.EndOrderAuxSquare

/-!
# Circular orders in angular charts
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartA

theorem argCCW_iff_sbtw_arg {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ArgCCW a b c ↔ sbtw (a.arg : Real.Angle) (b.arg : Real.Angle) (c.arg : Real.Angle) := by
  have hf : ∀ x y z : ℂ,
      ((x.arg < y.arg ∧ y.arg < z.arg) ∨ (y.arg < z.arg ∧ z.arg < x.arg) ∨
        (z.arg < x.arg ∧ x.arg < y.arg)) →
        sbtw (x.arg : Real.Angle) (y.arg : Real.Angle) (z.arg : Real.Angle) := by
    intro x y z h
    rcases h with ⟨hxy, hyz⟩ | ⟨hyz, hzx⟩ | ⟨hzx, hxy⟩
    · exact Planar.sbtw_coe_angle hxy hyz
        (by have := x.neg_pi_lt_arg; have := z.arg_le_pi; linarith)
    · exact (Planar.sbtw_coe_angle hyz hzx
        (by have := y.neg_pi_lt_arg; have := x.arg_le_pi; linarith)).cyclic_right
    · exact (Planar.sbtw_coe_angle hzx hxy
        (by have := z.neg_pi_lt_arg; have := y.arg_le_pi; linarith)).cyclic_left
  constructor
  · exact fun h => hf a b c h.2.2.2
  · intro h
    have hab : a.arg ≠ b.arg := fun he => sbtw_irrefl_left
      (show sbtw (b.arg : Real.Angle) b.arg c.arg by simpa only [he] using h)
    have hbc : b.arg ≠ c.arg := fun he => sbtw_irrefl_right
      (show sbtw (a.arg : Real.Angle) c.arg c.arg by simpa only [he] using h)
    have hac : a.arg ≠ c.arg := fun he => sbtw_irrefl_left_right
      (show sbtw (c.arg : Real.Angle) b.arg c.arg by simpa only [he] using h)
    rcases argCCW_or_argCCW_of_arg_ne ha hb hc hab hbc hac with ho | ho
    · exact ho
    · exact False.elim (sbtw_asymm h ((hf a c b ho.2.2.2).cyclic_left))

theorem sbtw_arg_add_iff (x y z t : ℝ) :
    sbtw ((x + t : ℝ) : Real.Angle) ((y + t : ℝ) : Real.Angle)
      ((z + t : ℝ) : Real.Angle) ↔ sbtw (x : Real.Angle) (y : Real.Angle) (z : Real.Angle) := by
  have hbtw (x y z : ℝ) :
      btw ((x + t : ℝ) : Real.Angle) ((y + t : ℝ) : Real.Angle)
        ((z + t : ℝ) : Real.Angle) ↔ btw (x : Real.Angle) (y : Real.Angle) (z : Real.Angle) := by
    constructor
    · intro h
      apply (QuotientAddGroup.btw_coe_iff' (hp' := ⟨Real.two_pi_pos⟩)).mpr
      have hh := (QuotientAddGroup.btw_coe_iff' (hp' := ⟨Real.two_pi_pos⟩)).mp h
      simpa only [add_sub_add_right_eq_sub] using hh
    · intro h
      apply (QuotientAddGroup.btw_coe_iff' (hp' := ⟨Real.two_pi_pos⟩)).mpr
      have hh := (QuotientAddGroup.btw_coe_iff' (hp' := ⟨Real.two_pi_pos⟩)).mp h
      simpa only [add_sub_add_right_eq_sub] using hh
  rw [sbtw_iff_btw_not_btw, sbtw_iff_btw_not_btw, hbtw, hbtw]

theorem argCCW_mul_right_iff {a b c d : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    ArgCCW (a * d) (b * d) (c * d) ↔ ArgCCW a b c := by
  rw [argCCW_iff_sbtw_arg (mul_ne_zero ha hd) (mul_ne_zero hb hd) (mul_ne_zero hc hd),
    argCCW_iff_sbtw_arg ha hb hc, Complex.arg_mul_coe_angle ha hd,
    Complex.arg_mul_coe_angle hb hd, Complex.arg_mul_coe_angle hc hd,
    ← Real.Angle.coe_add, ← Real.Angle.coe_add, ← Real.Angle.coe_add]
  exact sbtw_arg_add_iff _ _ _ _

theorem functional_apply_eq_slopeNormal (r : Plane →L[ℝ] ℝ) (p : Plane) :
    r p = (slopeNormal r).re * p 0 + (slopeNormal r).im * p 1 := by
  have h0 : toPlane (1, 0) = Convex.e0 := by ext i; fin_cases i <;> simp [toPlane]
  have h1 : toPlane (0, 1) = Convex.e1 := by ext i; fin_cases i <;> simp [toPlane]
  conv_lhs => rw [Convex.decomp p]
  simp only [slopeNormal, h0, h1, map_add, map_smul, smul_eq_mul]
  ring

end AhlbergHoffman.A2.PartA
