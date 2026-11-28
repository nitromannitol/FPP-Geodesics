/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.Basic

/-!
# Helpers for the shift action of `ℤ²`

* `shift_toEquiv_zpow`: `(θ_v)^i = θ_{i v}` as permutations of `Config`;
* `zpow_preimage_eq`: a set invariant under a permutation is invariant under its integer powers;
* `edgeTranslate_hEdge`, `edgeTranslate_vEdge`: the translate of a horizontal (vertical) edge.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

theorem shift_toEquiv_zero : (Shape.shift 0).toEquiv = 1 := by
  ext ω : 1
  rw [Equiv.Perm.one_apply, MeasurableEquiv.coe_toEquiv, Shape.shift_zero]

theorem shift_toEquiv_mul (a b : ℤ × ℤ) :
    (Shape.shift a).toEquiv * (Shape.shift b).toEquiv = (Shape.shift (a + b)).toEquiv := by
  ext ω : 1
  rw [Equiv.Perm.mul_apply, MeasurableEquiv.coe_toEquiv, MeasurableEquiv.coe_toEquiv,
    MeasurableEquiv.coe_toEquiv, Shape.shift_shift, add_comm]

/-- `(θ_v)^i = θ_{i v}` in the permutation group of `Config`. -/
theorem shift_toEquiv_zpow (v : ℤ × ℤ) (i : ℤ) :
    (Shape.shift v).toEquiv ^ i = (Shape.shift (i • v)).toEquiv := by
  induction i using Int.induction_on with
  | zero => rw [zpow_zero, zero_smul, shift_toEquiv_zero]
  | succ n ih =>
    rw [zpow_add_one, ih, shift_toEquiv_mul, add_smul, one_smul]
  | pred n ih =>
    have hinv : (Shape.shift v).toEquiv⁻¹ = (Shape.shift (-v)).toEquiv := by
      rw [inv_eq_iff_mul_eq_one, shift_toEquiv_mul, add_neg_cancel, shift_toEquiv_zero]
    rw [zpow_sub_one, ih, hinv, shift_toEquiv_mul, sub_smul, one_smul, sub_eq_add_neg]

theorem zpow_shift_apply' (v : ℤ × ℤ) (i : ℤ) (ω : Config) :
    ((Shape.shift v).toEquiv ^ i) ω = Shape.shift (i • v) ω := by
  rw [shift_toEquiv_zpow]
  rfl

/-- A set invariant under a permutation is invariant under all its integer powers. -/
theorem zpow_preimage_eq {β : Type*} {σ : Equiv.Perm β} {s : Set β} (h : ⇑σ ⁻¹' s = s) (i : ℤ) :
    ⇑(σ ^ i) ⁻¹' s = s := by
  have hinv : ⇑σ⁻¹ ⁻¹' s = s := by
    ext x
    nth_rewrite 1 [← h]
    rw [mem_preimage, mem_preimage]
    simp
  induction i using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_add_one, Equiv.Perm.coe_mul, preimage_comp, ih, h]
  | pred n ih => rw [zpow_sub_one, Equiv.Perm.coe_mul, preimage_comp, ih, hinv]

theorem edgeTranslate_hEdge (z x : ℤ × ℤ) : edgeTranslate z (hEdge x) = hEdge (x + z) := by
  apply Subtype.ext
  change Sym2.map (fun y => y + z) s(x, x + (1, 0)) = s(x + z, x + z + (1, 0))
  rw [Sym2.map_mk, add_right_comm]

theorem edgeTranslate_vEdge (z x : ℤ × ℤ) : edgeTranslate z (vEdge x) = vEdge (x + z) := by
  apply Subtype.ext
  change Sym2.map (fun y => y + z) s(x, x + (0, 1)) = s(x + z, x + z + (0, 1))
  rw [Sym2.map_mk, add_right_comm]

end AhlbergHoffman.A2
