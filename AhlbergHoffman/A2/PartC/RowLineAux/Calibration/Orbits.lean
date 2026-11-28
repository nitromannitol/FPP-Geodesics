/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.RowLineAux.Velocity.Ergodic
public import AhlbergHoffman.A2.PartC.LinesAux.Calibration.Busemann

/-! # Environments along the two successor orbits -/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2.PartC.RowCalibration

theorem iterate_env {X : Type*} [MeasurableSpace X]
    (S : X ≃ᵐ X) (π : X → Config) (ℓ : X → ℤ → ℤ × ℤ)
    (h0 : ∀ w, ℓ w 0 = 0)
    (hpath : ∀ w, ℓ (S w) = RowVelocity.rootedShift (ℓ w) 1)
    (henv : ∀ w, π (S w) = R418.envAct (ℓ w 1) (π w)) (w : X) (n : ℕ) :
    π (S^[n] w) = R418.envAct (ℓ w n) (π w) ∧
      π (S.symm^[n] w) = R418.envAct (ℓ w (-(n : ℤ))) (π w) := by
  have hb (w : X) : π (S.symm w) = R418.envAct (-(ℓ (S.symm w) 1)) (π w) := by
    have hh := henv (S.symm w)
    rw [S.apply_symm_apply] at hh
    rw [hh]
    change π (S.symm w) = Shape.shift _ (Shape.shift _ (π (S.symm w)))
    rw [Shape.shift_shift]
    simp only [add_neg_cancel, Shape.shift_zero]
  induction n with
  | zero => simp only [Function.iterate_zero, id_eq, Nat.cast_zero, neg_zero, h0,
      R418.envAct, Shape.shift_zero, and_self]
  | succ n ih =>
    constructor
    · rw [Function.iterate_succ_apply', henv, ih.1,
        (RowVelocity.iterate_path S ℓ h0 hpath w n).1]
      rw [R418.envAct, R418.envAct, R418.envAct, Shape.shift_shift]
      congr 1
      rw [Nat.cast_add, Nat.cast_one]
      abel_nf
    · rw [Function.iterate_succ_apply', hb, ih.2]
      have hh := (RowVelocity.iterate_path S ℓ h0 hpath w (n + 1)).2 1
      rw [Function.iterate_succ_apply'] at hh
      rw [hh]
      rw [R418.envAct, R418.envAct, R418.envAct, Shape.shift_shift]
      congr 1
      rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega]
      abel_nf

end AhlbergHoffman.A2.PartC.RowCalibration
