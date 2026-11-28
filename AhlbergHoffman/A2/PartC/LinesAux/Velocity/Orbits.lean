/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.LinesAux.Velocity.Successor
public import AhlbergHoffman.A2.PartC.LinesAux.Velocity.Ergodic

/-! # Successor orbits and displacement sums on a line -/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartC.Velocity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Config} {Q : Measure Ω}
  {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config}

/-- Forward and backward iterates of recentering are the vertices of the line. -/
theorem iterates_eq_recenter (hE : R418.IsStationaryExtension P Q τ π)
    (S : Ω ≃ᵐ Ω) (w : Ω) {ℓ : ℤ → ℤ × ℤ} (h0 : ℓ 0 = 0)
    (hrec : ∀ i : ℤ, S (τ (ℓ i) w) = τ (ℓ (i + 1)) w) (n : ℕ) :
    S^[n] w = τ (ℓ n) w ∧ S.symm^[n] w = τ (ℓ (-(n : ℤ))) w := by
  induction n with
  | zero => simp only [Function.iterate_zero, id_eq, Nat.cast_zero, neg_zero, h0, hE.act_zero,
      and_self]
  | succ n ih =>
    constructor
    · rw [Function.iterate_succ_apply', ih.1, hrec]
      simp only [Nat.cast_add, Nat.cast_one]
    · rw [Function.iterate_succ_apply', ih.2]
      apply S.injective
      rw [S.apply_symm_apply, hrec]
      congr 2
      omega

/-- Sums of successor displacements telescope to the two endpoints of a line. The backward
sum starts at `S.symm w`, so that the endpoints are exactly `0` and `ℓ (-n)`. -/
theorem displacement_sums (hE : R418.IsStationaryExtension P Q τ π)
    (S : Ω ≃ᵐ Ω) (s : Ω → ℤ × ℤ → ℤ × ℤ) (w : Ω)
    {ℓ : ℤ → ℤ × ℤ} (h0 : ℓ 0 = 0)
    (hfollow : ∀ i : ℤ, ℓ (i + 1) = ℓ i + s w (ℓ i))
    (hrec : ∀ i : ℤ, S (τ (ℓ i) w) = τ (ℓ (i + 1)) w)
    (hdisp : ∀ i : ℤ, s (τ (ℓ i) w) 0 = s w (ℓ i)) (n : ℕ) :
    birkhoffSum S (fun u => toPlane (s u 0)) n w = toPlane (ℓ n) ∧
      birkhoffSum S.symm (fun u => toPlane (s u 0)) n (S.symm w) =
        -toPlane (ℓ (-(n : ℤ))) := by
  induction n with
  | zero => simp only [birkhoffSum_zero_apply, Nat.cast_zero, neg_zero, h0,
      R418.toPlane_zero', neg_zero, and_self]
  | succ n ih =>
    constructor
    · rw [birkhoffSum_succ_apply, ih.1, (iterates_eq_recenter hE S w h0 hrec n).1,
        hdisp, Nat.cast_add, Nat.cast_one, hfollow, R418.toPlane_add]
    · rw [birkhoffSum_succ_apply, ih.2, ← Function.iterate_succ_apply,
        (iterates_eq_recenter hE S w h0 hrec (n + 1)).2, hdisp]
      have hh := congrArg toPlane (hfollow (-((n + 1 : ℕ) : ℤ)))
      rw [R418.toPlane_add, show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega] at hh
      rw [hh]
      abel

end AhlbergHoffman.A2.PartC.Velocity
