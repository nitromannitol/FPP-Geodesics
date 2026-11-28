/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.Sides
public import AhlbergHoffman.A2.PartC.WedgeAux.Coalesce.LatticeExterior

/-! # Lines of coalescing rays agree locally far from the origin -/

@[expose] public section

namespace AhlbergHoffman.A2.PartC

open AhlbergHoffman AhlbergHoffman.Planar

theorem coalesce_shift_match (f f' : ℕ → ℤ × ℤ) (s s' i j : ℕ)
    (hc : ∀ k, f (i + k) = f' (j + k)) (m : ℕ) (hm : i + s' + 1 ≤ m) :
    ∃ m' : ℕ, 1 ≤ m' ∧ f' (s' + m') = f (s + m) ∧ f' (s' + (m' + 1)) = f (s + (m + 1)) ∧
      f' (s' + (m' - 1)) = f (s + (m - 1)) := by
  have key : ∀ k, i ≤ k → f k = f' (j + (k - i)) := fun k hk => by
    have := hc (k - i)
    rwa [show i + (k - i) = k by omega] at this
  refine ⟨m + s + j - i - s', by omega, ?_, ?_, ?_⟩
  · rw [key (s + m) (by omega)]; congr 1; omega
  · rw [key (s + (m + 1)) (by omega)]; congr 1; omega
  · rw [key (s + (m - 1)) (by omega)]; congr 1; omega

theorem coalesce_symm {g h : ℕ → ℤ × ℤ} (hc : AhlbergHoffman.A2.Coalesce g h) :
    AhlbergHoffman.A2.Coalesce h g := by
  obtain ⟨i, j, hij⟩ := hc
  exact ⟨j, i, fun k => (hij k).symm⟩

/-- Far from the origin, the lines of two pairs of coalescing rays pass through the same vertices
with the same neighbours on the line. -/
theorem coalesce_line_match {Rm Rp Rm' Rp' : ℕ → ℤ × ℤ} (h0 : Rm 0 = Rp 0) (hne : Rm ≠ Rp)
    (h0' : Rm' 0 = Rp' 0) (hne' : Rm' ≠ Rp')
    (hcm : AhlbergHoffman.A2.Coalesce Rm Rm') (hcp : AhlbergHoffman.A2.Coalesce Rp Rp') :
    ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ |n| → ∃ n' : ℤ,
      lineOfRays Rm' Rp' n' = lineOfRays Rm Rp n ∧
      lineOfRays Rm' Rp' (n' - 1) = lineOfRays Rm Rp (n - 1) ∧
      lineOfRays Rm' Rp' (n' + 1) = lineOfRays Rm Rp (n + 1) := by
  obtain ⟨i, j, hij⟩ := hcp
  obtain ⟨i2, j2, hij2⟩ := hcm
  refine ⟨i + i2 + splitIndex Rm' Rp' + 1, fun n hn => ?_⟩
  rcases le_or_gt 0 n with hpos | hneg
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
    have hm : i + i2 + splitIndex Rm' Rp' + 1 ≤ m := by
      rw [abs_of_nonneg hpos] at hn; omega
    obtain ⟨m', hm'1, e0, e1, e2⟩ := coalesce_shift_match Rp Rp' (splitIndex Rm Rp)
      (splitIndex Rm' Rp') i j hij m (by omega)
    refine ⟨m', ?_, ?_, ?_⟩
    · rw [lineOfRays_natCast, lineOfRays_natCast]; exact e0
    · rw [show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega,
        show (m' : ℤ) - 1 = ((m' - 1 : ℕ) : ℤ) by omega, lineOfRays_natCast, lineOfRays_natCast]
      exact e2
    · rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega,
        show (m' : ℤ) + 1 = ((m' + 1 : ℕ) : ℤ) by omega, lineOfRays_natCast, lineOfRays_natCast]
      exact e1
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
    have hm : i + i2 + splitIndex Rm' Rp' + 1 ≤ m := by
      rw [abs_neg, abs_of_nonneg (by positivity)] at hn; omega
    obtain ⟨m', hm'1, e0, e1, e2⟩ := coalesce_shift_match Rm Rm' (splitIndex Rm Rp)
      (splitIndex Rm' Rp') i2 j2 hij2 m (by omega)
    refine ⟨-(m' : ℤ), ?_, ?_, ?_⟩
    · rw [lineOfRays_neg' h0 hne, lineOfRays_neg' h0' hne']; exact e0
    · rw [show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by push_cast; ring,
        show -(m' : ℤ) - 1 = -((m' + 1 : ℕ) : ℤ) by push_cast; ring,
        lineOfRays_neg' h0 hne, lineOfRays_neg' h0' hne']
      exact e1
    · rw [show -(m : ℤ) + 1 = -((m - 1 : ℕ) : ℤ) by omega,
        show -(m' : ℤ) + 1 = -((m' - 1 : ℕ) : ℤ) by omega,
        lineOfRays_neg' h0 hne, lineOfRays_neg' h0' hne']
      exact e2

end AhlbergHoffman.A2.PartC
