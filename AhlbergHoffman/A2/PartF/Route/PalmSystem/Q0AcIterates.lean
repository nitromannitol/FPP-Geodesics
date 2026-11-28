/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem

/-!
# Integer iterates of the Palm shift

The inverse
identity is applied on all lattice translates of its full event.
-/

@[expose] public section
open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

theorem Route.F511 (hF508 : Stmt.F508) (hF509 : Stmt.F509) : Stmt.F511 := by
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc H₀ hH₀ X hX R hR
  have hrs : ∀ᵐ ω ∂P, ∀ x : Vertex, ∀ ρ : Slope,
      (latticeShift x ω, ρ) ∈ palmSpace μ C J t₀ (H₀ : ℝ) →
      R (siteShift X (latticeShift x ω, ρ)) = (latticeShift x ω, ρ) := by
    apply ae_all_iff.mpr
    intro x
    have hm : MeasurePreserving (latticeShift x) P P := by
      rw [latticeShift_eq_shift]
      exact hP.ergodic.1.measurePreserving_shift x
    filter_upwards [hm.quasiMeasurePreserving.ae hR] with ω hω ρ hρ
    exact (hω ρ hρ).1
  filter_upwards [hrs, hF508 P hP hμ hQ hC hJ hc H₀ hH₀ hX,
    hF509 P hP hμ hQ hC hJ hc H₀ hH₀ hX] with ω hrs henum hcov
  intro ρ hρ
  have hz := (henum ρ hρ).1
  let w : ℤ → Config × Slope := fun m => (latticeShift (X ω ρ m) ω, ρ)
  have hw0 : w 0 = (ω, ρ) := by simp [w, hz, latticeShift_zero]
  have ht (m : ℤ) : siteShift X (w m) = w (m + 1) := by
    simp only [w, siteShift, (hcov ρ hρ m).2 1, latticeShift_latticeShift]
    congr 2
    abel
  have hr (m : ℤ) : R (w (m + 1)) = w m := by
    rw [← ht m]
    exact hrs (X ω ρ m) ρ (hcov ρ hρ m).1
  have hp : ∀ n : ℕ, (siteShift X)^[n] (ω, ρ) = w n := by
    intro n
    induction n with
    | zero => exact hw0.symm
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      exact ht n
  have hn : ∀ n : ℕ, R^[n] (ω, ρ) = w (-(n : ℤ)) := by
    intro n
    induction n with
    | zero => simpa using hw0.symm
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      have hi : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by omega
      rw [← hi]
      exact hr _
  intro m
  cases m with
  | ofNat n => exact hp n
  | negSucc n => exact hn (n + 1)

end AhlbergHoffman.A2.PartF
