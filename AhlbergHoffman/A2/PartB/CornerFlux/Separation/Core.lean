/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Separation.Far
public import AhlbergHoffman.A2.PartB.CornerFlux.Separation.Jump
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The lattice separation theorem for a line of nonzero horizontal velocity

Two primal rays, started at the two ends of a crossed primal edge and crossing no edge crossed by
the dual line, escape in opposite closed half-planes of the velocity.
-/

@[expose] public section

open Filter AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.CornerFlux.Separation

open AhlbergHoffman.A2.PartB.CornerFlux Contour

/-- No far part of `g` lies strictly on the right of the velocity `(a, b)`. -/
def WeakLeft (a b : ℝ) (g : ℕ → Vertex) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ k in atTop, -(c * nrm (g k)) ≤ psi a b (g k)

/-- No far part of `g` lies strictly on the left of the velocity `(a, b)`. -/
def WeakRight (a b : ℝ) (g : ℕ → Vertex) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ k in atTop, psi a b (g k) ≤ c * nrm (g k)

theorem adj_step (q : Vertex) (i : Fin 4) : squareLattice.Adj q (q + step i) := by
  obtain ⟨q1, q2⟩ := q
  rw [squareLattice_adj_iff]
  fin_cases i <;> simp [step] <;> omega

theorem nrm_sub_one_one_le (x : Vertex) : nrm (x - (1, 1)) ≤ nrm x + 2 := by
  unfold nrm
  simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub, Int.cast_one]
  have h1 := abs_sub ((x.1 : ℝ)) 1
  have h2 := abs_sub ((x.2 : ℝ)) 1
  simp only [abs_one] at h1 h2
  linarith

theorem psi_sub_one_one (a b : ℝ) (x : Vertex) :
    psi a b (x - (1, 1)) = psi a b x - (a - b) := by
  unfold psi
  simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub, Int.cast_one]
  ring

section Ray

variable {ℓ : ℤ → Vertex} {a b : ℝ}

/-- A ray of constant winding number that is not weakly on the right has that winding number
equal to the left far value. -/
theorem ray_left {wL wR : ℤ}
    (hfar : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ z : Vertex,
      (ε * nrm z + R ≤ psi a b z → lineWinding ℓ z = wL) ∧
      (psi a b z ≤ -(ε * nrm z) - R → lineWinding ℓ z = wR))
    {g : ℕ → Vertex} {w : ℤ} (hw : ∀ k, primalWinding ℓ (g k) = w)
    (hesc : Tendsto (fun k => nrm (g k)) atTop atTop) (h : ¬ WeakRight a b g) : w = wL := by
  unfold WeakRight at h
  push Not at h
  obtain ⟨c, hc, hfreq⟩ := h
  obtain ⟨R, hR⟩ := hfar (c / 2) (by positivity)
  have hev := hesc.eventually_ge_atTop (2 * (c + R + |a - b|) / c)
  obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually hev).exists
  have hk2' : 2 * (c + R + |a - b|) ≤ nrm (g k) * c := by
    rwa [div_le_iff₀ hc] at hk2
  have h1 := (hR (g k - (1, 1))).1 (by
    rw [psi_sub_one_one]
    have := nrm_sub_one_one_le (g k)
    have := le_abs_self (a - b)
    have := abs_nonneg (a - b)
    nlinarith)
  rw [← hw k]
  exact h1

theorem ray_right {wL wR : ℤ}
    (hfar : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ z : Vertex,
      (ε * nrm z + R ≤ psi a b z → lineWinding ℓ z = wL) ∧
      (psi a b z ≤ -(ε * nrm z) - R → lineWinding ℓ z = wR))
    {g : ℕ → Vertex} {w : ℤ} (hw : ∀ k, primalWinding ℓ (g k) = w)
    (hesc : Tendsto (fun k => nrm (g k)) atTop atTop) (h : ¬ WeakLeft a b g) : w = wR := by
  unfold WeakLeft at h
  push Not at h
  obtain ⟨c, hc, hfreq⟩ := h
  obtain ⟨R, hR⟩ := hfar (c / 2) (by positivity)
  have hev := hesc.eventually_ge_atTop (2 * (c + R + |a - b|) / c)
  obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually hev).exists
  have hk2' : 2 * (c + R + |a - b|) ≤ nrm (g k) * c := by
    rwa [div_le_iff₀ hc] at hk2
  have h1 := (hR (g k - (1, 1))).2 (by
    rw [psi_sub_one_one]
    have := nrm_sub_one_one_le (g k)
    have := neg_abs_le (a - b)
    have := abs_nonneg (a - b)
    nlinarith)
  rw [← hw k]
  exact h1

end Ray

section Main

variable {ℓ : ℤ → Vertex} {ι : ℤ → Fin 4} {a b : ℝ}

theorem primalWinding_const (hstep : ∀ n, ℓ (n + 1) = ℓ n + step (ι n))
    (hadj : ∀ n, squareLattice.Adj (ℓ n) (ℓ (n + 1))) (hc : ColumnFinite ℓ) {g : ℕ → Vertex}
    (hg : ∀ k, squareLattice.Adj (g k) (g (k + 1)))
    (hno : ∀ k n, dualEdge ℓ ι n ≠ (g k, g (k + 1)) ∧ dualEdge ℓ ι n ≠ (g (k + 1), g k)) :
    ∀ k, primalWinding ℓ (g k) = primalWinding ℓ (g 0) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih]
    exact (primalWinding_eq_of_adj hstep hadj hc (hg k) (fun n => (hno k n).1)
      (fun n => (hno k n).2)).symm

/-- The lattice separation theorem for a line of nonzero horizontal velocity. -/
theorem separation_core (hstep : ∀ n, ℓ (n + 1) = ℓ n + step (ι n))
    (hopp : ∀ n m, dualEdge ℓ ι n ≠ (dualEdge ℓ ι m).swap)
    (hA : Asym ℓ a b) (ha : a ≠ 0) {g₁ g₂ : ℕ → Vertex}
    (hg₁ : ∀ k, squareLattice.Adj (g₁ k) (g₁ (k + 1)))
    (hg₂ : ∀ k, squareLattice.Adj (g₂ k) (g₂ (k + 1)))
    (h₁ : g₁ 0 = (dualEdge ℓ ι 0).1) (h₂ : g₂ 0 = (dualEdge ℓ ι 0).2)
    (hno₁ : ∀ k n, dualEdge ℓ ι n ≠ (g₁ k, g₁ (k + 1)) ∧ dualEdge ℓ ι n ≠ (g₁ (k + 1), g₁ k))
    (hno₂ : ∀ k n, dualEdge ℓ ι n ≠ (g₂ k, g₂ (k + 1)) ∧ dualEdge ℓ ι n ≠ (g₂ (k + 1), g₂ k))
    (hesc₁ : Tendsto (fun k => nrm (g₁ k)) atTop atTop)
    (hesc₂ : Tendsto (fun k => nrm (g₂ k)) atTop atTop) :
    (WeakLeft a b g₁ ∧ WeakRight a b g₂) ∨ (WeakRight a b g₁ ∧ WeakLeft a b g₂) := by
  have hadj : ∀ n, squareLattice.Adj (ℓ n) (ℓ (n + 1)) := fun n => by
    rw [hstep n]; exact adj_step _ _
  have hc := hA.columnFinite ha
  obtain ⟨wL, wR, hne, hfar⟩ := farField hA ha hadj
  have c₁ := primalWinding_const hstep hadj hc hg₁ hno₁
  have c₂ := primalWinding_const hstep hadj hc hg₂ hno₂
  have hw : primalWinding ℓ (g₁ 0) ≠ primalWinding ℓ (g₂ 0) := by
    rw [h₁, h₂]; exact primalWinding_ne_of_crossed hstep hadj hc hopp 0
  set w₁ := primalWinding ℓ (g₁ 0)
  set w₂ := primalWinding ℓ (g₂ 0)
  have A₁ := fun h => ray_left hfar c₁ hesc₁ h
  have B₁ := fun h => ray_right hfar c₁ hesc₁ h
  have A₂ := fun h => ray_left hfar c₂ hesc₂ h
  have B₂ := fun h => ray_right hfar c₂ hesc₂ h
  by_cases h1L : w₁ = wL
  · left
    refine ⟨?_, ?_⟩
    · by_contra hnot; exact hne (h1L.symm.trans (B₁ hnot))
    · by_contra hnot
      exact hw (h1L.trans (A₂ hnot).symm)
  · by_cases h1R : w₁ = wR
    · right
      refine ⟨?_, ?_⟩
      · by_contra hnot; exact h1L (A₁ hnot)
      · by_contra hnot; exact hw (h1R.trans (B₂ hnot).symm)
    · have hl₁ : WeakLeft a b g₁ := by by_contra hnot; exact h1R (B₁ hnot)
      have hr₁ : WeakRight a b g₁ := by by_contra hnot; exact h1L (A₁ hnot)
      by_cases h2L : w₂ = wL
      · right
        refine ⟨hr₁, ?_⟩
        by_contra hnot; exact hne (h2L.symm.trans (B₂ hnot))
      · left
        refine ⟨hl₁, ?_⟩
        by_contra hnot; exact h2L (A₂ hnot)

end Main

end AhlbergHoffman.A2.PartB.CornerFlux.Separation
