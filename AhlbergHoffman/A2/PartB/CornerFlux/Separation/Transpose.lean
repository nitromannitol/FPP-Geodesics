/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Separation.Core

/-!
# The lattice separation theorem for any nonzero velocity

A line of nonzero vertical velocity is brought to one of nonzero horizontal velocity by the
exchange of the two coordinates, which reverses orientation and exchanges the two sides.
-/

@[expose] public section

open Filter AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.CornerFlux.Separation

open AhlbergHoffman.A2.PartB.CornerFlux Contour

/-- Exchange of the two coordinates. -/
def swapV (z : Vertex) : Vertex := (z.2, z.1)

theorem swapV_injective : Function.Injective swapV := fun x y h => by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext h2 h1

theorem swapV_add (x y : Vertex) : swapV (x + y) = swapV x + swapV y := rfl

theorem step_swap (i : Fin 4) : swapV (step i) = step (3 - i) := by
  fin_cases i <;> rfl

theorem corner_swap (q : Vertex) (i : Fin 4) :
    corner (swapV q) (3 - i) = swapV (corner q (i + 1)) ∧
      corner (swapV q) (3 - i + 1) = swapV (corner q i) := by
  obtain ⟨q1, q2⟩ := q
  fin_cases i <;> refine ⟨?_, ?_⟩ <;> simp [corner, swapV]

theorem nrm_swapV (z : Vertex) : nrm (swapV z) = nrm z := by
  unfold nrm swapV; ring

theorem psi_swapV (a b : ℝ) (z : Vertex) : psi b a (swapV z) = - psi a b z := by
  unfold psi swapV; simp only; ring

section

variable {ℓ : ℤ → Vertex} {ι : ℤ → Fin 4} {a b : ℝ}

theorem dualEdge_swap (n : ℤ) :
    dualEdge (fun n => swapV (ℓ n)) (fun n => 3 - ι n) n =
      (swapV (dualEdge ℓ ι n).2, swapV (dualEdge ℓ ι n).1) := by
  obtain ⟨h1, h2⟩ := corner_swap (ℓ n) (ι n)
  simp only [dualEdge]
  rw [h1, h2]

theorem weakLeft_swap {g : ℕ → Vertex} :
    WeakLeft b a (fun k => swapV (g k)) ↔ WeakRight a b g := by
  unfold WeakLeft WeakRight
  simp only [nrm_swapV, psi_swapV, neg_le_neg_iff]

theorem weakRight_swap {g : ℕ → Vertex} :
    WeakRight b a (fun k => swapV (g k)) ↔ WeakLeft a b g := by
  unfold WeakLeft WeakRight
  simp only [nrm_swapV, psi_swapV, neg_le]

theorem asym_swap (hA : Asym ℓ a b) : Asym (fun n => swapV (ℓ n)) b a := by
  intro ε hε
  obtain ⟨N, hN⟩ := hA ε hε
  exact ⟨N, fun n hn => ⟨(hN n hn).2, (hN n hn).1⟩⟩

/-- The lattice separation theorem for a line of nonzero velocity. -/
theorem separation_lattice (hstep : ∀ n, ℓ (n + 1) = ℓ n + step (ι n))
    (hopp : ∀ n m, dualEdge ℓ ι n ≠ (dualEdge ℓ ι m).swap)
    (hA : Asym ℓ a b) (hab : a ≠ 0 ∨ b ≠ 0) {g₁ g₂ : ℕ → Vertex}
    (hg₁ : ∀ k, squareLattice.Adj (g₁ k) (g₁ (k + 1)))
    (hg₂ : ∀ k, squareLattice.Adj (g₂ k) (g₂ (k + 1)))
    (h₁ : g₁ 0 = (dualEdge ℓ ι 0).1) (h₂ : g₂ 0 = (dualEdge ℓ ι 0).2)
    (hno₁ : ∀ k n, dualEdge ℓ ι n ≠ (g₁ k, g₁ (k + 1)) ∧ dualEdge ℓ ι n ≠ (g₁ (k + 1), g₁ k))
    (hno₂ : ∀ k n, dualEdge ℓ ι n ≠ (g₂ k, g₂ (k + 1)) ∧ dualEdge ℓ ι n ≠ (g₂ (k + 1), g₂ k))
    (hesc₁ : Tendsto (fun k => nrm (g₁ k)) atTop atTop)
    (hesc₂ : Tendsto (fun k => nrm (g₂ k)) atTop atTop) :
    (WeakLeft a b g₁ ∧ WeakRight a b g₂) ∨ (WeakRight a b g₁ ∧ WeakLeft a b g₂) := by
  by_cases ha : a ≠ 0
  · exact separation_core hstep hopp hA ha hg₁ hg₂ h₁ h₂ hno₁ hno₂ hesc₁ hesc₂
  · have hb : b ≠ 0 := hab.resolve_left ha
    have hsw : ∀ n, swapV (ℓ (n + 1)) = swapV (ℓ n) + step (3 - ι n) := fun n => by
      rw [hstep n, swapV_add, step_swap]
    have hadj : ∀ g : ℕ → Vertex, (∀ k, squareLattice.Adj (g k) (g (k + 1))) →
        ∀ k, squareLattice.Adj (swapV (g k)) (swapV (g (k + 1))) := fun g hg k => by
      have := hg k
      rw [squareLattice_adj_iff] at this ⊢
      simp only [swapV]
      omega
    have hopp' : ∀ n m, dualEdge (fun n => swapV (ℓ n)) (fun n => 3 - ι n) n ≠
        (dualEdge (fun n => swapV (ℓ n)) (fun n => 3 - ι n) m).swap := by
      intro n m h
      rw [dualEdge_swap, dualEdge_swap] at h
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h
      apply hopp n m
      obtain ⟨h1, h2⟩ := h
      have e1 := swapV_injective h1
      have e2 := swapV_injective h2
      rw [Prod.swap_prod_mk]
      exact Prod.ext e2 e1
    have key : ∀ (g : ℕ → Vertex) (e : Vertex × Vertex),
        (∀ k n, dualEdge ℓ ι n ≠ (g k, g (k + 1)) ∧ dualEdge ℓ ι n ≠ (g (k + 1), g k)) →
        ∀ k n, dualEdge (fun n => swapV (ℓ n)) (fun n => 3 - ι n) n ≠
            (swapV (g k), swapV (g (k + 1))) ∧
          dualEdge (fun n => swapV (ℓ n)) (fun n => 3 - ι n) n ≠
            (swapV (g (k + 1)), swapV (g k)) := by
      intro g _ hno k n
      rw [dualEdge_swap]
      constructor
      · intro h
        simp only [Prod.mk.injEq] at h
        exact (hno k n).2 (Prod.ext (swapV_injective h.2) (swapV_injective h.1))
      · intro h
        simp only [Prod.mk.injEq] at h
        exact (hno k n).1 (Prod.ext (swapV_injective h.2) (swapV_injective h.1))
    have := separation_core (a := b) (b := a) (g₁ := fun k => swapV (g₂ k))
      (g₂ := fun k => swapV (g₁ k)) hsw hopp' (asym_swap hA) hb (hadj g₂ hg₂) (hadj g₁ hg₁)
      (by rw [h₂, dualEdge_swap]) (by rw [h₁, dualEdge_swap])
      (key g₂ (0, 0) hno₂) (key g₁ (0, 0) hno₁)
      (by simpa only [nrm_swapV] using hesc₂) (by simpa only [nrm_swapV] using hesc₁)
    rw [weakLeft_swap, weakRight_swap, weakLeft_swap, weakRight_swap] at this
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨h2, h1⟩

end

end AhlbergHoffman.A2.PartB.CornerFlux.Separation
