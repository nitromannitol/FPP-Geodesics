/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core

/-!
# The planar facts about a half-plane (DEFL5)

For an axial or diagonal normal `n` and a translate `H = {x : n · x ≥ n · t}`, the normal coordinate
`s(x) = n · x`, the tangential coordinate `u(x) = τ · x` (`τ = (-n₂, n₁)`), the end order of rays
going to `s = +∞` (by the heights `u` of their first hits of distant lines `s = M`), and the
crossing property of walks from boundary sites.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartD

/-- The coordinate along the normal `n`. -/
def nCoord (n : ℤ × ℤ) (x : ℤ × ℤ) : ℤ := n.1 * x.1 + n.2 * x.2

/-- The coordinate along the tangent `τ = (-n₂, n₁)`. -/
def tCoord (n : ℤ × ℤ) (x : ℤ × ℤ) : ℤ := -n.2 * x.1 + n.1 * x.2

/-- The first vertex of `f` on the line `s = M` (junk if there is none). -/
noncomputable def firstHitN (n : ℤ × ℤ) (f : ℕ → ℤ × ℤ) (M : ℤ) : ℤ × ℤ :=
  f (sInf {k | nCoord n (f k) = M})

/-- End order of two rays going to `s = +∞`: the first hits of `f` on all sufficiently distant lines
`s = M` lie strictly below those of `g` in the tangential coordinate. -/
def EndBelow (n : ℤ × ℤ) (f g : ℕ → ℤ × ℤ) : Prop :=
  ∀ᶠ M in atTop, tCoord n (firstHitN n f M) < tCoord n (firstHitN n g M)

theorem mem_fwdHalfPlane_iff {n t x : ℤ × ℤ} :
    x ∈ fwdHalfPlane n t ↔ n.1 * t.1 + n.2 * t.2 ≤ nCoord n x := Iff.rfl

theorem nCoord_bdrySite_diag_gt {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n) (hd : n.1 ≠ 0 ∧ n.2 ≠ 0)
    (t : ℤ × ℤ) (i : ℤ) : n.1 * t.1 + n.2 * t.2 < nCoord n (bdrySite n t i) := by
  obtain ⟨-, h1, h2⟩ := hn
  obtain ⟨a, b⟩ := n
  obtain ⟨ha, hb⟩ := hd
  simp only [abs_le] at h1 h2
  simp only at ha hb
  have ha' : a = 1 ∨ a = -1 := by omega
  have hb' : b = 1 ∨ b = -1 := by omega
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp [bdrySite, tangent, nCoord] <;> ring_nf <;> omega

/-- The planar facts about the half-plane `fwdHalfPlane n t`: totality of the end order for rays with
disjoint tails, its dependence on tails only, and the crossing of a walk from a lower boundary site to
a ray with a walk from a higher site to a lower ray. -/
structure HalfPlanePlanar (n t : ℤ × ℤ) : Prop where
  total : ∀ f g : ℕ → ℤ × ℤ, (∀ k, grid.Adj (f k) (f (k + 1))) → (∀ k, grid.Adj (g k) (g (k + 1))) →
    Tendsto (fun k => nCoord n (f k)) atTop atTop → Tendsto (fun k => nCoord n (g k)) atTop atTop →
    (∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j → f i ≠ g j) → EndBelow n f g ∨ EndBelow n g f
  congr_left : ∀ f f' g : ℕ → ℤ × ℤ, (∀ k, grid.Adj (f k) (f (k + 1))) →
    Tendsto (fun k => nCoord n (f k)) atTop atTop → (∃ i j : ℕ, ∀ m, f (i + m) = f' (j + m)) →
    (EndBelow n f g ↔ EndBelow n f' g)
  congr_right : ∀ f g g' : ℕ → ℤ × ℤ, (∀ k, grid.Adj (g k) (g (k + 1))) →
    Tendsto (fun k => nCoord n (g k)) atTop atTop → (∃ i j : ℕ, ∀ m, g (i + m) = g' (j + m)) →
    (EndBelow n f g ↔ EndBelow n f g')
  cross : ∀ (i j : ℤ), i < j → ∀ (f g : ℕ → ℤ × ℤ) (l k : ℕ)
    (P : grid.Walk (bdrySite n t i) (f l)) (Q : grid.Walk (bdrySite n t j) (g k)),
    P.IsPath → Q.IsPath → Function.Injective f → Function.Injective g →
    ((n.1 ≠ 0 ∧ n.2 ≠ 0) → n.1 * t.1 + n.2 * t.2 < nCoord n (f l)) →
    ((n.1 ≠ 0 ∧ n.2 ≠ 0) → n.1 * t.1 + n.2 * t.2 < nCoord n (g k)) →
    (∀ m, grid.Adj (f m) (f (m + 1))) → (∀ m, grid.Adj (g m) (g (m + 1))) →
    Tendsto (fun m => nCoord n (f m)) atTop atTop → Tendsto (fun m => nCoord n (g m)) atTop atTop →
    (∀ v ∈ P.support, v ∈ fwdHalfPlane n t) → (∀ v ∈ Q.support, v ∈ fwdHalfPlane n t) →
    (∀ m, l ≤ m → f m ∈ fwdHalfPlane n t) → (∀ m, k ≤ m → g m ∈ fwdHalfPlane n t) →
    EndBelow n g f →
    ∃ v, (v ∈ P.support ∨ ∃ m, l ≤ m ∧ f m = v) ∧ (v ∈ Q.support ∨ ∃ m, k ≤ m ∧ g m = v)

end AhlbergHoffman.A2.PartD
