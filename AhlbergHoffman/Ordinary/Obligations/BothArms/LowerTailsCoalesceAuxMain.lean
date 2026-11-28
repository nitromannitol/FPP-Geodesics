/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.ExistsGetVertEqOfForallIsGeodesicMemEdges

/-!
# Helpers: the prescribed rays of two starts coalesce

Source: Part I, Section 11 (the two tails coalesce by §9), with Part I, Section 9 (at a
compulsory common edge the paths from different starts have the same orientation, uniqueness gives the same suffix).

Given the family `G` of stabilized prefixes on `toContact K`, the compulsory-common-edge test for `X = {y₁, y₂}` and
`Q = ∅` produces a common edge on all late geodesics from `y₁` and `y₂`; the common-suffix statement of Section 9
applied along the nonempty tail `T` of terminals, together with prefix stabilization at the depths `m + k` and
`n + k`, gives `G y₁ (m + k) = G y₂ (n + k)` for all `k`.
-/

@[expose] public section

open Filter Topology

namespace AhlbergHoffman.Ordinary.LowerTailsCoalesceAux

/-- The prescribed rays `G y₁`, `G y₂` of two starts have a common tail. -/
theorem exists_family_tail_eq (ω' : Config) (K : Set Plane) [(toContact K).NeBot]
    (hpos : ∀ e : Edge, 0 < ω' e) (huniq : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω' p)
    (hcomp : ∀ X Q : Finset (ℤ × ℤ), ∃ e : Edge, (∀ y ∈ Q, y ∉ (e : Sym2 (ℤ × ℤ))) ∧
      ∀ᶠ z in toContact K, ∀ b ∈ X, ∀ w : grid.Walk b z, IsGeodesic ω' w → (e : Sym2 (ℤ × ℤ)) ∈ w.edges)
    (G : ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ (x : ℤ × ℤ) (i : ℕ), ∀ᶠ z in toContact K, ∀ p : grid.Walk x z, IsGeodesic ω' p →
      ∀ j : ℕ, j ≤ i → p.getVert j = G x j)
    (y₁ y₂ : ℤ × ℤ) : ∃ m n : ℕ, ∀ k : ℕ, G y₁ (m + k) = G y₂ (n + k) := by
  obtain ⟨e, -, hev⟩ := hcomp {y₁, y₂} ∅
  obtain ⟨z₀, hz₀⟩ := hev.exists
  obtain ⟨m, n, hmn⟩ := exists_getVert_eq_of_forall_isGeodesic_mem_edges ω' hpos huniq y₁ y₂ e
    {z | ∀ b ∈ ({y₁, y₂} : Finset (ℤ × ℤ)), ∀ w : grid.Walk b z, IsGeodesic ω' w →
      (e : Sym2 (ℤ × ℤ)) ∈ w.edges}
    ⟨z₀, hz₀⟩ (fun z hz p hp => hz y₁ (by simp) p hp) (fun z hz q hq => hz y₂ (by simp) q hq)
  refine ⟨m, n, fun k => ?_⟩
  obtain ⟨z, hzT, hz1, hz2⟩ := (hev.and ((hG y₁ (m + k)).and (hG y₂ (n + k)))).exists
  obtain ⟨p, hp, -⟩ := huniq y₁ z
  obtain ⟨q, hq, -⟩ := huniq y₂ z
  have h := hmn z hzT p q hp hq k
  rwa [hz1 p hp (m + k) le_rfl, hz2 q hq (n + k) le_rfl] at h

end AhlbergHoffman.Ordinary.LowerTailsCoalesceAux
