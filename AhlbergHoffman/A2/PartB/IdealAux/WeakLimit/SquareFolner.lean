/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.Laws

/-!
# Boundary bounds for translated centered squares

The symmetric difference of a fixed translate of a centered square with the original square is
contained in the two square boundary strips obtained by expanding and shrinking the radius.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Ideal

/-- Coordinate form of membership in a centered square. -/
theorem mem_weakSquare_iff (n : ℕ) (x : WeakVertex) :
    x ∈ weakSquare n ↔ -(n : ℤ) ≤ x.1 ∧ x.1 ≤ n ∧ -(n : ℤ) ≤ x.2 ∧ x.2 ≤ n := by
  simp [weakSquare, Finset.mem_product, Finset.mem_Icc, and_assoc]

/-- Translate a centered square by a fixed lattice vector. -/
def translatedWeakSquare (z : WeakVertex) (n : ℕ) : Finset WeakVertex :=
  (weakSquare n).map (Equiv.addRight z).toEmbedding

theorem weakSquare_mono {m n : ℕ} (hmn : m ≤ n) : weakSquare m ⊆ weakSquare n := by
  intro x hx
  rw [mem_weakSquare_iff] at hx ⊢
  rcases hx with ⟨h₁, h₂, h₃, h₄⟩
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem translatedWeakSquare_subset_expanded {z : WeakVertex} {n k : ℕ}
    (hz₁ : -(k : ℤ) ≤ z.1) (hz₂ : z.1 ≤ k)
    (hz₃ : -(k : ℤ) ≤ z.2) (hz₄ : z.2 ≤ k) :
    translatedWeakSquare z n ⊆ weakSquare (n + k) := by
  intro x hx
  rw [translatedWeakSquare, Finset.mem_map] at hx
  obtain ⟨u, hu, hux⟩ := hx
  change u + z = x at hux
  cases hux
  rw [mem_weakSquare_iff] at hu ⊢
  rcases hu with ⟨h₁, h₂, h₃, h₄⟩
  simp only [Prod.fst_add, Prod.snd_add, Int.natCast_add]
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem weakSquare_shrunk_subset_translated {z : WeakVertex} {n k : ℕ} (hkn : k ≤ n)
    (hz₁ : -(k : ℤ) ≤ z.1) (hz₂ : z.1 ≤ k)
    (hz₃ : -(k : ℤ) ≤ z.2) (hz₄ : z.2 ≤ k) :
    weakSquare (n - k) ⊆ translatedWeakSquare z n := by
  intro x hx
  rw [translatedWeakSquare, Finset.mem_map]
  refine ⟨x - z, ?_, ?_⟩
  · rw [mem_weakSquare_iff] at hx ⊢
    rcases hx with ⟨h₁, h₂, h₃, h₄⟩
    simp only [Prod.fst_sub, Prod.snd_sub]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · change (x - z) + z = x
    exact sub_add_cancel x z

theorem translatedWeakSquare_sdiff_subset {z : WeakVertex} {n k : ℕ} (hkn : k ≤ n)
    (hz₁ : -(k : ℤ) ≤ z.1) (hz₂ : z.1 ≤ k)
    (hz₃ : -(k : ℤ) ≤ z.2) (hz₄ : z.2 ≤ k) :
    translatedWeakSquare z n \ weakSquare n ⊆ weakSquare (n + k) \ weakSquare n ∧
      weakSquare n \ translatedWeakSquare z n ⊆ weakSquare n \ weakSquare (n - k) := by
  constructor
  · intro x hx
    simp only [Finset.mem_sdiff] at hx ⊢
    exact ⟨translatedWeakSquare_subset_expanded hz₁ hz₂ hz₃ hz₄ hx.1, hx.2⟩
  · intro x hx
    simp only [Finset.mem_sdiff] at hx ⊢
    refine ⟨hx.1, ?_⟩
    intro hinner
    exact hx.2 (weakSquare_shrunk_subset_translated hkn hz₁ hz₂ hz₃ hz₄ hinner)

theorem card_translatedWeakSquare_sdiff_le {z : WeakVertex} {n k : ℕ}
    (hkn : k ≤ n) (hz₁ : -(k : ℤ) ≤ z.1) (hz₂ : z.1 ≤ k)
    (hz₃ : -(k : ℤ) ≤ z.2) (hz₄ : z.2 ≤ k) :
    (translatedWeakSquare z n \ weakSquare n).card ≤
        (weakSquare (n + k)).card - (weakSquare n).card ∧
      (weakSquare n \ translatedWeakSquare z n).card ≤
        (weakSquare n).card - (weakSquare (n - k)).card := by
  have hmono₁ : weakSquare n ⊆ weakSquare (n + k) := weakSquare_mono (Nat.le_add_right n k)
  have hmono₂ : weakSquare (n - k) ⊆ weakSquare n := weakSquare_mono (Nat.sub_le n k)
  obtain ⟨h₁, h₂⟩ := translatedWeakSquare_sdiff_subset hkn hz₁ hz₂ hz₃ hz₄
  constructor
  · exact (Finset.card_le_card h₁).trans (by rw [Finset.card_sdiff_of_subset hmono₁])
  · exact (Finset.card_le_card h₂).trans (by rw [Finset.card_sdiff_of_subset hmono₂])

end AhlbergHoffman.A2.PartB.Ideal
