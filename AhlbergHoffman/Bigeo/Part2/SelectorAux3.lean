/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.SelectorAux2
public import AhlbergHoffman.Bigeo.Part2.SelectorAux

/-!
# Selector helpers 3: weak chart betweenness (topic `Selector`, P2-13)

`WBtw J a g b`: `g = a`, `g = b` or `ChartBtw J a g b`; for distinct `a, b` it is `WCyc` of the digit sequences of
the codes of `chartT ∘ a, chartT ∘ g, chartT ∘ b`.
-/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem wcyc_iff_aux {α : Type*} [LinearOrder α] {x y z : α} (hxz : x ≠ z) :
    ((x ≤ y ∧ y ≤ z) ∨ (y ≤ z ∧ z ≤ x) ∨ (z ≤ x ∧ x ≤ y)) ↔ (y = x ∨ y = z ∨ Planar.Cyc x y z) := by
  unfold Planar.Cyc
  constructor
  · rintro (⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩)
    · by_cases hyx : x = y
      · exact Or.inl hyx.symm
      · by_cases hyz : y = z
        · exact Or.inr (Or.inl hyz)
        · exact Or.inr (Or.inr (Or.inl ⟨lt_of_le_of_ne a hyx, lt_of_le_of_ne b hyz⟩))
    · by_cases hyz : y = z
      · exact Or.inr (Or.inl hyz)
      · by_cases hzx : z = x
        · exact absurd hzx.symm hxz
        · by_cases hyx : y = x
          · exact Or.inl hyx
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨lt_of_le_of_ne a hyz, lt_of_le_of_ne b hzx⟩)))
    · by_cases hzx : z = x
      · exact absurd hzx.symm hxz
      · by_cases hxy : x = y
        · exact Or.inl hxy.symm
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨lt_of_le_of_ne a hzx, lt_of_le_of_ne b hxy⟩)))
  · rintro (rfl | rfl | h)
    · rcases le_total y z with h | h
      · exact Or.inl ⟨le_rfl, h⟩
      · exact Or.inr (Or.inr ⟨h, le_rfl⟩)
    · rcases le_total x y with h | h
      · exact Or.inl ⟨h, le_rfl⟩
      · exact Or.inr (Or.inl ⟨le_rfl, h⟩)
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.le, h2.le⟩
      · exact Or.inr (Or.inl ⟨h1.le, h2.le⟩)
      · exact Or.inr (Or.inr ⟨h1.le, h2.le⟩)

/-- Weak chart betweenness. -/
def WBtw (J : Chart μ D₀) (a g b : ℕ → ℤ × ℤ) : Prop := g = a ∨ g = b ∨ ChartBtw J a g b

theorem wBtw_iff_wCyc (J : Chart μ D₀) {a g b : ℕ → ℤ × ℤ}
    (ha : Planar.IsRay Planar.squareLattice a) (hg : Planar.IsRay Planar.squareLattice g)
    (hb : Planar.IsRay Planar.squareLattice b) (hg0 : g 0 = a 0) (hb0 : b 0 = a 0) (hab : a ≠ b) :
    WBtw J a g b ↔ WCyc (Planar.turnDigit (chartT J ∘ a)) (Planar.turnDigit (chartT J ∘ g))
      (Planar.turnDigit (chartT J ∘ b)) := by
  have inj := chartT_injective J
  have ra := chartT_isRay J ha
  have rg := chartT_isRay J hg
  have rb := chartT_isRay J hb
  have hcode : ∀ {u v : ℕ → ℤ × ℤ}, Planar.IsRay Planar.squareLattice u →
      Planar.IsRay Planar.squareLattice v → u 0 = v 0 →
      (Planar.rayCode (chartT J ∘ u) = Planar.rayCode (chartT J ∘ v) ↔ u = v) := by
    intro u v hu hv h0
    constructor
    · intro hc
      have := Planar.eq_of_rayCode_eq (chartT_isRay J hu).adj (chartT_isRay J hv).adj
        (by simp [h0]) hc
      funext n
      exact inj (congrFun this n)
    · rintro rfl; rfl
  have hxz : Planar.rayCode (chartT J ∘ a) ≠ Planar.rayCode (chartT J ∘ b) := fun h =>
    hab ((hcode ha hb hb0.symm).1 h)
  have e1 := wcyc_iff_aux (y := Planar.rayCode (chartT J ∘ g)) hxz
  unfold WBtw WCyc
  change _ ↔ _ at e1
  have e2 := hcode hg ha hg0
  have e3 := hcode hg hb (hg0.trans hb0.symm)
  unfold ChartBtw
  rw [← e2, ← e3]
  rw [Planar.treeSBtw_iff_cyc]
  exact e1.symm

end AhlbergHoffman.Bigeo.Part2
