/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.LabelAuxOrder

/-!
# Uniqueness of the label of a retained end

Two different labels have an empty skeleton arc on at least one side. Density
makes that arc a gap. Its endpoints are skeleton slopes, and the two label
comparisons put the ray strictly inside the excluded interval.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartA

theorem isGap_of_skeleton_arc_empty {D Q : Set (Plane →L[ℝ] ℝ)}
    (hdense : D ⊆ closure Q) {a b : Plane →L[ℝ] ℝ}
    (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b)
    (hempty : ¬ ∃ q ∈ Q, SlopeCCW a q b) : IsGap D a b := by
  refine ⟨ha, hb, hab, ?_⟩
  intro r hr ho
  exact hempty (exists_mem_skeleton_arc hdense hr ho)

theorem isGap_or_isGap_of_two_labels {D Q : Set (Plane →L[ℝ] ℝ)}
    {G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {ω : Config} {g : ℕ → ℤ × ℤ} {a b : Plane →L[ℝ] ℝ}
    (hdense : D ⊆ closure Q) (ha : IsLabel D Q G ω g a)
    (hb : IsLabel D Q G ω g b) (hab : a ≠ b) : IsGap D a b ∨ IsGap D b a := by
  by_cases hq : ∃ q ∈ Q, SlopeCCW a q b
  · by_cases hp : ∃ p ∈ Q, SlopeCCW b p a
    · obtain ⟨q, hqQ, haqb⟩ := hq
      obtain ⟨p, hpQ, hbpa⟩ := hp
      have hpaq : SlopeCCW p a q :=
        (slopeCCW_trans haqb hbpa.rotate.rotate).rotate.rotate
      have hqbp : SlopeCCW q b p :=
        (slopeCCW_trans hbpa haqb.rotate.rotate).rotate.rotate
      have h₁ := ha.2 p hpQ q hqQ hpaq
      have h₂ := hb.2 q hqQ p hpQ hqbp
      exact (h₁.not_swap h₂.rotate.rotate).elim
    · exact Or.inr (isGap_of_skeleton_arc_empty hdense hb.1 ha.1 hab.symm hp)
  · exact Or.inl (isGap_of_skeleton_arc_empty hdense ha.1 hb.1 hab hq)

theorem not_two_labels_of_gap {μ : PlaneNorm} {D Q : Set (Plane →L[ℝ] ℝ)}
    (hD : ∀ r ∈ D, IsSupporting μ r) (hQ : IsLabelSkeleton D Q)
    {G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {ω : Config} {g : ℕ → ℤ × ℤ} (hret : IsRetained D G ω g)
    {a b : Plane →L[ℝ] ℝ} (ha : IsLabel D Q G ω g a)
    (hb : IsLabel D Q G ω g b) (hgap : IsGap D a b) : False := by
  obtain ⟨haQ, hbQ⟩ := hQ.2.2.2.1 a b hgap
  have hne : ∀ r ∈ D, r ≠ 0 := by
    intro r hr he
    have hz := slopeNormal_ne_zero_of_supporting (hD r hr)
    apply hz
    rw [he]
    apply Complex.ext <;> simp [slopeNormal]
  obtain ⟨q, hqQ, hqa, hqb⟩ := exists_mem_skeleton_ne_pair hQ hne a b
  have hqD : q ∈ D := hQ.1 hqQ
  have hbaq : SlopeCCW b q a := by
    rcases slopeCCW_or_slopeCCW_of_supporting (hD a ha.1) (hD q hqD) (hD b hb.1)
      hqa.symm hqb hgap.2.2.1 with ho | ho
    · exact (hgap.2.2.2 q hqD ho).elim
    · exact ho.rotate
  have hqgb : EndsCCW (G q ω (g 0)) g (G b ω (g 0)) :=
    ha.2 q hqQ b hbQ hbaq.rotate
  have hagq : EndsCCW (G a ω (g 0)) g (G q ω (g 0)) :=
    hb.2 a haQ q hqQ hbaq.rotate.rotate
  exact hret a b hgap (endsCCW_trans hqgb.rotate hagq.rotate).rotate.rotate

theorem isLabel_unique_of_retained {μ : PlaneNorm} {D Q : Set (Plane →L[ℝ] ℝ)}
    (hD : ∀ r ∈ D, IsSupporting μ r) (hQ : IsLabelSkeleton D Q)
    {G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {ω : Config} {g : ℕ → ℤ × ℤ} (hret : IsRetained D G ω g)
    {a b : Plane →L[ℝ] ℝ} (ha : IsLabel D Q G ω g a)
    (hb : IsLabel D Q G ω g b) : a = b := by
  by_contra hab
  rcases isGap_or_isGap_of_two_labels hQ.2.2.1 ha hb hab with hgap | hgap
  · exact not_two_labels_of_gap hD hQ hret ha hb hgap
  · exact not_two_labels_of_gap hD hQ hret hb ha hgap

end AhlbergHoffman.A2.PartA
