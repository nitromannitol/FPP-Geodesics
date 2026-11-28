/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.GapCountAux
public import AhlbergHoffman.A2.PartA.CyclicOrderAux
public import AhlbergHoffman.A2.PartA.LabelAuxOrder

/-!
# Gap corners, cyclic order: an open arc avoiding two points lies in one arc between them

If an open arc `(α, β)` contains `ρ, ρ'` and misses `ε₁, ε₂` while `ρ` lies in the arc from `ε₁` to
`ε₂`, then so does `ρ'`.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartA

theorem cy_arc_aux1 {α ρ ρ' β ε1 ε2 : ℝ} (h1 : α < ρ ∧ ρ < β)
    (h2 : cyclicAngle α ρ' β) (h3 : cyclicAngle ε1 ρ ε2)
    (i1 : α < ε1 → β ≤ ε1) (j1 : α < ε2 → β ≤ ε2) :
    cyclicAngle ε1 ρ' ε2 := by
  have e1 : ε1 ≤ α ∨ β ≤ ε1 := (lt_or_ge α ε1).symm.imp_right i1
  have e2 : ε2 ≤ α ∨ β ≤ ε2 := (lt_or_ge α ε2).symm.imp_right j1
  unfold cyclicAngle at *
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;>
  rcases h2 with h2|h2|h2 <;> (try (exfalso; linarith)) <;>
  rcases h3 with h3|h3|h3 <;>
  first
  | (exfalso; linarith)
  | (left; constructor <;> linarith)
  | (right; left; constructor <;> linarith)
  | (right; right; constructor <;> linarith)

theorem cy_arc_aux2 {α ρ ρ' β ε1 ε2 : ℝ} (h1 : ρ < β ∧ β < α)
    (h2 : cyclicAngle α ρ' β) (h3 : cyclicAngle ε1 ρ ε2)
    (i2 : ε1 < β → α ≤ β) (i3 : β < α → ε1 ≤ α)
    (j2 : ε2 < β → α ≤ β) (j3 : β < α → ε2 ≤ α) :
    cyclicAngle ε1 ρ' ε2 := by
  have e1 : β ≤ ε1 ∧ ε1 ≤ α := ⟨le_of_not_gt fun h => absurd (i2 h) (not_le.mpr h1.2), i3 h1.2⟩
  have e2 : β ≤ ε2 ∧ ε2 ≤ α := ⟨le_of_not_gt fun h => absurd (j2 h) (not_le.mpr h1.2), j3 h1.2⟩
  unfold cyclicAngle at *
  rcases h2 with h2|h2|h2 <;> (try (exfalso; linarith)) <;>
  rcases h3 with h3|h3|h3 <;>
  first
  | (exfalso; linarith)
  | (left; constructor <;> linarith)
  | (right; left; constructor <;> linarith)
  | (right; right; constructor <;> linarith)

theorem cy_arc_aux3 {α ρ ρ' β ε1 ε2 : ℝ} (h1 : β < α ∧ α < ρ)
    (h2 : cyclicAngle α ρ' β) (h3 : cyclicAngle ε1 ρ ε2)
    (i2 : ε1 < β → α ≤ β) (i3 : β < α → ε1 ≤ α)
    (j2 : ε2 < β → α ≤ β) (j3 : β < α → ε2 ≤ α) :
    cyclicAngle ε1 ρ' ε2 := by
  have e1 : β ≤ ε1 ∧ ε1 ≤ α := ⟨le_of_not_gt fun h => absurd (i2 h) (not_le.mpr h1.1), i3 h1.1⟩
  have e2 : β ≤ ε2 ∧ ε2 ≤ α := ⟨le_of_not_gt fun h => absurd (j2 h) (not_le.mpr h1.1), j3 h1.1⟩
  unfold cyclicAngle at *
  rcases h2 with h2|h2|h2 <;> (try (exfalso; linarith)) <;>
  rcases h3 with h3|h3|h3 <;>
  first
  | (exfalso; linarith)
  | (left; constructor <;> linarith)
  | (right; left; constructor <;> linarith)
  | (right; right; constructor <;> linarith)

theorem cyclicAngle_arc {α ρ ρ' β ε₁ ε₂ : ℝ} (h1 : cyclicAngle α ρ β)
    (h2 : cyclicAngle α ρ' β) (h3 : cyclicAngle ε₁ ρ ε₂)
    (h4 : ¬ cyclicAngle α ε₁ β) (h5 : ¬ cyclicAngle α ε₂ β) : cyclicAngle ε₁ ρ' ε₂ := by
  have hn : ∀ ε : ℝ, ¬ cyclicAngle α ε β →
      (α < ε → β ≤ ε) ∧ (ε < β → α ≤ β) ∧ (β < α → ε ≤ α) := by
    intro ε h
    unfold cyclicAngle at h
    push Not at h
    exact h
  obtain ⟨i1, i2, i3⟩ := hn _ h4
  obtain ⟨j1, j2, j3⟩ := hn _ h5
  rcases h1 with h1 | h1 | h1
  · exact cy_arc_aux1 h1 h2 h3 i1 j1
  · exact cy_arc_aux2 h1 h2 h3 i2 i3 j2 j3
  · exact cy_arc_aux3 h1 h2 h3 i2 i3 j2 j3

theorem slopeCCW_arc {a b e₁ e₂ r r' : Plane →L[ℝ] ℝ} (h1 : SlopeCCW a r b)
    (h2 : SlopeCCW a r' b) (h3 : SlopeCCW e₁ r e₂) (h4 : ¬ SlopeCCW a e₁ b)
    (h5 : ¬ SlopeCCW a e₂ b) : SlopeCCW e₁ r' e₂ := by
  have hne : ∀ s t u : Plane →L[ℝ] ℝ, SlopeCCW s t u → slopeNormal s ≠ 0 ∧ slopeNormal t ≠ 0 ∧
      slopeNormal u ≠ 0 := fun s t u h => ⟨h.1, h.2.1, h.2.2.1⟩
  have key := cyclicAngle_arc (α := (slopeNormal a).arg) (ρ := (slopeNormal r).arg)
    (ρ' := (slopeNormal r').arg) (β := (slopeNormal b).arg) (ε₁ := (slopeNormal e₁).arg)
    (ε₂ := (slopeNormal e₂).arg) h1.2.2.2 h2.2.2.2 h3.2.2.2
    (fun h => h4 ⟨(hne _ _ _ h1).1, (hne _ _ _ h3).1, (hne _ _ _ h1).2.2, h⟩)
    (fun h => h5 ⟨(hne _ _ _ h1).1, (hne _ _ _ h3).2.2, (hne _ _ _ h1).2.2, h⟩)
  exact ⟨(hne _ _ _ h3).1, (hne _ _ _ h2).2.1, (hne _ _ _ h3).2.2, key⟩

end AhlbergHoffman.A2.PartA
