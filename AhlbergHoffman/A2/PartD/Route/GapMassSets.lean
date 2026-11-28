/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.GapMassEnds
public import AhlbergHoffman.A2.PartB.IdealAux.SectorOrder

/-!
# Cut-order sets at one root

For rays `E, L, U` from one root with ends in counterclockwise order, `{g ≺ U} = {g ⪯ L} ⊔ {L, g, U}` in the cut
order at `end(E)`, and `{g ≺ U}` is the complement of `{g ⪰ U}`, which is a cut order set for the cut at `U`.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2.PartD

private theorem gapMassSets_ne {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {a b : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) (h : ¬ Coalesce a b) : a ≠ b :=
  fun e => h ((PartB.Ideal.coalesce_iff_eq_of_mem_rays hω ha hb).2 e)

theorem gapMassSets_rz {ω : Config} {v : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (h : g ∈ rays ω v) :
    g ∈ rays ω (g 0) := by
  have := h.1
  rw [this]
  exact h

/-- Totality of the cut order at one root on pairwise distinct rays. -/
theorem gapMassSets_tri {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ} {E a b : ℕ → ℤ × ℤ}
    (hE : E ∈ rays ω x) (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) (haE : a ≠ E) (hbE : b ≠ E)
    (hab : a ≠ b) : EndsCCW E a b ∨ EndsCCW E b a :=
  PartA.endsCCW_or_endsCCW hω (gapMassSets_rz hE) (gapMassSets_rz ha) (gapMassSets_rz hb)
    (fun h => haE ((PartB.Ideal.coalesce_iff_eq_of_mem_rays hω hE ha).1 h).symm)
    (fun h => hab ((PartB.Ideal.coalesce_iff_eq_of_mem_rays hω ha hb).1 h))
    (fun h => hbE ((PartB.Ideal.coalesce_iff_eq_of_mem_rays hω hE hb).1 h).symm)

private theorem gapMassSets_cut_right {E L U g : ℕ → ℤ × ℤ} (h1 : EndsCCW E L U)
    (h2 : EndsCCW L g U) : EndsCCW E g U :=
  (PartB.Transfer.endsCCW_trans_at_cut (E := L) h2 h1.rotate).rotate.rotate

/-- `{g ≺ U} = {g ⪯ L} ⊔ {L, g, U}`, membership form. -/
theorem gapMassSets_lt_iff {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ} {E L U g : ℕ → ℤ × ℤ}
    (hE : E ∈ rays ω x) (hL : L ∈ rays ω x) (hU : U ∈ rays ω x) (hg : g ∈ rays ω x)
    (hELU : EndsCCW E L U) :
    EndsLT E g U ↔ EndsLE E g L ∨ EndsCCW L g U := by
  have co := fun {a b : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) =>
    PartB.Ideal.coalesce_iff_eq_of_mem_rays hω ha hb
  have hEL : L ≠ E := gapMassSets_ne hω hL hE
    (fun h => gapMassEnds_ne12 hω (gapMassSets_rz hE) (gapMassSets_rz hL) hELU
      (PartA.coalesce_symmetric h))
  have hUE : U ≠ E := gapMassSets_ne hω hU hE
    (fun h => gapMassEnds_ne13 hω (gapMassSets_rz hE) (gapMassSets_rz hU) hELU
      (PartA.coalesce_symmetric h))
  have hLU : L ≠ U := gapMassSets_ne hω hL hU
    (gapMassEnds_ne23 hω (gapMassSets_rz hL) (gapMassSets_rz hU) hELU)
  unfold EndsLT EndsLE
  simp only [co hg hE, co hg hL, co hU hE]
  constructor
  · rintro (⟨rfl, _⟩ | h)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · by_cases hgL : g = L
      · exact Or.inl (Or.inl hgL)
      have hgE : g ≠ E := gapMassSets_ne hω hg hE
        (fun h' => gapMassEnds_ne12 hω (gapMassSets_rz hE) (gapMassSets_rz hg) h
          (PartA.coalesce_symmetric h'))
      rcases gapMassSets_tri hω hE hg hL hgE hEL hgL with h' | h'
      · exact Or.inl (Or.inr (Or.inr h'))
      · exact Or.inr (PartB.Transfer.endsCCW_trans_at_cut h' h)
  · rintro ((h | h | h) | h)
    · subst h
      exact Or.inr hELU
    · subst h
      exact Or.inl ⟨rfl, hUE⟩
    · exact Or.inr (PartA.endsCCW_trans h hELU)
    · exact Or.inr (gapMassSets_cut_right hELU h)

/-- `{g ⪯ L}` and `{L, g, U}` are disjoint. -/
theorem gapMassSets_le_ccw_false {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ} {E L U g : ℕ → ℤ × ℤ}
    (hE : E ∈ rays ω x) (hL : L ∈ rays ω x) (hg : g ∈ rays ω x)
    (hELU : EndsCCW E L U) (h1 : EndsLE E g L) (h2 : EndsCCW L g U) : False := by
  rcases h1 with h | h | h
  · exact gapMassEnds_ne12 hω (gapMassSets_rz hL) (gapMassSets_rz hg) h2
      (PartA.coalesce_symmetric h)
  · have := (gapMassEnds_congr2 hω (gapMassSets_rz hg) (gapMassSets_rz hE) h).1 h2
    exact hELU.rotate.not_swap this
  · exact hELU.rotate.not_swap (PartA.endsCCW_trans h.rotate.rotate h2)

/-- `{g ≺ U}` is the complement of `{g ⪰ U}`, the latter a cut order set at `U` (membership form). -/
theorem gapMassSets_lt_iff_compl {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ} {E U g : ℕ → ℤ × ℤ}
    (hE : E ∈ rays ω x) (hU : U ∈ rays ω x) (hg : g ∈ rays ω x) (hUE : U ≠ E) :
    EndsLT E g U ↔ ¬ (EndsLE U g E ∧ ¬ EndsLE E g E) := by
  have co := fun {a b : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) =>
    PartB.Ideal.coalesce_iff_eq_of_mem_rays hω ha hb
  have hEE : EndsLE E g E ↔ g = E := by
    unfold EndsLE
    constructor
    · rintro (h | h | h)
      · exact (co hg hE).1 h
      · exact (co hg hE).1 h
      · exact absurd h (gapMassEnds_not_left_right _ _)
    · rintro rfl
      exact Or.inl ⟨0, 0, fun _ => rfl⟩
  unfold EndsLT
  rw [hEE]
  unfold EndsLE
  simp only [co hg hU, co hg hE, co hU hE]
  by_cases hgE : g = E
  · subst hgE
    simp [hUE]
  have hnE : ¬ EndsCCW E g E := gapMassEnds_not_left_right _ _
  simp only [hgE, hUE, false_and, false_or, not_and, not_not, not_or, imp_false]
  constructor
  · intro h
    exact ⟨gapMassSets_ne hω hg hU (gapMassEnds_ne23 hω (gapMassSets_rz hg) (gapMassSets_rz hU) h),
      fun h' => h.not_swap h'.rotate.rotate⟩
  · rintro ⟨hgU, hn⟩
    rcases gapMassSets_tri hω hE hg hU hgE hUE hgU with h | h
    · exact h
    · exact absurd h.rotate hn

end AhlbergHoffman.A2.PartD
