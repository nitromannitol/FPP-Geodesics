/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.AdditivityPath
public import AhlbergHoffman.A2.Shape.Radial

/-! # A measurable finite-geodesic test for wedge membership

The test has only countably many walk and vertex quantifiers. On the wedge domain it agrees
with the wedge. This avoids imposing any measurability assumption on the connected
components in the definition of the wedge.
-/

@[expose] public section

open Set MeasureTheory AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartC.Barrier

theorem measurable_turnDigit (g : Config → ℕ → ℤ × ℤ)
    (hg : ∀ i, Measurable fun ω => g ω i) (i : ℕ) :
    Measurable fun ω => turnDigit (g ω) i := by
  have hdir (i j : ℕ) : Measurable fun ω => dirIndex (g ω i - g ω j) :=
    (measurable_of_countable (fun p : (ℤ × ℤ) × (ℤ × ℤ) => dirIndex (p.1 - p.2))).comp
      ((hg i).prodMk (hg j))
  by_cases hi : i = 0
  · subst i
    exact hdir 1 0
  · have hsub := ((measurable_of_countable (fun p : Fin 4 × Fin 4 => p.1 - p.2 - 1)).comp
      ((hdir (i + 1) i).prodMk (hdir (i - 1) i)))
    simpa only [turnDigit, ite_eq_right hi, Function.comp_def] using hsub

theorem measurableSet_rayCode_lt (g h : Config → ℕ → ℤ × ℤ)
    (hg : ∀ i, Measurable fun ω => g ω i) (hh : ∀ i, Measurable fun ω => h ω i) :
    MeasurableSet {ω | rayCode (g ω) < rayCode (h ω)} := by
  have heq : {ω | rayCode (g ω) < rayCode (h ω)} =
      ⋃ i : ℕ, (⋂ j : ℕ, ⋂ (_ : j < i), {ω | turnDigit (g ω) j = turnDigit (h ω) j}) ∩
        {ω | turnDigit (g ω) i < turnDigit (h ω) i} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, rayCode_lt_iff]
  rw [heq]
  refine MeasurableSet.iUnion fun i => MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (measurable_turnDigit g hg j) (measurable_turnDigit h hh j)
  · exact measurableSet_lt (measurable_turnDigit g hg i) (measurable_turnDigit h hh i)

theorem measurableSet_treeSBtw (a b c : Config → ℕ → ℤ × ℤ)
    (ha : ∀ i, Measurable fun ω => a ω i) (hb : ∀ i, Measurable fun ω => b ω i)
    (hc : ∀ i, Measurable fun ω => c ω i) :
    MeasurableSet {ω | TreeSBtw (a ω) (b ω) (c ω)} := by
  exact ((measurableSet_rayCode_lt a b ha hb).inter (measurableSet_rayCode_lt b c hb hc)).union
    (((measurableSet_rayCode_lt b c hb hc).inter (measurableSet_rayCode_lt c a hc ha)).union
      ((measurableSet_rayCode_lt c a hc ha).inter (measurableSet_rayCode_lt a b ha hb)))

/-- The finite-geodesic test for membership between two rooted rays. -/
def wedgeByWalkEvent (a b : Config → ℕ → ℤ × ℤ) (v : ℤ × ℤ) : Set Config :=
  {ω | ∃ q : grid.Walk 0 v, IsGeodesic ω q ∧
    (v ∈ range (a ω) ∨ v ∈ range (b ω) ∨ TreeSBtw (a ω) (walkExtension q) (b ω))}

theorem measurableSet_wedgeByWalkEvent (a b : Config → ℕ → ℤ × ℤ)
    (ha : ∀ i, Measurable fun ω => a ω i) (hb : ∀ i, Measurable fun ω => b ω i)
    (v : ℤ × ℤ) : MeasurableSet (wedgeByWalkEvent a b v) := by
  have hmem (g : Config → ℕ → ℤ × ℤ) (hg : ∀ i, Measurable fun ω => g ω i) :
      MeasurableSet {ω | v ∈ range (g ω)} := by
    have heq : {ω | v ∈ range (g ω)} = ⋃ i : ℕ, {ω | g ω i = v} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, mem_range]
    rw [heq]
    exact MeasurableSet.iUnion fun i => measurableSet_eq_fun (hg i) measurable_const
  have hgeodesic (q : grid.Walk 0 v) : MeasurableSet {ω | IsGeodesic ω q} :=
    measurableSet_eq_fun (Shape.measurable_walkCost q) (Shape.measurable_passageTime 0 v)
  have heq : wedgeByWalkEvent a b v =
      ⋃ q : grid.Walk 0 v, {ω | IsGeodesic ω q} ∩
        ({ω | v ∈ range (a ω)} ∪ {ω | v ∈ range (b ω)} ∪
          {ω | TreeSBtw (a ω) (walkExtension q) (b ω)}) := by
    ext ω
    simp only [wedgeByWalkEvent, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_union, or_assoc]
  rw [heq]
  exact MeasurableSet.iUnion fun q => (hgeodesic q).inter
    (((hmem a ha).union (hmem b hb)).union
      (measurableSet_treeSBtw a (fun _ => walkExtension q) b ha
        (fun _ => measurable_const) hb))

/-- On the wedge domain, the measurable finite-geodesic event is exactly the wedge. -/
theorem mem_wedgeByWalkEvent_iff {ω : Config} (hω : IsMetricConfig ω)
    {a b : Config → ℕ → ℤ × ℤ} {E : ℕ → ℤ × ℤ}
    (ha : a ω ∈ rays ω 0) (hb : b ω ∈ rays ω 0) (hE : E ∈ rays ω 0)
    (hext : EndsCCW (b ω) E (a ω)) (v : ℤ × ℤ) :
    ω ∈ wedgeByWalkEvent a b v ↔ v ∈ wedge (a ω) (b ω) E hω ha hb hE (Or.inr hext) := by
  rw [mem_wedge_iff_of_endsCCW hω ha hb hE hext]
  by_cases hva : v ∈ range (a ω)
  · constructor
    · exact fun _ => Or.inl hva
    · intro _
      obtain ⟨q, hq, -⟩ := hω.2.2 0 v
      exact ⟨q, hq, Or.inl hva⟩
  by_cases hvb : v ∈ range (b ω)
  · constructor
    · exact fun _ => Or.inr (Or.inl hvb)
    · intro _
      obtain ⟨q, hq, -⟩ := hω.2.2 0 v
      exact ⟨q, hq, Or.inr (Or.inl hvb)⟩
  have hnot : v ∉ range (a ω) ∪ range (b ω) := by
    simpa only [mem_union, not_or] using And.intro hva hvb
  constructor
  · rintro ⟨q, hq, hmem⟩
    rcases hmem with ha | hb | htree
    · exact False.elim (hva ha)
    · exact False.elim (hvb hb)
    · exact Or.inr (Or.inr ((treeSBtw_iff_isRightOf_walkExtension hω ha hb
        hext.left_ne_right.symm q hq hnot).mp htree))
  · intro hmem
    have hright := hmem.resolve_left hva |>.resolve_left hvb
    obtain ⟨q, hq, -⟩ := hω.2.2 0 v
    exact ⟨q, hq, Or.inr (Or.inr ((treeSBtw_iff_isRightOf_walkExtension hω ha hb
      hext.left_ne_right.symm q hq hnot).mpr hright))⟩

end AhlbergHoffman.A2.PartC.Barrier
