/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.RowLineAux.Velocity.State

/-! # The two oriented parametrizations at an occupied vertex -/

@[expose] public section

open MeasureTheory Set Classical

namespace AhlbergHoffman.A2.PartC.RowVelocity

theorem exists_measurable_index :
    ∃ I : LineState × (ℤ × ℤ) → ℤ, Measurable I ∧
      ∀ s x, x ∈ range (selectedLine s) → selectedLine s (I (s, x)) = x := by
  have hm (i : ℤ) : MeasurableSet {p : LineState × (ℤ × ℤ) | selectedLine p.1 i = p.2} :=
    measurableSet_eq_fun (((measurable_pi_apply i).comp measurable_selectedLine).comp measurable_fst)
      measurable_snd
  have hr : MeasurableSet {p : LineState × (ℤ × ℤ) | p.2 ∈ range (selectedLine p.1)} := by
    simp only [mem_range, ofPred_exists]
    exact MeasurableSet.iUnion hm
  obtain ⟨I, hI, hspec⟩ := Packing.exists_measurable_choice
    (fun p : LineState × (ℤ × ℤ) => fun i : ℤ =>
      selectedLine p.1 i = p.2 ∨ p.2 ∉ range (selectedLine p.1))
    (fun i => (hm i).union hr.compl) (fun p => by
      by_cases hp : p.2 ∈ range (selectedLine p.1)
      · obtain ⟨i, hi⟩ := hp
        exact ⟨i, Or.inl hi⟩
      · exact ⟨0, Or.inr hp⟩)
  exact ⟨I, hI, fun s x hx => (hspec (s, x)).resolve_right (not_not.2 hx)⟩

noncomputable def lineIndex : LineState × (ℤ × ℤ) → ℤ :=
  Classical.choose exists_measurable_index

theorem measurable_lineIndex : Measurable lineIndex := (Classical.choose_spec exists_measurable_index).1

theorem lineIndex_spec {s : LineState} (hs : s ∈ singleLineStates)
    {x : ℤ × ℤ} (hx : x ∈ occupied s) : selectedLine s (lineIndex (s, x)) = x :=
  (Classical.choose_spec exists_measurable_index).2 s x
    ((selectedLine_on_single hs).2.2.2.symm ▸ hx)

noncomputable def lineAt (s : LineState) (x : ℤ × ℤ) (b : Bool) (i : ℤ) : ℤ × ℤ :=
  if b then selectedLine s (lineIndex (s, x) + i) else selectedLine s (lineIndex (s, x) - i)

theorem measurable_selectedLine_eval :
    Measurable (fun p : LineState × ℤ => selectedLine p.1 p.2) :=
  measurable_from_prod_countable_left fun i => (measurable_pi_apply i).comp measurable_selectedLine

theorem measurable_lineAt :
    Measurable (fun p : LineState × (ℤ × ℤ) × Bool => lineAt p.1 p.2.1 p.2.2) := by
  refine Measurable.of_eval fun i => ?_
  have hI : Measurable (fun p : LineState × (ℤ × ℤ) × Bool => lineIndex (p.1, p.2.1)) :=
    measurable_lineIndex.comp (measurable_fst.prodMk measurable_snd.fst)
  exact Measurable.ite (measurable_snd.snd (measurableSet_singleton true))
    (measurable_selectedLine_eval.comp (measurable_fst.prodMk (hI.add_const i)))
    (measurable_selectedLine_eval.comp (measurable_fst.prodMk (hI.sub_const i)))

theorem lineAt_zero {s : LineState} (hs : s ∈ singleLineStates)
    {x : ℤ × ℤ} (hx : x ∈ occupied s) (b : Bool) : lineAt s x b 0 = x := by
  cases b <;> simpa only [lineAt, Bool.false_eq_true, ite_false, ite_true, add_zero, sub_zero]
    using lineIndex_spec hs hx

theorem lineAt_geodesic {s : LineState} (hs : s ∈ singleLineStates)
    (x : ℤ × ℤ) (b : Bool) : IsBigeodesic s.1 (lineAt s x b) := by
  have hgeo := (selectedLine_on_single hs).2.2.1
  cases b
  · change IsBigeodesic s.1 (fun i => selectedLine s (lineIndex (s, x) - i))
    simpa only [sub_eq_add_neg] using
      line_reverse (line_shift hgeo (lineIndex (s, x)))
  · exact line_shift hgeo (lineIndex (s, x))

theorem lineAt_mem {s : LineState} (hs : s ∈ singleLineStates)
    (x : ℤ × ℤ) (b : Bool) (i : ℤ) : lineAt s x b i ∈ occupied s := by
  rw [← (selectedLine_on_single hs).2.2.2]
  cases b <;> exact mem_range_self _

theorem lineAt_range {s : LineState} (hs : s ∈ singleLineStates)
    (x : ℤ × ℤ) (b : Bool) : range (lineAt s x b) = occupied s := by
  rw [← (selectedLine_on_single hs).2.2.2]
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    cases b <;> exact mem_range_self _
  · rintro ⟨i, rfl⟩
    cases b
    · refine ⟨lineIndex (s, x) - i, ?_⟩
      change selectedLine s (lineIndex (s, x) - (lineIndex (s, x) - i)) = selectedLine s i
      rw [sub_sub_cancel]
    · refine ⟨i - lineIndex (s, x), ?_⟩
      change selectedLine s (lineIndex (s, x) + (i - lineIndex (s, x))) = selectedLine s i
      congr 1
      omega

noncomputable def directionFlag (s : LineState) (x y : ℤ × ℤ) : Bool :=
  if lineAt s x true 1 = y then true else false

theorem measurable_directionFlag :
    Measurable (fun p : LineState × (ℤ × ℤ) × (ℤ × ℤ) => directionFlag p.1 p.2.1 p.2.2) := by
  have hline : Measurable (fun p : LineState × (ℤ × ℤ) × (ℤ × ℤ) => lineAt p.1 p.2.1 true 1) :=
    ((measurable_pi_apply 1).comp measurable_lineAt).comp
      (measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_const (a := true))))
  exact Measurable.ite (measurableSet_eq_fun hline measurable_snd.snd) measurable_const measurable_const

/-- Every parametrization of the line rooted at `x` is the one encoded by its first step. -/
theorem lineAt_unique {s : LineState} (hs : s ∈ singleLineStates)
    {x : ℤ × ℤ} (hx : x ∈ occupied s) {r : ℤ → ℤ × ℤ}
    (hr : IsBigeodesic s.1 r) (hr0 : r 0 = x) (hrange : range r ⊆ occupied s) :
    r = lineAt s x (directionFlag s x (r 1)) := by
  obtain ⟨hpos, huniq, hline, hset⟩ := selectedLine_on_single hs
  have hinj := (Glue.isLine_planar hpos hline).injective
  obtain ⟨j, hj | hj⟩ := line_reparametrize huniq hline hr (hset.symm ▸ hrange)
  · have hjI : j = lineIndex (s, x) := hinj (by
      calc
        selectedLine s j = r 0 := by simpa only [add_zero] using (hj 0).symm
        _ = x := hr0
        _ = selectedLine s (lineIndex (s, x)) := (lineIndex_spec hs hx).symm)
    have hfirst : lineAt s x true 1 = r 1 := by rw [hj, hjI]; rfl
    rw [directionFlag, ite_eq_left hfirst]
    funext i
    rw [hj, hjI]
    rfl
  · have hjI : j = lineIndex (s, x) := hinj (by
      calc
        selectedLine s j = r 0 := by simpa only [sub_zero] using (hj 0).symm
        _ = x := hr0
        _ = selectedLine s (lineIndex (s, x)) := (lineIndex_spec hs hx).symm)
    have hfirst : lineAt s x true 1 ≠ r 1 := by
      intro he
      have he' : selectedLine s (lineIndex (s, x) + 1) = selectedLine s (j - 1) := by
        simpa only [lineAt, ite_true, hj] using he
      have hh := hinj he'
      omega
    rw [directionFlag, ite_eq_right hfirst]
    funext i
    rw [hj, hjI]
    rfl

theorem directionFlag_lineAt {s : LineState} (hs : s ∈ singleLineStates)
    (x : ℤ × ℤ) (b : Bool) : directionFlag s x (lineAt s x b 1) = b := by
  have hinj := (Glue.isLine_planar (selectedLine_on_single hs).1
    (selectedLine_on_single hs).2.2.1).injective
  cases b
  · have hne : lineAt s x true 1 ≠ lineAt s x false 1 := by
      intro he
      have hh := hinj he
      change lineIndex (s, x) + 1 = lineIndex (s, x) - 1 at hh
      omega
    exact ite_eq_right hne
  · exact ite_eq_left rfl

theorem line_translate {ω : Config} {ℓ : ℤ → ℤ × ℤ} (hℓ : IsBigeodesic ω ℓ) (z : ℤ × ℤ) :
    IsBigeodesic (R418.envAct z ω) (fun i => ℓ i - z) := by
  intro i
  have hr : (fun k : ℕ => ℓ (i + k) - z) ∈ rays (R418.envAct z ω) (ℓ i - z) := by
    apply (R418.Trap.mem_rays_envAct_iff z ω _ _).2
    simpa only [sub_add_cancel] using (show (fun k : ℕ => ℓ (i + k)) ∈ rays ω (ℓ i) from
      ⟨by simp only [Nat.cast_zero, add_zero], hℓ i⟩)
  exact hr.2

end AhlbergHoffman.A2.PartC.RowVelocity
