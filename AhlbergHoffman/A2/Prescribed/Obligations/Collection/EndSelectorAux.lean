/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.LevelMeasurable
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.LevelExtension
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.EndChain
public import AhlbergHoffman.R418.Trap.Walk
public import AhlbergHoffman.R418.Metric.PathEdges

/-!
# Helpers for the Borel end selector

Helpers for `exists_borel_endSelector` (Part III, Section 2): a Borel selection of the
least good element of a countable family of Borel events, the countable state space of the stage
chain (a site together with a prescription of finite paths), the stage recursion that picks the
least feasible extension at every stage, and the fibre measurability of the stages.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.Prescribed

/-! ### Measurable selection from a countable family -/

/-- The fibres of a composite `g ∘ f` are Borel if `f` has Borel fibres and takes countably many
values. -/
theorem endSel_fibre_comp {Ω α β : Type*} [MeasurableSpace Ω] [Countable α] (f : Ω → α)
    (hf : ∀ a, MeasurableSet (f ⁻¹' {a})) (g : α → β) (b : β) :
    MeasurableSet ((fun ω => g (f ω)) ⁻¹' {b}) := by
  have h : (fun ω => g (f ω)) ⁻¹' {b} = ⋃ a ∈ g ⁻¹' {b}, f ⁻¹' {a} := by
    ext ω
    simp
  rw [h]
  exact MeasurableSet.biUnion (Set.to_countable _) fun a _ => hf a

/-- The fibres of `ω ↦ G (f ω) ω` are Borel if `f` has Borel fibres and takes countably many
values and every `G a` has Borel fibres. -/
theorem endSel_fibre_bind {Ω α β : Type*} [MeasurableSpace Ω] [Countable α] (f : Ω → α)
    (hf : ∀ a, MeasurableSet (f ⁻¹' {a})) (G : α → Ω → β)
    (hG : ∀ a b, MeasurableSet (G a ⁻¹' {b})) (b : β) :
    MeasurableSet ((fun ω => G (f ω) ω) ⁻¹' {b}) := by
  have h : (fun ω => G (f ω) ω) ⁻¹' {b} = ⋃ a, (f ⁻¹' {a} ∩ G a ⁻¹' {b}) := by
    ext ω
    simp
  rw [h]
  exact MeasurableSet.iUnion fun a => (hf a).inter (hG a b)

/-- **Least-good selection.** For a countable nonempty family of Borel events `P a` there is a map
`f` with Borel fibres selecting at every point of `⋃ a, P a` an index `a` with the point in `P a`
(the least one in a fixed enumeration). -/
theorem endSel_exists_selector {Ω α : Type*} [MeasurableSpace Ω] [Countable α] [Nonempty α]
    (P : α → Set Ω) (hP : ∀ a, MeasurableSet (P a)) :
    ∃ f : Ω → α, (∀ a, MeasurableSet (f ⁻¹' {a})) ∧ ∀ ω, (∃ a, ω ∈ P a) → ω ∈ P (f ω) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat α
  have hex : ∀ ω : Ω, ∃ N : ℕ, ω ∈ P (e N) ∨ ¬ ∃ m, ω ∈ P (e m) := by
    intro ω
    by_cases h : ∃ m, ω ∈ P (e m)
    · obtain ⟨m, hm⟩ := h
      exact ⟨m, Or.inl hm⟩
    · exact ⟨0, Or.inr h⟩
  have hm : ∀ k : ℕ, MeasurableSet {ω : Ω | ω ∈ P (e k) ∨ ¬ ∃ m, ω ∈ P (e m)} := by
    intro k
    have h : {ω : Ω | ω ∈ P (e k) ∨ ¬ ∃ m, ω ∈ P (e m)} = P (e k) ∪ (⋃ m, P (e m))ᶜ := by
      ext ω
      simp
    rw [h]
    exact (hP _).union (MeasurableSet.iUnion fun m => hP _).compl
  have hmeas : Measurable fun ω : Ω => Nat.find (hex ω) := measurable_find hex hm
  refine ⟨fun ω => e (Nat.find (hex ω)), ?_, ?_⟩
  · intro a
    have h : (fun ω => e (Nat.find (hex ω))) ⁻¹' {a} =
        ⋃ n ∈ e ⁻¹' {a}, (fun ω => Nat.find (hex ω)) ⁻¹' {n} := by
      ext ω
      simp
    rw [h]
    exact MeasurableSet.biUnion (Set.to_countable _) fun n _ => hmeas (measurableSet_singleton n)
  · rintro ω ⟨a, ha⟩
    obtain ⟨m, rfl⟩ := he a
    rcases Nat.find_spec (hex ω) with h | h
    · exact h
    · exact absurd ⟨m, ha⟩ h

/-! ### The state space of the stage chain -/

/-- A stage state: the common last site `a` together with a prescription of finite paths ending at
`a`. -/
abbrev EndSelState : Type := Σ a : ℤ × ℤ, List (Σ u : ℤ × ℤ, grid.Walk u a)

/-- A candidate extension of a stage at `a` by a site `v`: a finite path `W` from `a` to `a'`
together with a path `ρ` from `v` to `a'`. -/
abbrev EndSelCand (a v : ℤ × ℤ) : Type := Σ a' : ℤ × ℤ, grid.Walk a a' × grid.Walk v a'

theorem endSel_grid_connected : grid.Connected := by
  have : grid = Planar.squareLattice := Planar.squareLattice_eq_fromRel.symm
  rw [this]
  exact Planar.squareLattice_connected

instance endSelNonemptyCand (a v : ℤ × ℤ) : Nonempty (EndSelCand a v) :=
  ⟨⟨v, Classical.choice (endSel_grid_connected.preconnected a v), SimpleGraph.Walk.nil⟩⟩

/-- The prescription `s` is feasible at `ω`: the prescribed paths occur together as prefixes of
geodesics to cofinally many common terminals. -/
def endSelFeas (F : Filter (ℤ × ℤ)) (ω : Config) (s : EndSelState) : Prop :=
  ∃ᶠ z in F, ∀ x ∈ s.2, ∃ p : grid.Walk x.1 z, IsGeodesic ω p ∧ x.2.length < p.length ∧
    ∀ l ≤ x.2.length, p.getVert l = x.2.getVert l

/-- The initial state of a prefix `c` at the origin: the prefix itself and the trivial path at
its endpoint. -/
def endSelInit (c : Σ a : ℤ × ℤ, grid.Walk 0 a) : EndSelState :=
  ⟨c.1, [⟨0, c.2⟩, ⟨c.1, SimpleGraph.Walk.nil⟩]⟩

/-- The extension of a stage by a candidate `q = (a', W, ρ)`: the trivial path at `a'`, the old
paths continued by `W`, and the path `ρ` from `v`. -/
def endSelExt (v : ℤ × ℤ) (s : EndSelState) (q : EndSelCand s.1 v) : EndSelState :=
  ⟨q.1, ⟨q.1, SimpleGraph.Walk.nil⟩ :: (s.2.map (fun x =>
    (⟨x.1, x.2.append q.2.1⟩ : Σ u : ℤ × ℤ, grid.Walk u q.1)) ++ [⟨v, q.2.2⟩])⟩

/-- A candidate is good at `ω` if its continuation `W` is nonempty and the extended prescription
is feasible. -/
def endSelGood (F : Filter (ℤ × ℤ)) (ω : Config) (v : ℤ × ℤ) (s : EndSelState)
    (q : EndSelCand s.1 v) : Prop :=
  0 < q.2.1.length ∧ endSelFeas F ω (endSelExt v s q)

theorem measurableSet_endSelFeas {F : Filter (ℤ × ℤ)} {T : ℕ → Set (ℤ × ℤ)}
    (hT : F.HasBasis (fun _ : ℕ => True) T) (s : EndSelState) :
    MeasurableSet {ω : Config | endSelFeas F ω s} :=
  (measurableSet_level F T hT 0 s.1 s.2 0 _ (fun _ => rfl) 0).2

theorem measurableSet_endSelGood {F : Filter (ℤ × ℤ)} {T : ℕ → Set (ℤ × ℤ)}
    (hT : F.HasBasis (fun _ : ℕ => True) T) (v : ℤ × ℤ) (s : EndSelState)
    (q : EndSelCand s.1 v) : MeasurableSet {ω : Config | endSelGood F ω v s q} :=
  (MeasurableSet.const _).inter (measurableSet_endSelFeas hT (endSelExt v s q))

/-! ### The selection and the stages -/

/-- The Borel selector of a good candidate at the site `v` and the state `s`. -/
noncomputable def endSelSel (F : Filter (ℤ × ℤ)) (T : ℕ → Set (ℤ × ℤ))
    (hT : F.HasBasis (fun _ : ℕ => True) T) (v : ℤ × ℤ) (s : EndSelState) :
    Config → EndSelCand s.1 v :=
  Classical.choose (endSel_exists_selector (fun q : EndSelCand s.1 v =>
    {ω : Config | endSelGood F ω v s q}) (measurableSet_endSelGood hT v s))

theorem endSelSel_fibre (F : Filter (ℤ × ℤ)) (T : ℕ → Set (ℤ × ℤ))
    (hT : F.HasBasis (fun _ : ℕ => True) T) (v : ℤ × ℤ) (s : EndSelState)
    (q : EndSelCand s.1 v) : MeasurableSet (endSelSel F T hT v s ⁻¹' {q}) :=
  (Classical.choose_spec (endSel_exists_selector (fun q : EndSelCand s.1 v =>
    {ω : Config | endSelGood F ω v s q}) (measurableSet_endSelGood hT v s))).1 q

theorem endSelSel_good (F : Filter (ℤ × ℤ)) (T : ℕ → Set (ℤ × ℤ))
    (hT : F.HasBasis (fun _ : ℕ => True) T) (v : ℤ × ℤ) (s : EndSelState) (ω : Config)
    (h : ∃ q, endSelGood F ω v s q) : endSelGood F ω v s (endSelSel F T hT v s ω) :=
  (Classical.choose_spec (endSel_exists_selector (fun q : EndSelCand s.1 v =>
    {ω : Config | endSelGood F ω v s q}) (measurableSet_endSelGood hT v s))).2 ω h

/-- The stage chain of a prefix `c` at the configuration `ω`: stage `0` is the initial state, and
stage `k + 1` extends stage `k` by the selected candidate at the site `site k`. -/
noncomputable def endSelStage (F : Filter (ℤ × ℤ)) (T : ℕ → Set (ℤ × ℤ))
    (hT : F.HasBasis (fun _ : ℕ => True) T) (site : ℕ → ℤ × ℤ)
    (c : Σ a : ℤ × ℤ, grid.Walk 0 a) (ω : Config) : ℕ → EndSelState
  | 0 => endSelInit c
  | k + 1 => endSelExt (site k) (endSelStage F T hT site c ω k)
      (endSelSel F T hT (site k) (endSelStage F T hT site c ω k) ω)

/-- Every stage is a Borel function of the configuration with countably many values. -/
theorem endSelStage_fibre (F : Filter (ℤ × ℤ)) (T : ℕ → Set (ℤ × ℤ))
    (hT : F.HasBasis (fun _ : ℕ => True) T) (site : ℕ → ℤ × ℤ)
    (c : Σ a : ℤ × ℤ, grid.Walk 0 a) (k : ℕ) (t : EndSelState) :
    MeasurableSet ((fun ω : Config => endSelStage F T hT site c ω k) ⁻¹' {t}) := by
  induction k generalizing t with
  | zero =>
    by_cases h : endSelInit c = t
    · have h' : (fun ω : Config => endSelStage F T hT site c ω 0) ⁻¹' {t} = Set.univ := by
        ext ω
        simp [endSelStage, h]
      rw [h']
      exact MeasurableSet.univ
    · have h' : (fun ω : Config => endSelStage F T hT site c ω 0) ⁻¹' {t} = ∅ := by
        ext ω
        simp [endSelStage, h]
      rw [h']
      exact MeasurableSet.empty
  | succ k ih =>
    exact endSel_fibre_bind (fun ω : Config => endSelStage F T hT site c ω k) ih
      (fun s ω => endSelExt (site k) s (endSelSel F T hT (site k) s ω))
      (fun s b => endSel_fibre_comp (endSelSel F T hT (site k) s)
        (endSelSel_fibre F T hT (site k) s) (endSelExt (site k) s) b) t

/-- The coordinate of the end read off a state: the `l`-th vertex of a prescribed path with start
`y` and length at least `l`, if there is one. -/
noncomputable def endSelPhi (y : ℤ × ℤ) (l : ℕ) (s : EndSelState) : ℤ × ℤ :=
  if h : ∃ x ∈ s.2, x.1 = y ∧ l ≤ x.2.length then
    (Classical.choose h).2.getVert l else y

/-- The coordinates of the selected end are Borel functions of the configuration. -/
theorem measurable_endSelCoord (F : Filter (ℤ × ℤ)) (T : ℕ → Set (ℤ × ℤ))
    (hT : F.HasBasis (fun _ : ℕ => True) T) (site : ℕ → ℤ × ℤ)
    (c : Σ a : ℤ × ℤ, grid.Walk 0 a) (y : ℤ × ℤ) (l K : ℕ) :
    Measurable fun ω : Config => endSelPhi y l (endSelStage F T hT site c ω K) :=
  measurable_to_countable' fun b =>
    endSel_fibre_comp (fun ω : Config => endSelStage F T hT site c ω K)
      (endSelStage_fibre F T hT site c K) (endSelPhi y l) b

end AhlbergHoffman.A2.Prescribed
