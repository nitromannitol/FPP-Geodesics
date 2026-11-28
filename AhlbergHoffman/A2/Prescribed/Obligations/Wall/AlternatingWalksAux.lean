/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Core.Staircase
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.ChordCrossing
public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Infra.Planar.Lattice

/-!
# Alternating walks in a closed side of a line meet: the excursion argument

A walk between two vertices of a line `ℓ` is cut at its visits to `ℓ` into excursions, each of which
meets the line only at its two endpoints (`alternating_reflTransGen_excursion`). If two walks `P`, `Q`
in a closed side of a chord-free line have no common vertex, the indices of the excursions of `P` and
of `Q` never interleave (by `exists_mem_support_of_interleaved_chords`), so the net number of jumps of
the `P`-indices over a level `s` is the same at the two ends of every `Q`-jump. Along the whole of `Q`
this contradicts the order `a < b < c < d` of the four endpoints.
-/

public section

namespace AhlbergHoffman.A2.Prescribed

open SimpleGraph

/-- A walk from `ℓ i` to `ℓ j` inside `U` meeting the line `ℓ` only at its two endpoints. -/
def AlternatingExcursion (ℓ : ℤ → ℤ × ℤ) (U : Set (ℤ × ℤ)) (i j : ℤ) : Prop :=
  ∃ E : Planar.squareLattice.Walk (ℓ i) (ℓ j), (∀ v ∈ E.support, v ∈ U) ∧
    ∀ v ∈ E.support, v ∈ Set.range ℓ → v = ℓ i ∨ v = ℓ j

variable {ℓ : ℤ → ℤ × ℤ} {U U' : Set (ℤ × ℤ)} {i j : ℤ}

theorem AlternatingExcursion.mono (h : AlternatingExcursion ℓ U i j) (hU : U ⊆ U') :
    AlternatingExcursion ℓ U' i j := by
  obtain ⟨E, hE, hE'⟩ := h
  exact ⟨E, fun v hv => hU (hE v hv), hE'⟩

theorem AlternatingExcursion.symm (h : AlternatingExcursion ℓ U i j) :
    AlternatingExcursion ℓ U j i := by
  obtain ⟨E, hE, hE'⟩ := h
  refine ⟨E.reverse, fun v hv => hE v (by simpa using hv), fun v hv hr => ?_⟩
  exact (hE' v (by simpa using hv) hr).symm

theorem AlternatingExcursion.left_mem (h : AlternatingExcursion ℓ U i j) : ℓ i ∈ U := by
  obtain ⟨E, hE, -⟩ := h
  exact hE _ E.start_mem_support

theorem AlternatingExcursion.right_mem (h : AlternatingExcursion ℓ U i j) : ℓ j ∈ U := by
  obtain ⟨E, hE, -⟩ := h
  exact hE _ E.end_mem_support

/-- An excursion normalised to increasing indices. -/
theorem AlternatingExcursion.min_max (h : AlternatingExcursion ℓ U i j) :
    AlternatingExcursion ℓ U (min i j) (max i j) := by
  rcases le_total i j with hij | hij
  · rwa [min_eq_left hij, max_eq_right hij]
  · rw [min_eq_right hij, max_eq_left hij]; exact h.symm

/-- Cutting a walk at its first visit to the line. -/
theorem alternating_exists_first_visit (ℓ : ℤ → ℤ × ℤ) {x y : ℤ × ℤ}
    (W : Planar.squareLattice.Walk x y) (hy : y ∈ Set.range ℓ) :
    ∃ (i : ℤ) (E : Planar.squareLattice.Walk x (ℓ i)) (R : Planar.squareLattice.Walk (ℓ i) y),
      E.append R = W ∧ ∀ v ∈ E.support, v ∈ Set.range ℓ → v = ℓ i := by
  induction W with
  | nil =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨i, Walk.nil, Walk.nil, rfl, fun v hv _ => by simpa using hv⟩
  | @cons x z y h W' ih =>
    by_cases hx : x ∈ Set.range ℓ
    · obtain ⟨i, rfl⟩ := hx
      exact ⟨i, Walk.nil, Walk.cons h W', rfl, fun v hv _ => by simpa using hv⟩
    · obtain ⟨i, E', R', hER, hE'⟩ := ih hy
      refine ⟨i, Walk.cons h E', R', by rw [Walk.cons_append, hER], fun v hv hvr => ?_⟩
      rw [Walk.support_cons] at hv
      rcases List.mem_cons.1 hv with rfl | hv'
      · exact absurd hvr hx
      · exact hE' v (by simpa using hv') hvr

/-- A walk between two vertices of a line is a chain of excursions inside its own support. -/
theorem alternating_reflTransGen_excursion (hℓ : Function.Injective ℓ) (n : ℕ) :
    ∀ (s t : ℤ) (W : Planar.squareLattice.Walk (ℓ s) (ℓ t)), W.length = n →
      Relation.ReflTransGen (AlternatingExcursion ℓ {x | x ∈ W.support}) s t := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s t W hn
    by_cases hst : s = t
    · subst hst; exact Relation.ReflTransGen.refl
    obtain ⟨z, h, W', rfl⟩ := Walk.exists_eq_cons_of_ne (fun h => hst (hℓ h)) W
    obtain ⟨i, E', R', rfl, hE'⟩ := alternating_exists_first_visit ℓ W' ⟨t, rfl⟩
    have hlen : R'.length < n := by
      simp only [Walk.length_cons, Walk.length_append] at hn
      omega
    have hsub : ∀ x ∈ R'.support, x ∈ (Walk.cons h (E'.append R')).support := fun x hx => by
      rw [Walk.support_cons]
      exact List.mem_cons_of_mem _ ((Walk.mem_support_append_iff _ _).2 (Or.inr hx))
    have hrest := ih _ hlen i t R' rfl
    have hrest' : Relation.ReflTransGen
        (AlternatingExcursion ℓ {x | x ∈ (Walk.cons h (E'.append R')).support}) i t :=
      Relation.ReflTransGen.mono (fun a b hab => hab.mono fun x hx => hsub x hx) i t hrest
    refine Relation.ReflTransGen.head ?_ hrest'
    refine ⟨Walk.cons h E', fun v hv => ?_, fun v hv hvr => ?_⟩
    · rw [Walk.support_cons] at hv ⊢
      rcases List.mem_cons.1 hv with rfl | hv'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ ((Walk.mem_support_append_iff _ _).2 (Or.inl hv'))
    · rcases List.mem_cons.1 (Walk.support_cons .. ▸ hv) with rfl | hv'
      · exact Or.inl rfl
      · exact Or.inr (hE' v hv' hvr)

/-- The indicator of `t < x`, as an integer. -/
def alternatingInd (t x : ℤ) : ℤ := if t < x then 1 else 0

/-- Two excursions with interleaved index pairs meet (a form of the chord-crossing statement that
allows either orientation and either order). -/
theorem alternating_meet_of_excursions (hℓ : Planar.IsLine Planar.squareLattice ℓ)
    (hcf : Planar.ColumnFinite ℓ ∨ Planar.ColumnFinite (fun n => Planar.rot90 (ℓ n)))
    (hchord : ∀ m n : ℤ, Planar.squareLattice.Adj (ℓ m) (ℓ n) → n = m + 1 ∨ m = n + 1)
    {UP UQ : Set (ℤ × ℤ)} (hUP : ∀ v ∈ UP, v ∈ Set.range ℓ ∨ Planar.IsRightOf ℓ v)
    (hUQ : ∀ v ∈ UQ, v ∈ Set.range ℓ ∨ Planar.IsRightOf ℓ v) {u v s s' : ℤ}
    (hP : AlternatingExcursion ℓ UP u v) (hQ : AlternatingExcursion ℓ UQ s s')
    (hint : (min u v < min s s' ∧ min s s' < max u v ∧ max u v < max s s') ∨
      (min s s' < min u v ∧ min u v < max s s' ∧ max s s' < max u v)) :
    ∃ x, x ∈ UP ∧ x ∈ UQ := by
  obtain ⟨E, hE, hE'⟩ := hP.min_max
  obtain ⟨F, hF, hF'⟩ := hQ.min_max
  rcases hint with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · obtain ⟨x, hx1, hx2⟩ := exists_mem_support_of_interleaved_chords ℓ hℓ hcf hchord h1 h2 h3 E F
      hE' hF' (fun x hx => hUP x (hE x hx)) (fun x hx => hUQ x (hF x hx))
    exact ⟨x, hE x hx1, hF x hx2⟩
  · obtain ⟨x, hx1, hx2⟩ := exists_mem_support_of_interleaved_chords ℓ hℓ hcf hchord h1 h2 h3 F E
      hF' hE' (fun x hx => hUQ x (hF x hx)) (fun x hx => hUP x (hE x hx))
    exact ⟨x, hE x hx2, hF x hx1⟩

/-- Walks inside the closed right side (squareLattice form) from `ℓ a` to `ℓ c` and from `ℓ b` to
`ℓ d`, `a < b < c < d`, meet. -/
theorem alternating_meet_right (hℓ : Planar.IsLine Planar.squareLattice ℓ)
    (hcf : Planar.ColumnFinite ℓ ∨ Planar.ColumnFinite (fun n => Planar.rot90 (ℓ n)))
    (hchord : ∀ m n : ℤ, Planar.squareLattice.Adj (ℓ m) (ℓ n) → n = m + 1 ∨ m = n + 1)
    {a b c d : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (P : Planar.squareLattice.Walk (ℓ a) (ℓ c)) (Q : Planar.squareLattice.Walk (ℓ b) (ℓ d))
    (hP : ∀ v ∈ P.support, v ∈ Set.range ℓ ∨ Planar.IsRightOf ℓ v)
    (hQ : ∀ v ∈ Q.support, v ∈ Set.range ℓ ∨ Planar.IsRightOf ℓ v) :
    ∃ v, v ∈ P.support ∧ v ∈ Q.support := by
  by_contra hno'
  have hno : ∀ v ∈ P.support, v ∉ Q.support := fun v h1 h2 => hno' ⟨v, h1, h2⟩
  have hRP := alternating_reflTransGen_excursion hℓ.injective _ a c P rfl
  have hRQ := alternating_reflTransGen_excursion hℓ.injective _ b d Q rfl
  have step : ∀ u v s s', AlternatingExcursion ℓ {x | x ∈ P.support} u v →
      AlternatingExcursion ℓ {x | x ∈ Q.support} s s' →
      alternatingInd s v - alternatingInd s u = alternatingInd s' v - alternatingInd s' u := by
    intro u v s s' hu hs
    have dist : ∀ {i j : ℤ}, ℓ i ∈ P.support → ℓ j ∈ Q.support → i ≠ j := fun hi hj hij => by
      subst hij; exact hno _ hi hj
    have h1 := dist hu.left_mem hs.left_mem
    have h2 := dist hu.left_mem hs.right_mem
    have h3 := dist hu.right_mem hs.left_mem
    have h4 := dist hu.right_mem hs.right_mem
    by_contra hne
    have key : (min u v < min s s' ∧ min s s' < max u v ∧ max u v < max s s') ∨
        (min s s' < min u v ∧ min u v < max s s' ∧ max s s' < max u v) := by
      unfold alternatingInd at hne
      split_ifs at hne <;> omega
    obtain ⟨x, hx1, hx2⟩ := alternating_meet_of_excursions hℓ hcf hchord hP hQ hu hs key
    exact hno x hx1 hx2
  have indP : ∀ s s', AlternatingExcursion ℓ {x | x ∈ Q.support} s s' → ∀ x y,
      Relation.ReflTransGen (AlternatingExcursion ℓ {x | x ∈ P.support}) x y →
      alternatingInd s y - alternatingInd s x = alternatingInd s' y - alternatingInd s' x := by
    intro s s' hs x y hxy
    induction hxy with
    | refl => omega
    | tail _ hjk ih =>
      have := step _ _ s s' hjk hs
      omega
  have indQ : ∀ y, Relation.ReflTransGen (AlternatingExcursion ℓ {x | x ∈ Q.support}) b y →
      alternatingInd y c - alternatingInd y a = alternatingInd b c - alternatingInd b a := by
    intro y hy
    induction hy with
    | refl => rfl
    | tail _ hjk ih => rw [← ih]; exact (indP _ _ hjk a c hRP).symm
  have := indQ d hRQ
  unfold alternatingInd at this
  split_ifs at this <;> omega

/-- Reversing a line preserves its hypotheses. -/
theorem alternating_line_neg (hℓ : Planar.IsLine Planar.squareLattice ℓ)
    (hcf : Planar.ColumnFinite ℓ ∨ Planar.ColumnFinite (fun n => Planar.rot90 (ℓ n)))
    (hchord : ∀ m n : ℤ, Planar.squareLattice.Adj (ℓ m) (ℓ n) → n = m + 1 ∨ m = n + 1) :
    Planar.IsLine Planar.squareLattice (fun n => ℓ (-n)) ∧
      (Planar.ColumnFinite (fun n => ℓ (-n)) ∨
        Planar.ColumnFinite (fun n => Planar.rot90 (ℓ (-n)))) ∧
      ∀ m n : ℤ, Planar.squareLattice.Adj (ℓ (-m)) (ℓ (-n)) → n = m + 1 ∨ m = n + 1 := by
  have hneg : ∀ f : ℤ → ℤ × ℤ, Planar.ColumnFinite f → Planar.ColumnFinite (fun n => f (-n)) :=
    fun f hf M => (hf M).preimage neg_injective.injOn
  refine ⟨⟨fun n => ?_, fun m n hmn => by simpa using hℓ.injective hmn⟩, ?_, fun m n h => ?_⟩
  · have := (hℓ.adj (-(n + 1))).symm
    rwa [show -(n + 1) + 1 = -n by ring] at this
  · exact hcf.imp (hneg _) (hneg _)
  · have := hchord _ _ h
    omega

/-- **The alternating-walks theorem** for `squareLattice` walks and either closed side. -/
theorem alternating_meet_closed_side (hℓ : Planar.IsLine Planar.squareLattice ℓ)
    (hcf : Planar.ColumnFinite ℓ ∨ Planar.ColumnFinite (fun n => Planar.rot90 (ℓ n)))
    (hchord : ∀ m n : ℤ, Planar.squareLattice.Adj (ℓ m) (ℓ n) → n = m + 1 ∨ m = n + 1)
    {S : Set (ℤ × ℤ)} (hS : S = closedLeftSide ℓ ∨ S = closedRightSide ℓ) {a b c d : ℤ}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (P : Planar.squareLattice.Walk (ℓ a) (ℓ c)) (Q : Planar.squareLattice.Walk (ℓ b) (ℓ d))
    (hP : ∀ v ∈ P.support, v ∈ S) (hQ : ∀ v ∈ Q.support, v ∈ S) :
    ∃ v, v ∈ P.support ∧ v ∈ Q.support := by
  rcases hS with rfl | rfl
  · obtain ⟨hℓ', hcf', hchord'⟩ := alternating_line_neg hℓ hcf hchord
    have hside : ∀ v ∈ closedLeftSide ℓ,
        v ∈ Set.range (fun n => ℓ (-n)) ∨ Planar.IsRightOf (fun n => ℓ (-n)) v := fun v hv => by
      rw [Planar.range_comp_neg, Planar.isRightOf_neg_iff]
      exact hv
    have e1 : ℓ d = (fun n => ℓ (-n)) (-d) := by simp
    have e2 : ℓ b = (fun n => ℓ (-n)) (-b) := by simp
    have e3 : ℓ c = (fun n => ℓ (-n)) (-c) := by simp
    have e4 : ℓ a = (fun n => ℓ (-n)) (-a) := by simp
    obtain ⟨v, hv1, hv2⟩ := alternating_meet_right hℓ' hcf' hchord' (a := -d) (b := -c) (c := -b)
      (d := -a) (by omega) (by omega) (by omega) (Q.reverse.copy e1 e2) (P.reverse.copy e3 e4)
      (fun v hv => hside v (hQ v (by simpa using hv))) (fun v hv => hside v (hP v (by simpa using hv)))
    exact ⟨v, by simpa using hv2, by simpa using hv1⟩
  · exact alternating_meet_right hℓ hcf hchord hab hbc hcd P Q
      (fun v hv => (hP v hv).imp id id) (fun v hv => (hQ v hv).imp id id)

end AhlbergHoffman.A2.Prescribed
