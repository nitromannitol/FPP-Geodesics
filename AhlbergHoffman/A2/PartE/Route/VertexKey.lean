/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core

/-!
# The enumeration of `ℤ²` and the signed step distance

`vertexKey` orders `ℤ²` by nondecreasing `‖y‖₁`, ties broken lexicographically. Since there are finitely many
vertices below a given key (`finite_setOf_vertexKey_lt`), every nonempty set of vertices has a least element
(`exists_vertexKey_min`), so `firstVertex A ∈ A` is that element (`firstVertex_mem`). The first vertex is a
Borel function of a measurable family of sets (`measurable_firstVertex`). The second half unfolds `stepDist`: if the trajectory from `y` reaches `x` at exactly one step `k` and the trajectory from `x`
never reaches `y`, then `stepDist d x y = -k` (`stepDist_eq_neg_of_back`).

* `exists_vertexKey_min_and_stepDist_back_route`: both parts.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- There are finitely many vertices with a key below that of a given vertex. -/
theorem finite_setOf_vertexKey_lt (y : Vertex) : {y' : Vertex | vertexKey y' < vertexKey y}.Finite := by
  set n : ℕ := y.1.natAbs + y.2.natAbs with hn
  have hsub : {y' : Vertex | vertexKey y' < vertexKey y} ⊆
      (Set.Icc (-(n : ℤ)) n) ×ˢ (Set.Icc (-(n : ℤ)) n) := by
    intro y' hy'
    simp only [vertexKey, mem_ofPred_eq, Prod.Lex.toLex_lt_toLex] at hy'
    have h1 : y'.1.natAbs + y'.2.natAbs ≤ n := by
      rcases hy' with h | ⟨h, -⟩
      · exact h.le
      · exact h.le
    simp only [mem_prod, mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  exact ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset hsub

/-- Every nonempty set of vertices has a `vertexKey`-least element (first part). -/
theorem exists_vertexKey_min {A : Set Vertex} (h : A.Nonempty) :
    ∃ y ∈ A, ∀ y' ∈ A, vertexKey y ≤ vertexKey y' := by
  obtain ⟨y₁, hy₁⟩ := h
  set S : Set Vertex := A ∩ ({y' | vertexKey y' < vertexKey y₁} ∪ {y₁}) with hS
  have hSf : S.Finite :=
    Set.Finite.inter_of_right ((finite_setOf_vertexKey_lt y₁).union (Set.finite_singleton y₁)) A
  have hSne : S.Nonempty := ⟨y₁, hy₁, Or.inr rfl⟩
  obtain ⟨y, hy, hmin⟩ := Set.exists_min_image S vertexKey hSf hSne
  refine ⟨y, hy.1, fun y' hy' => ?_⟩
  by_cases hlt : vertexKey y' < vertexKey y₁
  · exact hmin y' ⟨hy', Or.inl hlt⟩
  · have : vertexKey y ≤ vertexKey y₁ := hmin y₁ ⟨hy₁, Or.inr rfl⟩
    exact this.trans (not_lt.1 hlt)

/-- The first vertex of a nonempty set belongs to it. -/
theorem firstVertex_mem {A : Set Vertex} (h : A.Nonempty) : firstVertex A ∈ A :=
  (firstVertex_spec (exists_vertexKey_min h)).1

/-- The first vertex of the empty set is the origin (the junk value). -/
theorem firstVertex_empty : firstVertex (∅ : Set Vertex) = 0 := by
  unfold firstVertex
  rw [dite_eq_right]
  rintro ⟨y, hy, -⟩
  exact hy

/-- A characterization of the first vertex: `v` lies in `A` and no vertex of smaller key does, or `A` is empty
and `v` is the junk value. -/
theorem firstVertex_eq_iff {A : Set Vertex} {v : Vertex} :
    firstVertex A = v ↔ (v ∈ A ∧ ∀ w, vertexKey w < vertexKey v → w ∉ A) ∨ (A = ∅ ∧ v = 0) := by
  by_cases hA : A.Nonempty
  · have hne : A ≠ ∅ := hA.ne_empty
    constructor
    · intro h
      subst h
      refine Or.inl ⟨firstVertex_mem hA, fun w hw hwA => ?_⟩
      exact absurd ((firstVertex_spec (exists_vertexKey_min hA)).2 w hwA) (not_le.2 hw)
    · rintro (⟨hv, hmin⟩ | ⟨h, -⟩)
      · exact firstVertex_unique hv fun y' hy' => not_lt.1 fun hlt => hmin y' hlt hy'
      · exact absurd h hne
  · have hA' : A = ∅ := not_nonempty_iff_eq_empty.1 hA
    subst hA'
    rw [firstVertex_empty]
    constructor
    · rintro rfl; exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨hv, -⟩ | ⟨-, h⟩)
      · exact absurd hv (notMem_empty _)
      · exact h.symm

/-- The first vertex of a measurable family of vertex sets is a Borel function of the parameter. -/
theorem measurable_firstVertex {α : Type*} [MeasurableSpace α] {A : α → Set Vertex}
    (hA : ∀ v : Vertex, MeasurableSet {a | v ∈ A a}) :
    Measurable fun a => firstVertex (A a) := by
  refine measurable_to_countable' fun v => ?_
  have key : (fun a => firstVertex (A a)) ⁻¹' {v} =
      ({a | v ∈ A a} ∩ ⋂ w ∈ {w : Vertex | vertexKey w < vertexKey v}, {a | w ∉ A a}) ∪
        ({a | ∀ w, w ∉ A a} ∩ {a | v = 0}) := by
    ext a
    simp only [mem_preimage, mem_singleton_iff, firstVertex_eq_iff, mem_union, mem_inter_iff,
      mem_ofPred_eq, mem_iInter, Set.eq_empty_iff_forall_notMem]
  rw [key]
  refine ((hA v).inter ?_).union (MeasurableSet.inter ?_ (MeasurableSet.const _))
  · exact MeasurableSet.biInter (finite_setOf_vertexKey_lt v).countable fun w _ => (hA w).compl
  · have : {a | ∀ w, w ∉ A a} = ⋂ w : Vertex, {a | w ∈ A a}ᶜ := by ext a; simp
    rw [this]
    exact MeasurableSet.iInter fun w => (hA w).compl

/-- Second part: if the `d`-trajectory from `y` reaches `x` at step `k` and at no other step, and the
trajectory from `x` never reaches `y`, then `stepDist d x y = -k`. -/
theorem stepDist_eq_neg_of_back (d : Vertex → Vertex) (x y : Vertex) (k : ℕ)
    (hk : arrowPath d y k = x) (hfwd : ∀ j, arrowPath d x j ≠ y)
    (huniq : ∀ j, arrowPath d y j = x → j = k) : stepDist d x y = -(k : ℤ) := by
  classical
  have h1 : ¬ ∃ j, arrowPath d x j = y := fun ⟨j, hj⟩ => hfwd j hj
  have h2 : ∃ j, arrowPath d y j = x := ⟨k, hk⟩
  have hfind : Nat.find h2 = k := huniq _ (Nat.find_spec h2)
  unfold stepDist
  rw [dite_eq_right h1, dite_eq_left h2, hfind]

/-- **The enumeration of `ℤ²` and the signed step distance.** Every nonempty set of vertices has a `vertexKey`-least element, and if the
trajectory from `y` reaches `x` at step `k` and at no other step while the trajectory from `x` never reaches `y`,
then `stepDist d x y = -k`. -/
theorem exists_vertexKey_min_and_stepDist_back_route :
    (∀ A : Set Vertex, A.Nonempty → ∃ y ∈ A, ∀ y' ∈ A, vertexKey y ≤ vertexKey y') ∧
      ∀ (d : Vertex → Vertex) (x y : Vertex) (k : ℕ), arrowPath d y k = x →
        (∀ j, arrowPath d x j ≠ y) → (∀ j, arrowPath d y j = x → j = k) → stepDist d x y = -(k : ℤ) :=
  ⟨fun _ hA => exists_vertexKey_min hA, fun d x y k hk hfwd huniq =>
    stepDist_eq_neg_of_back d x y k hk hfwd huniq⟩

end AhlbergHoffman.A2.PartE
