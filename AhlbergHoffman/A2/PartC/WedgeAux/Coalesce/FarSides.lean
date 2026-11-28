/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.Sides
public import AhlbergHoffman.A2.PartC.WedgeAux.Coalesce.LatticeExterior

/-! # Far from the origin, two lines that agree locally have the same right side -/

@[expose] public section

namespace AhlbergHoffman.A2.PartC

open AhlbergHoffman AhlbergHoffman.Planar

section Abstract

variable {ℓ ℓ' : ℤ → ℤ × ℤ}

/-- Next to a vertex where the two lines agree locally, the right side is the same. -/
theorem coalesce_isRightOf_iff_of_adj (hℓ : IsLine squareLattice ℓ) (hℓ' : IsLine squareLattice ℓ')
    (hnb : ∀ z, ¬ (IsLeftOf ℓ z ∧ IsRightOf ℓ z))
    (hnb' : ∀ z, ¬ (IsLeftOf ℓ' z ∧ IsRightOf ℓ' z))
    {n n' : ℤ} {a : ℤ × ℤ} (hadj : squareLattice.Adj (ℓ n) a) (ha : a ∉ Set.range ℓ)
    (ha' : a ∉ Set.range ℓ') (e0 : ℓ' n' = ℓ n) (e1 : ℓ' (n' - 1) = ℓ (n - 1))
    (e2 : ℓ' (n' + 1) = ℓ (n + 1)) : IsRightOf ℓ a ↔ IsRightOf ℓ' a := by
  have h1 : IsRightOf ℓ a ↔ IsRightNeighbor ℓ n a := by
    constructor
    · intro h
      rcases isLeftNeighbor_or_isRightNeighbor hℓ hadj ha with hl | hr
      · exact (hnb a ⟨hl.isLeftOf, h⟩).elim
      · exact hr
    · exact IsRightNeighbor.isRightOf
  have hadj' : squareLattice.Adj (ℓ' n') a := by rwa [e0]
  have h2 : IsRightOf ℓ' a ↔ IsRightNeighbor ℓ' n' a := by
    constructor
    · intro h
      rcases isLeftNeighbor_or_isRightNeighbor hℓ' hadj' ha' with hl | hr
      · exact (hnb' a ⟨hl.isLeftOf, h⟩).elim
      · exact hr
    · exact IsRightNeighbor.isRightOf
  rw [h1, h2]
  unfold IsRightNeighbor
  rw [e0, e1, e2]
  exact ⟨fun h => ⟨h.1, ha', h.2.2⟩, fun h => ⟨h.1, ha, h.2.2⟩⟩

theorem coalesce_isRightOf_iff_of_step (hℓ : IsLine squareLattice ℓ) (hℓ' : IsLine squareLattice ℓ')
    (hnb : ∀ z, ¬ (IsLeftOf ℓ z ∧ IsRightOf ℓ z))
    (hnb' : ∀ z, ¬ (IsLeftOf ℓ' z ∧ IsRightOf ℓ' z)) {r : ℤ}
    (hmatch : ∀ n, ¬ InBox r (ℓ n) → ∃ n', ℓ' n' = ℓ n ∧ ℓ' (n' - 1) = ℓ (n - 1) ∧
      ℓ' (n' + 1) = ℓ (n + 1))
    (hA : ∀ w, ¬ InBox r w → (w ∈ Set.range ℓ ↔ w ∈ Set.range ℓ'))
    {t : ℤ × ℤ} (ht : t ∈ Set.range ℓ) :
    ∀ a, Relation.ReflTransGen (coalesceExtStep r) a t → ¬ InBox r a → a ∉ Set.range ℓ →
      (IsRightOf ℓ a ↔ IsRightOf ℓ' a) := by
  intro a hat
  induction hat using Relation.ReflTransGen.head_induction_on with
  | refl => intro _ h; exact (h ht).elim
  | @head a c hs _ ih =>
    intro ha0 ha
    obtain ⟨hadj, -, hc0⟩ := hs
    have ha' : a ∉ Set.range ℓ' := fun h => ha ((hA a ha0).2 h)
    by_cases hc : c ∈ Set.range ℓ
    · obtain ⟨n, rfl⟩ := hc
      obtain ⟨n', e0, e1, e2⟩ := hmatch n hc0
      exact coalesce_isRightOf_iff_of_adj hℓ hℓ' hnb hnb' hadj.symm ha ha' e0 e1 e2
    · have hc' : c ∉ Set.range ℓ' := fun h => hc ((hA c hc0).2 h)
      have hw : ∀ (S : Set (ℤ × ℤ)), a ∉ S → c ∉ S →
          ∃ p : squareLattice.Walk a c, ∀ v ∈ p.support, v ∉ S := by
        intro S haS hcS
        refine ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, ?_⟩
        intro v hv
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact haS
        · exact hcS
      obtain ⟨p, hp⟩ := hw _ ha hc
      obtain ⟨p', hp'⟩ := hw _ ha' hc'
      have hcc := ih hc0 hc
      constructor
      · intro h
        exact (hcc.1 (h.of_walk p hp)).of_walk p'.reverse
          (fun v hv => hp' v (by simpa using hv))
      · intro h
        exact (hcc.2 (h.of_walk p' hp')).of_walk p.reverse
          (fun v hv => hp v (by simpa using hv))

end Abstract

end AhlbergHoffman.A2.PartC
