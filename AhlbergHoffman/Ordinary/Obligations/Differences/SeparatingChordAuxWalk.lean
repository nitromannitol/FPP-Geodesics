/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Chords of a walk between a marked set and its complement

A walk joining a marked vertex outside `B` to a marked vertex in `B` contains a simple sub-path between two marked
vertices, exactly one of which lies in `B`, meeting the marked set only at its two ends. This is the combinatorial
core of the separating chord of Part I, Section 7.
-/

public section

namespace AhlbergHoffman.Ordinary

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- Induction step form of the chord lemma: `Q` is a walk from the marked vertex `u ∉ B` to the current vertex `x`
that meets the marked set `R` only at `u` and `x`, and `P` continues from `x` to a marked vertex of `B`. -/
theorem exists_chord_aux (R : Set V) (B : V → Prop) {x v : V} (P : G.Walk x v) :
    v ∈ R → B v → ∀ {u : V} (Q : G.Walk u x), u ∈ R → ¬ B u →
      (∀ z ∈ Q.support, z ∈ R → z = u ∨ z = x) →
      ∃ a b : V, a ∈ R ∧ b ∈ R ∧ (B a ↔ ¬ B b) ∧
        ∃ S : G.Walk a b, S.IsPath ∧ (∀ z ∈ S.support, z ∈ Q.support ∨ z ∈ P.support) ∧
          ∀ z ∈ S.support, z ∈ R → z = a ∨ z = b := by
  induction P with
  | nil =>
    intro hvR hBv u Q huR hBu hQ
    rename_i x
    refine ⟨u, x, huR, hvR, by simp [hBu, hBv], Q.bypass, Q.bypass_isPath, fun z hz => ?_, fun z hz hzR => ?_⟩
    · exact Or.inl (Q.support_bypass_subset_support hz)
    · exact hQ z (Q.support_bypass_subset_support hz) hzR
  | @cons x w v h P' ih =>
    intro hvR hBv u Q huR hBu hQ
    by_cases hx : x ∈ R ∧ x ≠ u
    · by_cases hBx : B x
      · refine ⟨u, x, huR, hx.1, by simp [hBu, hBx], Q.bypass, Q.bypass_isPath, fun z hz => ?_,
          fun z hz hzR => ?_⟩
        · exact Or.inl (Q.support_bypass_subset_support hz)
        · exact hQ z (Q.support_bypass_subset_support hz) hzR
      · obtain ⟨a, b, ha, hb, hab, S, hS, hsub, hR⟩ :=
          ih hvR hBv (Q := SimpleGraph.Walk.cons h SimpleGraph.Walk.nil) hx.1 hBx (by
            intro z hz _
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            exact hz)
        refine ⟨a, b, ha, hb, hab, S, hS, fun z hz => Or.inr ?_, hR⟩
        rcases hsub z hz with hz' | hz'
        · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz'
          rcases hz' with rfl | rfl
          · simp
          · exact List.mem_cons_of_mem _ P'.start_mem_support
        · exact List.mem_cons_of_mem _ hz'
    · obtain ⟨a, b, ha, hb, hab, S, hS, hsub, hR⟩ :=
        ih hvR hBv (Q := Q.concat h) huR hBu (by
          intro z hz hzR
          rw [SimpleGraph.Walk.support_concat, List.mem_append,
            List.mem_singleton] at hz
          rcases hz with hz | rfl
          · rcases hQ z hz hzR with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inl (by_contra fun hne => hx ⟨hzR, hne⟩)
          · exact Or.inr rfl)
      refine ⟨a, b, ha, hb, hab, S, hS, fun z hz => ?_, hR⟩
      rcases hsub z hz with hz' | hz'
      · rw [SimpleGraph.Walk.support_concat, List.mem_append,
          List.mem_singleton] at hz'
        rcases hz' with hz' | rfl
        · exact Or.inl hz'
        · exact Or.inr (List.mem_cons_of_mem _ P'.start_mem_support)
      · exact Or.inr (List.mem_cons_of_mem _ hz')

/-- A walk from a marked vertex outside `B` to a marked vertex in `B` contains a simple sub-path between two marked
vertices, exactly one of which lies in `B`, whose support lies in that of the walk and which meets the marked set only
at its two ends. -/
theorem exists_chord (R : Set V) (B : V → Prop) {u v : V} (P : G.Walk u v) (huR : u ∈ R) (hvR : v ∈ R)
    (hBu : ¬ B u) (hBv : B v) :
    ∃ a b : V, a ∈ R ∧ b ∈ R ∧ (B a ↔ ¬ B b) ∧
      ∃ S : G.Walk a b, S.IsPath ∧ (∀ z ∈ S.support, z ∈ P.support) ∧
        ∀ z ∈ S.support, z ∈ R → z = a ∨ z = b := by
  obtain ⟨a, b, ha, hb, hab, S, hS, hsub, hR⟩ :=
    exists_chord_aux R B P hvR hBv (Q := SimpleGraph.Walk.nil) huR hBu (by
      intro z hz _
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      exact Or.inl hz)
  refine ⟨a, b, ha, hb, hab, S, hS, fun z hz => ?_, hR⟩
  rcases hsub z hz with hz' | hz'
  · simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz'
    subst hz'
    exact P.start_mem_support
  · exact hz'

end AhlbergHoffman.Ordinary
