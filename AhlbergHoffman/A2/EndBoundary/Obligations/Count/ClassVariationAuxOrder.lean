/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Obligations.Order.CcwInsertAux
public import AhlbergHoffman.A2.PartA.Obligations.Variation

/-!
# Sorting finite lists of distinct represented ends
-/

public section

open Set

namespace AhlbergHoffman.A2.EndBoundary

/-- Any finite list of pairwise distinct ray ends has a counterclockwise permutation. -/
lemma classVariation_exists_ccw_perm {α : Type*} {ω : Config} (hω : IsMetricConfig ω)
    (g : α → ℕ → ℤ × ℤ) (l : List α)
    (hg : ∀ a ∈ l, g a ∈ rays ω (g a 0))
    (hnc : l.Pairwise fun a b => ¬ Coalesce (g a) (g b)) :
    ∃ L : List α, L.Perm l ∧ IsCCWEndList (L.map g) := by
  induction l with
  | nil => exact ⟨[], List.Perm.refl _, IsCCWEndList.nil⟩
  | cons a l ih =>
    obtain ⟨L, hp, hL⟩ := ih (fun b hb => hg b (List.mem_cons_of_mem a hb))
      (List.pairwise_cons.mp hnc).2
    have hr : ∀ b ∈ L, g b ∈ rays ω (g b 0) := fun b hb =>
      hg b (List.mem_cons_of_mem a (hp.mem_iff.mp hb))
    have hne : ∀ b ∈ L, ¬ Coalesce (g a) (g b) := fun b hb =>
      (List.pairwise_cons.mp hnc).1 b (hp.mem_iff.mp hb)
    have hLfin : (L.map g).Pairwise fun h h' => (range h ∩ range h').Finite := by
      rw [List.pairwise_map]
      have hpw := (hp.pairwise_iff fun {a b} hn hc =>
        hn (Faces.ccwInsert_coalesce_symm hc)).mpr (List.pairwise_cons.mp hnc).2
      exact hpw.imp_of_mem fun {b c} hb hc hbc =>
        PartA.finite_range_inter_of_not_coalesce hω (hr b hb) (hr c hc) hbc
    obtain ⟨j, hj, _, hjccw⟩ := Faces.ccwInsert_exists (L.map g) (g a)
      (by simpa using fun b hb => Glue.isRay_planar hω.1 (hr b hb).2)
      (Glue.isRay_planar hω.1 (hg a List.mem_cons_self).2) hLfin
      (by
        intro h hh
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hh
        exact PartA.finite_range_inter_of_not_coalesce hω (hg a List.mem_cons_self)
          (hr b hb) (hne b hb)) hL
      (by simpa using hne)
    have hj' : j ≤ L.length := by simpa using hj
    refine ⟨L.insertIdx j a, (List.perm_insertIdx a L hj').trans (hp.cons a), ?_⟩
    simpa only [List.map_insertIdx] using hjccw

end AhlbergHoffman.A2.EndBoundary
