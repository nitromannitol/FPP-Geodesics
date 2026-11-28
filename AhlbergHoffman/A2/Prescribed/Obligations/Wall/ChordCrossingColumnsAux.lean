/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Data.Int.Interval
public import AhlbergHoffman.Infra.Planar.Winding
public import AhlbergHoffman.Infra.Planar.LineWinding

public section

open SimpleGraph Set

namespace AhlbergHoffman.A2.Prescribed

@[expose] def chordLineWalk (ℓ : ℤ → ℤ × ℤ) (hℓ : Planar.IsLine Planar.squareLattice ℓ)
    (a b : ℤ) (hab : a ≤ b) : Planar.squareLattice.Walk (ℓ a) (ℓ b) :=
  (Planar.seqWalk (fun n : ℕ => ℓ (a + n))
    (fun n => by simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hℓ.adj (a + n))
    0 (b - a).toNat).copy (by simp) (by congr 1; omega)

lemma chordLineWalk_support (ℓ : ℤ → ℤ × ℤ)
    (hℓ : Planar.IsLine Planar.squareLattice ℓ) (a b : ℤ) (hab : a ≤ b) (v : ℤ × ℤ) :
    v ∈ (chordLineWalk ℓ hℓ a b hab).support ↔ ∃ n, a ≤ n ∧ n ≤ b ∧ ℓ n = v := by
  rw [chordLineWalk, Walk.support_copy, Planar.mem_support_seqWalk_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨a + ↑(0 + j), by omega, by omega, rfl⟩
  · rintro ⟨n, hn, hn', rfl⟩
    exact ⟨(n - a).toNat, by omega, by congr 1; omega⟩

lemma chordLineWalk_length (ℓ : ℤ → ℤ × ℤ)
    (hℓ : Planar.IsLine Planar.squareLattice ℓ) (a b : ℤ) (hab : a ≤ b) :
    (chordLineWalk ℓ hℓ a b hab).length = (b - a).toNat := by
  rw [chordLineWalk, Walk.length_copy, Planar.length_seqWalk]

lemma chordLineWalk_isPath (ℓ : ℤ → ℤ × ℤ)
    (hℓ : Planar.IsLine Planar.squareLattice ℓ) (a b : ℤ) (hab : a ≤ b) :
    (chordLineWalk ℓ hℓ a b hab).IsPath := by
  apply (Walk.isPath_copy _ _ _).2
  apply Planar.isPath_seqWalk
  intro i _ j _ hij
  have := hℓ.injective hij
  omega

lemma chordLineWalk_dart (ℓ : ℤ → ℤ × ℤ)
    (hℓ : Planar.IsLine Planar.squareLattice ℓ) (a b : ℤ) (hab : a ≤ b)
    (n : ℤ) (han : a ≤ n) (hnb : n < b) :
    (ℓ n, ℓ (n + 1)) ∈ (chordLineWalk ℓ hℓ a b hab).darts.map (·.toProd) := by
  rw [chordLineWalk, Walk.darts_copy, Planar.darts_seqWalk]
  apply List.mem_map.2
  refine ⟨(n - a).toNat, List.mem_range.2 (by omega), ?_⟩
  dsimp
  congr 2 <;> omega

lemma chord_reverse_dart {u v a b : ℤ × ℤ} (w : Planar.squareLattice.Walk u v)
    (h : (a, b) ∈ w.darts.map (·.toProd)) :
    (b, a) ∈ w.reverse.darts.map (·.toProd) := by
  obtain ⟨d, hd, he⟩ := List.mem_map.1 h
  apply List.mem_map.2
  refine ⟨d.symm, ?_, ?_⟩
  · rw [Walk.darts_reverse, List.mem_reverse]
    exact List.mem_map.2 ⟨d, hd, rfl⟩
  · exact congrArg Prod.swap he

/-- The winding number vanishes on a line tail disjoint from a finite closed walk. -/
lemma chord_winding_tail (ℓ : ℤ → ℤ × ℤ)
    (hℓ : Planar.IsLine Planar.squareLattice ℓ) {u : ℤ × ℤ}
    (C : Planar.squareLattice.Walk u u) (t : ℤ)
    (ht : ∀ n, t ≤ n → ℓ n ∉ C.support) : Planar.winding C (ℓ t) = 0 := by
  have hf : ({v | v ∈ C.support} : Set (ℤ × ℤ)).Finite := List.finite_toSet _
  obtain ⟨a, ha⟩ := hf.bddBelow
  obtain ⟨b, hb⟩ := hf.bddAbove
  have hbox : ∀ v ∈ C.support, v ∈ Set.Icc a b := fun v hv => ⟨ha hv, hb hv⟩
  have hboxfin : (Set.Icc a b).Finite := by
    rw [Set.Icc_prod_eq]
    exact (Set.finite_Icc a.1 b.1).prod (Set.finite_Icc a.2 b.2)
  have hfin : (ℓ ⁻¹' Set.Icc a b).Finite := hboxfin.preimage hℓ.injective.injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  let n := max t (N + 1)
  have htn : t ≤ n := le_max_left _ _
  have hout : ℓ n ∉ Set.Icc a b := by
    intro h
    have := hN h
    have : N + 1 ≤ n := le_max_right _ _
    omega
  rw [Planar.winding_eq_of_walk C (chordLineWalk ℓ hℓ t n htn) (by
    intro v hv
    obtain ⟨j, hj, _, rfl⟩ := (chordLineWalk_support ℓ hℓ t n htn v).1 hv
    exact ht j hj)]
  exact Planar.winding_eq_zero_of_notMem_Icc C hbox hout

lemma chord_path_start_not_tail {u v : ℤ × ℤ} {w : Planar.squareLattice.Walk u v}
    (hw : w.IsPath) : u ∉ w.support.tail := by
  have h : (u :: w.support.tail).Nodup := by
    rw [w.cons_tail_support]
    exact hw.support_nodup
  exact (List.nodup_cons.1 h).1

lemma chord_cycle {ℓ : ℤ → ℤ × ℤ} (hℓ : Planar.IsLine Planar.squareLattice ℓ)
    {p p' : ℤ} (hpp' : p + 1 < p') (P : Planar.squareLattice.Walk (ℓ p) (ℓ p'))
    (hpath : P.IsPath)
    (hP : ∀ v ∈ P.support, v ∈ Set.range ℓ → v = ℓ p ∨ v = ℓ p') :
    (P.append (chordLineWalk ℓ hℓ p p' (by omega)).reverse).IsCycle := by
  apply hpath.isCycle_append (chordLineWalk_isPath ℓ hℓ p p' (by omega)).reverse
  · intro v hv hv'
    have hvP := List.mem_of_mem_tail hv
    have hvL := List.mem_of_mem_tail hv'
    rw [Walk.support_reverse, List.mem_reverse] at hvL
    obtain ⟨n, _, _, hn⟩ := (chordLineWalk_support ℓ hℓ p p' (by omega) v).1 hvL
    rcases hP v hvP ⟨n, hn⟩ with rfl | rfl
    · exact chord_path_start_not_tail hpath hv
    · exact chord_path_start_not_tail
        (chordLineWalk_isPath ℓ hℓ p p' (by omega)).reverse hv'
  · right
    rw [Walk.length_reverse, chordLineWalk_length]
    omega

lemma chord_cycle_support {ℓ : ℤ → ℤ × ℤ} (hℓ : Planar.IsLine Planar.squareLattice ℓ)
    {p p' : ℤ} (hpp' : p ≤ p') (P : Planar.squareLattice.Walk (ℓ p) (ℓ p'))
    (v : ℤ × ℤ) :
    v ∈ (P.append (chordLineWalk ℓ hℓ p p' hpp').reverse).support ↔
      v ∈ P.support ∨ ∃ n, p ≤ n ∧ n ≤ p' ∧ ℓ n = v := by
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse, chordLineWalk_support]

lemma chord_cycle_reverse_line_dart {ℓ : ℤ → ℤ × ℤ}
    (hℓ : Planar.IsLine Planar.squareLattice ℓ)
    {p p' : ℤ} (hpp' : p ≤ p') (P : Planar.squareLattice.Walk (ℓ p) (ℓ p'))
    (n : ℤ) (hpn : p ≤ n) (hnp' : n < p') :
    (ℓ (n + 1), ℓ n) ∈
      (P.append (chordLineWalk ℓ hℓ p p' hpp').reverse).darts.map (·.toProd) := by
  rw [Walk.darts_append, List.map_append, List.mem_append]
  exact Or.inr (chord_reverse_dart _ (chordLineWalk_dart ℓ hℓ p p' hpp' n hpn hnp'))

end AhlbergHoffman.A2.Prescribed

