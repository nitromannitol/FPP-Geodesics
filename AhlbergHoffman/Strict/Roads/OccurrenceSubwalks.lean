/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.FiniteRoutes
import AhlbergHoffman.Infra.Planar.Lattice

/-! # Contiguous portions retain their original occurrence intervals

This is an assertion about ordered
traversals, allowing repeated vertices. It will place the central crossing
inside the old bottom side before loop deletion.
-/

@[expose] public noncomputable section

open SimpleGraph

namespace AhlbergHoffman.Strict.Roads

open R415.P1 AhlbergHoffman.Planar

theorem occurrenceWalk_support (R : ParametrizedWalk) (a : ℤ) (m : ℕ) :
    (occurrenceWalk R a m).support =
      (List.range (m+1)).map (fun (j : ℕ) => R.1.1 (a+j)) := by
  simp only [occurrenceWalk, Walk.support_copy, support_seqWalk, zero_add]

theorem occurrenceWalk_isSubwalk_of_getVert (R : ParametrizedWalk)
    {x y : ℤ × ℤ} (p : grid.Walk x y) (a : ℤ)
    (hp : ∀ k ≤ p.length, p.getVert k = R.1.1 (a+k))
    (i : ℤ) (m : ℕ) (hai : a ≤ i) (him : i + m ≤ a + p.length) :
    (occurrenceWalk R i m).IsSubwalk p := by
  have hoff : ((i-a).toNat : ℤ) = i-a := Int.toNat_of_nonneg (by omega)
  rw [Walk.isSubwalk_iff_support_isInfix, occurrenceWalk_support]
  apply List.infix_iff_getElem?.mpr
  refine ⟨(i-a).toNat, ?_, ?_⟩
  · simp only [List.length_map, List.length_range, Walk.length_support]
    omega
  · intro k hk
    have hk' : k < m+1 := by simpa only [List.length_map, List.length_range] using hk
    have hkm : k ≤ m := by omega
    have hkp : k+(i-a).toNat ≤ p.length := by omega
    rw [List.getElem?_eq_getElem (by rw [Walk.length_support]; omega),
      ← Walk.getVert_eq_support_getElem p hkp, hp _ hkp, List.getElem_map, List.getElem_range]
    apply congrArg some
    apply congrArg R.1.1
    push_cast
    omega

theorem occurrenceSubwalk_parameters (R : ParametrizedWalk) (a : ℤ) (m : ℕ)
    {x y : ℤ × ℤ} {p : grid.Walk x y} (hp : p.IsSubwalk (occurrenceWalk R a m)) :
    ∃ j : ℕ, j+p.length ≤ m ∧
      ∀ k ≤ p.length, p.getVert k = R.1.1 (a+j+k) := by
  obtain ⟨s, t, he⟩ := hp
  refine ⟨s.length, ?_, ?_⟩
  · have hh := congrArg Walk.length he
    rw [occurrenceWalk_length, Walk.length_append, Walk.length_append] at hh
    omega
  · intro k hk
    have hjk : s.length+k ≤ m := by
      have hh := congrArg Walk.length he
      rw [occurrenceWalk_length, Walk.length_append, Walk.length_append] at hh
      omega
    have hget : (occurrenceWalk R a m).getVert (s.length+k) = p.getVert k := by
      rw [he, Walk.getVert_append', Walk.length_append,
        ite_eq_left (by omega), Walk.getVert_append,
        ite_eq_right (by omega), Nat.add_sub_cancel_left]
    rw [occurrenceWalk_getVert R a m _ hjk] at hget
    simpa only [Nat.cast_add, add_assoc] using hget.symm

end AhlbergHoffman.Strict.Roads
