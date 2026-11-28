/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartB.TransferAux.Heavy

/-! # Finite annular walk segments (X3 S9) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- X3 S9: every finite walk crossing the annulus contains an annular segment. -/
theorem exists_annular_walk_segment {v w : ℤ × ℤ} (p : grid.Walk v w) {n : ℕ} (hn : 0 < n)
    (hv : max |v.1| |v.2| ≤ (n : ℤ)) (hw : 2 * (n : ℤ) ≤ max |w.1| |w.2|) :
    ∃ i J : ℕ, i < J ∧ J ≤ p.length ∧
      max |(p.getVert i).1| |(p.getVert i).2| = (n : ℤ) ∧
      max |(p.getVert J).1| |(p.getVert J).2| = 2 * (n : ℤ) ∧
      ∀ k, i ≤ k → k < J → ∀ e : Edge,
        s(p.getVert k, p.getVert (k + 1)) = (e : Sym2 (ℤ × ℤ)) →
          ¬ PartB.IsBoxEdge n e ∧ PartB.IsBoxEdge (2 * n) e := by
  classical
  let a : ℕ → ℤ := fun k => max |(p.getVert k).1| |(p.getVert k).2|
  have hstart : a 0 ≤ n := by simpa only [a, SimpleGraph.Walk.getVert_zero] using hv
  have hex : ∃ J, 2 * (n : ℤ) ≤ a J :=
    ⟨p.length, by simpa only [a, SimpleGraph.Walk.getVert_length] using hw⟩
  let J := Nat.find hex
  have hJ := Nat.find_spec hex
  have hJlen : J ≤ p.length := Nat.find_min' hex (by
    simpa only [a, SimpleGraph.Walk.getVert_length] using hw)
  have hsmall : ∀ k < J, a k < 2 * (n : ℤ) :=
    fun k hk => lt_of_not_ge (Nat.find_min hex hk)
  have hJpos : 0 < J := by
    by_contra h
    have hj0 : J = 0 := by omega
    change 2 * (n : ℤ) ≤ a J at hJ
    rw [hj0] at hJ
    omega
  have hJnorm : a J = 2 * (n : ℤ) := by
    have hprev := hsmall (J - 1) (by omega)
    have hadj := p.adj_getVert_succ (by omega : J - 1 < p.length)
    have hadj' : Planar.squareLattice.Adj (p.getVert (J - 1)) (p.getVert (J - 1 + 1)) := by
      simpa only [← Glue.grid_eq_squareLattice] using hadj
    rw [Planar.squareLattice_adj_iff] at hadj' 
    have hind : J - 1 + 1 = J := by omega
    rw [hind] at hadj'
    have hx := abs_lt.mp ((le_max_left _ _).trans_lt hprev)
    have hy := abs_lt.mp ((le_max_right _ _).trans_lt hprev)
    have hle : a J ≤ 2 * (n : ℤ) := by
      dsimp only [a]
      rw [max_le_iff, abs_le, abs_le]
      omega
    exact hle.antisymm hJ
  let i := Nat.findGreatest (fun k => a k ≤ n) J
  have hiJ : i ≤ J := Nat.findGreatest_le J
  have hi : a i ≤ n := Nat.findGreatest_spec (P := fun k => a k ≤ (n : ℤ)) (Nat.zero_le J) hstart
  have hiJ' : i < J := by
    by_contra h
    have hij : i = J := by omega
    rw [hij, hJnorm] at hi
    omega
  have hafter : ∀ k, i < k → k ≤ J → (n : ℤ) < a k := by
    intro k hik hk
    exact lt_of_not_ge (Nat.findGreatest_is_greatest hik hk)
  have hinorm : a i = n := by
    have hai := hafter (i + 1) (by omega) (by omega)
    have hadj := p.adj_getVert_succ (by omega : i < p.length)
    have hadj' : Planar.squareLattice.Adj (p.getVert i) (p.getVert (i + 1)) := by
      simpa only [← Glue.grid_eq_squareLattice] using hadj
    rw [Planar.squareLattice_adj_iff] at hadj' 
    have hx := abs_le.mp ((le_max_left _ _).trans hi)
    have hy := abs_le.mp ((le_max_right _ _).trans hi)
    have hnext : a (i + 1) ≤ a i + 1 := by
      have hx' := abs_le.mp (le_max_left |(p.getVert i).1| |(p.getVert i).2|)
      have hy' := abs_le.mp (le_max_right |(p.getVert i).1| |(p.getVert i).2|)
      dsimp only [a]
      rw [max_le_iff, abs_le, abs_le]
      omega
    omega
  refine ⟨i, J, hiJ', hJlen, hinorm, hJnorm, fun k hik hkJ e he => ?_⟩
  have hk : a k ≤ 2 * (n : ℤ) := (hsmall k hkJ).le
  have hk1 : a (k + 1) ≤ 2 * (n : ℤ) := by
    rcases lt_or_eq_of_le (by omega : k + 1 ≤ J) with hlt | heq
    · exact (hsmall _ hlt).le
    · rw [heq, hJnorm]
  constructor
  · intro hb
    have hm : p.getVert (k + 1) ∈ (e : Sym2 (ℤ × ℤ)) := by
      rw [← he]
      simp only [Sym2.mem_iff, or_true]
    exact (not_le_of_gt (hafter (k + 1) (by omega) (by omega))) (hb _ hm)
  · intro z hz
    rw [← he, Sym2.mem_iff] at hz
    push_cast
    rcases hz with rfl | rfl
    · exact hk
    · exact hk1

end AhlbergHoffman.A2.PartD
