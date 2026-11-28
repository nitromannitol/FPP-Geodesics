/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Rate.SkeletonBK
public import AhlbergHoffman.Strict.MI.Rate.Lattice

/-!
# Finite concatenations of walk portions

Portions retain their actual walks, so disjointness follows from the original path rather than
from independence.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Rate

/-- A finite walk together with its endpoints. -/
structure Portion where
  startVertex : ℤ × ℤ
  endVertex : ℤ × ℤ
  walk : grid.Walk startVertex endVertex

/-- A finite composable sequence of walk portions. -/
inductive WalkPieces : (ℤ × ℤ) → (ℤ × ℤ) → Type
  | nil (u) : WalkPieces u u
  | cons {u w v} (p : grid.Walk u w) (q : WalkPieces w v) : WalkPieces u v

namespace WalkPieces

def flatten {u v} : WalkPieces u v → grid.Walk u v
  | .nil _ => .nil
  | .cons p q => p.append q.flatten

def portions {u v} : WalkPieces u v → List Portion
  | .nil _ => []
  | .cons p q => ⟨_, _, p⟩ :: q.portions

def displacements {u v} (q : WalkPieces u v) : List (ℤ × ℤ) :=
  q.portions.map (fun p => p.endVertex - p.startVertex)

theorem sum_displacements {u v} (q : WalkPieces u v) : q.displacements.sum = v - u := by
  induction q with
  | nil u => simp [displacements, portions]
  | @cons u w v p q ih =>
    simp only [displacements, portions, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    abel

theorem cost_flatten {u v} (q : WalkPieces u v) (ω : Config) :
    (q.portions.map (fun p => (walkCost ω p.walk : ℝ))).sum = (walkCost ω q.flatten : ℝ) := by
  induction q with
  | nil u => simp [portions, flatten, walkCost]
  | cons p q ih => simp [portions, flatten, Glue.walkCost_append, ih]

theorem length_flatten {u v} (q : WalkPieces u v) :
    (q.portions.map (fun p => p.walk.length)).sum = q.flatten.length := by
  induction q with
  | nil u => rfl
  | cons p q ih => simp [portions, flatten, ih]

theorem mem_edgeList_flatten {u v} (q : WalkPieces u v) {p : Portion} (hp : p ∈ q.portions)
    {e : Edge} (he : e ∈ R418.edgeList p.walk) : e ∈ R418.edgeList q.flatten := by
  induction q with
  | nil u => simp [portions] at hp
  | cons p₀ q ih =>
    rcases List.mem_cons.1 hp with rfl | hp
    · simp only [flatten, R418.edgeList, SimpleGraph.Walk.darts_append, List.map_append]
      exact List.mem_append_left _ he
    · simp only [flatten, R418.edgeList, SimpleGraph.Walk.darts_append, List.map_append]
      exact List.mem_append_right _ (ih hp)

theorem pairwise_disjoint {u v} (q : WalkPieces u v) (h : (R418.edgeList q.flatten).Nodup) :
    q.portions.Pairwise (fun p p' => Disjoint (BK.walkEdges p.walk) (BK.walkEdges p'.walk)) := by
  induction q with
  | nil u => simp [portions]
  | cons p q ih =>
    have hsplit : (R418.edgeList p).Nodup ∧ (R418.edgeList q.flatten).Nodup ∧
        List.Disjoint (R418.edgeList p) (R418.edgeList q.flatten) := by
      simpa only [flatten, R418.edgeList, SimpleGraph.Walk.darts_append,
        List.map_append, List.nodup_append'] using h
    rw [portions, List.pairwise_cons]
    refine ⟨fun p' hp' => ?_, ih hsplit.2.1⟩
    rw [Finset.disjoint_left]
    intro e he he'
    exact hsplit.2.2 (List.mem_toFinset.1 he)
      (q.mem_edgeList_flatten hp' (List.mem_toFinset.1 he'))

theorem startVertex_get {u v} (q : WalkPieces u v) (i : Fin q.portions.length) :
    (q.portions.get i).startVertex = u + (q.displacements.take i.val).sum := by
  induction q with
  | nil u => exact Fin.elim0 i
  | @cons u w v p q ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [portions, displacements]
    · simpa only [portions, List.get_eq_getElem, List.getElem_cons_succ, displacements, List.map_cons,
        Fin.val_succ, List.take_succ_cons, List.sum_cons] using
        (ih j).trans (by abel : w + (q.displacements.take j.val).sum =
          u + ((w - u) + (q.displacements.take j.val).sum))

end WalkPieces

/-- Integer `ℓ∞` distance from the origin. -/
def latticeLinf (z : ℤ × ℤ) : ℕ := max z.1.natAbs z.2.natAbs

theorem latticeLinf_add_le (x y : ℤ × ℤ) : latticeLinf (x + y) ≤ latticeLinf x + latticeLinf y := by
  apply max_le
  · exact (Int.natAbs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (Int.natAbs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem latticeLinf_adj {u v : ℤ × ℤ} (h : grid.Adj u v) : latticeLinf (v - u) = 1 := by
  have h' : Planar.squareLattice.Adj u v := by rwa [← Glue.grid_eq_squareLattice]
  have hh := Planar.squareLattice_adj.1 h'
  have hh' : (v.1 - u.1).natAbs + (v.2 - u.2).natAbs = 1 := by
    have hsum : |v.1 - u.1| + |v.2 - u.2| = 1 := by simpa only [abs_sub_comm] using hh
    have hh : (((v.1 - u.1).natAbs + (v.2 - u.2).natAbs : ℕ) : ℤ) = 1 := by
      simpa only [Nat.cast_add, Int.natCast_natAbs] using hsum
    exact_mod_cast hh
  unfold latticeLinf
  simp only [Prod.fst_sub, Prod.snd_sub]
  omega

theorem latticeLinf_le_length {u v} (p : grid.Walk u v) : latticeLinf (v - u) ≤ p.length := by
  induction p with
  | nil => simp [latticeLinf]
  | @cons u w v h p ih =>
    have heq : v - u = (w - u) + (v - w) := by abel
    rw [heq]
    have hh := latticeLinf_add_le (w - u) (v - w)
    rw [latticeLinf_adj h] at hh
    exact hh.trans (by simpa only [SimpleGraph.Walk.length_cons] using
      (show 1 + latticeLinf (v - w) ≤ p.length + 1 by omega))

theorem latticeLinf_le_latticeL1 (z : ℤ × ℤ) : (latticeLinf z : ℝ) ≤ latticeL1 z := by
  simp only [latticeLinf, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs, latticeL1, planeL1, toPlane]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

theorem latticeL1_le_two_latticeLinf (z : ℤ × ℤ) : latticeL1 z ≤ 2 * latticeLinf z := by
  have h0 := (le_max_left z.1.natAbs z.2.natAbs)
  have h1 := (le_max_right z.1.natAbs z.2.natAbs)
  have hh : z.1.natAbs + z.2.natAbs ≤ 2 * latticeLinf z := by dsimp [latticeLinf]; omega
  have hh' : ((z.1.natAbs : ℕ) : ℝ) + z.2.natAbs ≤ 2 * (latticeLinf z : ℝ) := by exact_mod_cast hh
  change |(z.1 : ℝ)| + |(z.2 : ℝ)| ≤ _
  simpa only [Nat.cast_natAbs, Int.cast_abs] using hh'

/-- Successive first exits, with the actual remaining walk retained. -/
theorem exists_walkPieces {r : ℕ} (hr : 0 < r) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    ∃ (w : ℤ × ℤ) (q : WalkPieces u w) (tail : grid.Walk w v), q.flatten.append tail = p ∧
      (∀ part ∈ q.portions, latticeLinf (part.endVertex - part.startVertex) = r) ∧
      latticeLinf (v - w) < r := by
  classical
  generalize hN : p.length = N
  induction N using Nat.strong_induction_on generalizing u v with
  | _ N ih =>
    by_cases hex : ∃ n : ℕ, n ≤ p.length ∧ r ≤ latticeLinf (p.getVert n - u)
    · let k := Nat.find hex
      have hk : k ≤ p.length ∧ r ≤ latticeLinf (p.getVert k - u) := Nat.find_spec hex
      have hk0 : 0 < k := by
        by_contra h
        have heq : k = 0 := Nat.eq_zero_of_not_pos h
        rw [heq, SimpleGraph.Walk.getVert_zero, sub_self] at hk
        simp only [latticeLinf, Prod.fst_zero, Prod.snd_zero, Int.natAbs_zero, max_self] at hk
        omega
      have hprev : latticeLinf (p.getVert (k - 1) - u) < r := by
        by_contra h
        exact Nat.find_min hex (by omega : k - 1 < k) ⟨by omega, le_of_not_gt h⟩
      have hadj := p.adj_getVert_succ (i := k - 1) (by omega)
      rw [Nat.sub_add_cancel hk0] at hadj
      have hdist : latticeLinf (p.getVert k - u) = r := by
        have heq : p.getVert k - u = (p.getVert (k - 1) - u) +
            (p.getVert k - p.getVert (k - 1)) := by abel
        have hle := latticeLinf_add_le (p.getVert (k - 1) - u) (p.getVert k - p.getVert (k - 1))
        rw [← heq, latticeLinf_adj hadj] at hle
        omega
      have hdrop : (p.drop k).length < N := by rw [SimpleGraph.Walk.drop_length]; omega
      obtain ⟨w, q, tail, heq, hq, htail⟩ := ih _ hdrop (p.drop k) rfl
      refine ⟨w, .cons (p.take k) q, tail, ?_, ?_, htail⟩
      · change ((p.take k).append q.flatten).append tail = p
        rw [← SimpleGraph.Walk.append_assoc, heq, SimpleGraph.Walk.append_take_drop_eq]
      · intro part hpart
        rcases List.mem_cons.1 hpart with rfl | hpart
        · exact hdist
        · exact hq part hpart
    · refine ⟨u, .nil u, p, rfl, by simp [WalkPieces.portions], ?_⟩
      have h := not_exists.1 hex p.length
      rw [SimpleGraph.Walk.getVert_length] at h
      exact lt_of_not_ge (fun hv => h ⟨le_rfl, hv⟩)

end AhlbergHoffman.Strict.Rate
