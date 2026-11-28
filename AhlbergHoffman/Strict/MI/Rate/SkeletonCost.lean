/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Rate.SkeletonProbability

/-!
# Costs of skeletons outside the bad event

The loss is the deterministic single-portion threshold plus the cost of the exceptional fraction.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Rate

namespace WalkPieces

def displacementFn {u v} (q : WalkPieces u v) (i : Fin q.portions.length) : ℤ × ℤ :=
  (q.portions.get i).endVertex - (q.portions.get i).startVertex

theorem ofFn_displacementFn {u v} (q : WalkPieces u v) :
    List.ofFn q.displacementFn = q.displacements := by
  exact List.ofFn_getElem_eq_map q.portions (fun p => p.endVertex - p.startVertex)

theorem sum_costFn {u v} (q : WalkPieces u v) (ω : Config) :
    (∑ i : Fin q.portions.length, (walkCost ω (q.portions.get i).walk : ℝ)) =
      (walkCost ω q.flatten : ℝ) := by
  have he := List.ofFn_getElem_eq_map q.portions (fun p => (walkCost ω p.walk : ℝ))
  rw [← List.sum_ofFn]
  simp only [List.get_eq_getElem]
  rw [he]
  exact q.cost_flatten ω

theorem sum_lengthFn {u v} (q : WalkPieces u v) :
    (∑ i : Fin q.portions.length, (q.portions.get i).walk.length) = q.flatten.length := by
  have he := List.ofFn_getElem_eq_map q.portions (fun p => p.walk.length)
  rw [← List.sum_ofFn]
  simp only [List.get_eq_getElem]
  rw [he]
  exact q.length_flatten

theorem sum_displacementFn {u v} (q : WalkPieces u v) :
    (∑ i : Fin q.portions.length, q.displacementFn i) = v - u := by
  rw [← List.sum_ofFn, q.ofFn_displacementFn, q.sum_displacements]

/-- Actual portions of a self-avoiding path provide the BK witnesses. -/
theorem bad_count_lt {v : ℤ × ℤ} (q : WalkPieces 0 v) (ω : Config)
    (hpath : q.flatten.IsPath) (S : Finset (ℤ × ℤ)) (g : (ℤ × ℤ) → ℝ) (t δ : ℝ)
    (hS : ∀ i, q.displacementFn i ∈ S)
    (hnot : ω ∉ badSkeletonEvent S g t δ q.portions.length) :
    ((Finset.univ.filter (fun i : Fin q.portions.length =>
      (walkCost ω (q.portions.get i).walk : ℝ) < g (q.displacementFn i) - t)).card : ℝ) <
        δ * q.portions.length := by
  classical
  let B := Finset.univ.filter (fun i : Fin q.portions.length =>
    (walkCost ω (q.portions.get i).walk : ℝ) < g (q.displacementFn i) - t)
  by_contra h
  have hk : ⌈δ * q.portions.length⌉₊ ≤ B.card := Nat.ceil_le.2 (le_of_not_gt h)
  obtain ⟨J, hJB, hJ⟩ := Finset.exists_subset_card_eq hk
  let y : Fin q.portions.length → S := fun i => ⟨q.displacementFn i, hS i⟩
  have hx (i : Fin q.portions.length) :
      (q.portions.get i).startVertex = skeletonStart (fun i => (y i).val) i := by
    rw [skeletonStart, show (fun i => (y i).val) = q.displacementFn from rfl,
      q.ofFn_displacementFn]
    simpa only [zero_add] using q.startVertex_get i
  have hy (i : Fin q.portions.length) :
      (q.portions.get i).endVertex = skeletonEnd (fun i => (y i).val) i := by
    unfold skeletonEnd
    change _ = skeletonStart (fun i => (y i).val) i + q.displacementFn i
    rw [← hx]
    dsimp [displacementFn]
    abel
  let p (i : J) := (q.portions.get i.val).walk.copy (hx i.val) (hy i.val)
  have he (i : J) : BK.walkEdges (p i) = BK.walkEdges (q.portions.get i.val).walk := by
    simp only [p, BK.walkEdges, R418.edgeList, SimpleGraph.Walk.darts_copy]
  have hpair := q.pairwise_disjoint (R418.edgeList_nodup hpath)
  have hdisj : Pairwise (fun i j : J => Disjoint (BK.walkEdges (p i)) (BK.walkEdges (p j))) := by
    intro i j hij
    rw [he, he]
    have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact List.pairwise_iff_get.1 hpair i.val j.val hlt
    · exact (List.pairwise_iff_get.1 hpair j.val i.val hlt).symm
  apply hnot
  apply mem_iUnion.2 ⟨y, ?_⟩
  refine ⟨J, hJ, p, hdisj, fun i => ?_⟩
  rw [show (walkCost ω (p i) : ℝ) = (walkCost ω (q.portions.get i.val).walk : ℝ) from
    congrArg NNReal.toReal (Glue.walkCost_copy ω _ _ _)]
  exact (Finset.mem_filter.1 (hJB i.property)).2

/-- Few bad portions imply the total mean-cost estimate. -/
theorem sum_mean_le {v : ℤ × ℤ} (q : WalkPieces 0 v) (ω : Config)
    (hpath : q.flatten.IsPath) (S : Finset (ℤ × ℤ)) (g : (ℤ × ℤ) → ℝ)
    {t δ B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hS : ∀ i, q.displacementFn i ∈ S) (hg : ∀ y ∈ S, g y ≤ B)
    (hnot : ω ∉ badSkeletonEvent S g t δ q.portions.length) :
    (∑ i : Fin q.portions.length, g (q.displacementFn i)) ≤
      (walkCost ω q.flatten : ℝ) + (q.portions.length : ℝ) * (t + B * δ) := by
  classical
  let bad := Finset.univ.filter (fun i : Fin q.portions.length =>
    (walkCost ω (q.portions.get i).walk : ℝ) < g (q.displacementFn i) - t)
  have hcount : (bad.card : ℝ) < δ * q.portions.length := q.bad_count_lt ω hpath S g t δ hS hnot
  have hpoint (i : Fin q.portions.length) : g (q.displacementFn i) ≤
      (walkCost ω (q.portions.get i).walk : ℝ) + t + if i ∈ bad then B else 0 := by
    by_cases hi : i ∈ bad
    · simp only [hi, ite_true]
      have hT : 0 ≤ (walkCost ω (q.portions.get i).walk : ℝ) := NNReal.coe_nonneg _
      linarith only [hg _ (hS i), ht, hT]
    · simp only [hi, ite_false, add_zero]
      have hi' : ¬ (walkCost ω (q.portions.get i).walk : ℝ) < g (q.displacementFn i) - t := by
        simpa only [bad, Finset.mem_filter, Finset.mem_univ, true_and] using hi
      linarith only [le_of_not_gt hi']
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  have hind : (∑ i : Fin q.portions.length, if i ∈ bad then B else 0) = (bad.card : ℝ) * B := by
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  simp only [Finset.sum_add_distrib, q.sum_costFn, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hind] at hsum
  have hbad := mul_le_mul_of_nonneg_right hcount.le hB
  linarith only [hsum, hbad]

end WalkPieces

end AhlbergHoffman.Strict.Rate
