/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.CommonLattice
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Weighted cumulative variation

The definition is a sum of signed variations. Its summability and increment
formula are proved before using it as a parameter. The generic majorant below
is supplied by the coordinate bound of the circular variation estimate and the weighted passage-time budget.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- The source's cumulative weighted variation, with a base point in the ordered set. -/
noncomputable def variationParam {α : Type*} [LinearOrder α]
    (B : α → Cocycle) (s : Set α) (a t : α) : ℝ :=
  ∑' e : EdgeIndex, edgeCoeff e * variationOnFromTo (fun q => edgeValue (B q) e) s a t

@[simp] theorem variationParam_self {α : Type*} [LinearOrder α]
    (B : α → Cocycle) (s : Set α) (a : α) : variationParam B s a a = 0 := by
  simp only [variationParam, variationOnFromTo.self, mul_zero, tsum_zero]

section Bounds

variable {α : Type*} [LinearOrder α] {B : α → Cocycle} {s : Set α} {M : EdgeIndex → ℝ}
  (hM : ∀ e, 0 ≤ M e)
  (hbound : ∀ e, eVariationOn (fun q => edgeValue (B q) e) s ≤ ENNReal.ofReal (M e))
  (hsum : Summable (fun e => edgeCoeff e * M e))

include hbound in
/-- Every coordinate has bounded variation on the ordered selected set. -/
theorem boundedVariation_edge (e : EdgeIndex) :
    BoundedVariationOn (fun q => edgeValue (B q) e) s :=
  ne_of_lt ((hbound e).trans_lt ENNReal.ofReal_lt_top)

include hM hbound in
/-- The signed coordinate variation is bounded by the majorant from the circular variation estimate. -/
theorem abs_variationOnFromTo_le (e : EdgeIndex) (a t : α) :
    |variationOnFromTo (fun q => edgeValue (B q) e) s a t| ≤ M e := by
  apply (variationOnFromTo.abs_le_eVariationOn (boundedVariation_edge hbound e)).trans
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound e)
  simpa only [ENNReal.toReal_ofReal (hM e)] using h

include hM hbound hsum

/-- The parameter series is absolutely convergent. -/
theorem summable_weightedVariation (a t : α) :
    Summable (fun e => edgeCoeff e *
      variationOnFromTo (fun q => edgeValue (B q) e) s a t) := by
  apply hsum.of_norm_bounded
  intro e
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (edgeCoeff_pos e)]
  exact mul_le_mul_of_nonneg_left (abs_variationOnFromTo_le hM hbound e a t)
    (le_of_lt (edgeCoeff_pos e))

/-- Parameter increments are precisely sums of the variations between their endpoints. -/
theorem variationParam_sub {a x y : α} (ha : a ∈ s) (hx : x ∈ s) (hy : y ∈ s) :
    variationParam B s a y - variationParam B s a x =
      ∑' e : EdgeIndex, edgeCoeff e *
        variationOnFromTo (fun q => edgeValue (B q) e) s x y := by
  rw [variationParam, variationParam,
    ← (summable_weightedVariation hM hbound hsum a y).tsum_sub
      (summable_weightedVariation hM hbound hsum a x)]
  apply tsum_congr
  intro e
  rw [← mul_sub, variationOnFromTo.sub_right
    (boundedVariation_edge hbound e).locallyBoundedVariationOn ha hy hx]

/-- Weighted cumulative variation is nondecreasing in the selected order. -/
theorem monotoneOn_variationParam {a : α} (ha : a ∈ s) :
    MonotoneOn (variationParam B s a) s := by
  intro x hx y hy hxy
  apply sub_nonneg.mp
  rw [variationParam_sub hM hbound hsum ha hx hy]
  exact tsum_nonneg (fun e => mul_nonneg (le_of_lt (edgeCoeff_pos e))
    (variationOnFromTo.nonneg_of_le _ _ hxy))

/-- The parameter increment controls each edge-coordinate difference. -/
theorem edgeCoeff_mul_abs_sub_le_variationParam_sub {a x y : α}
    (ha : a ∈ s) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≤ y) (e : EdgeIndex) :
    edgeCoeff e * |edgeValue (B x) e - edgeValue (B y) e| ≤
      variationParam B s a y - variationParam B s a x := by
  have hv := (boundedVariation_edge hbound e).mono
    (inter_subset_left : s ∩ Icc x y ⊆ s)
  have hd : |edgeValue (B x) e - edgeValue (B y) e| ≤
      variationOnFromTo (fun q => edgeValue (B q) e) s x y := by
    rw [variationOnFromTo.eq_of_le _ _ hxy, ← Real.dist_eq]
    exact hv.dist_le ⟨hx, le_rfl, hxy⟩ ⟨hy, hxy, le_rfl⟩
  rw [variationParam_sub hM hbound hsum ha hx hy]
  apply (mul_le_mul_of_nonneg_left hd (le_of_lt (edgeCoeff_pos e))).trans
  exact (summable_weightedVariation hM hbound hsum x y).le_tsum e
    (fun i _ => mul_nonneg (le_of_lt (edgeCoeff_pos i))
      (variationOnFromTo.nonneg_of_le _ _ hxy))

/-- Every edge coordinate factors through cumulative variation with its specified
Lipschitz constant, independently of the order of the two arguments. -/
theorem abs_edge_sub_le_variationParam {a x y : α}
    (ha : a ∈ s) (hx : x ∈ s) (hy : y ∈ s) (e : EdgeIndex) :
    |edgeValue (B x) e - edgeValue (B y) e| ≤ (edgeCoeff e)⁻¹ *
      |variationParam B s a x - variationParam B s a y| := by
  have hordered {u v : α} (hu : u ∈ s) (hv : v ∈ s) (huv : u ≤ v) :
      |edgeValue (B u) e - edgeValue (B v) e| ≤ (edgeCoeff e)⁻¹ *
        |variationParam B s a u - variationParam B s a v| := by
    rw [inv_mul_eq_div]
    apply (le_div_iff₀ (edgeCoeff_pos e)).mpr
    rw [mul_comm]
    apply (edgeCoeff_mul_abs_sub_le_variationParam_sub hM hbound hsum ha hu hv huv e).trans
    rw [abs_sub_comm]
    exact le_abs_self _
  rcases le_total x y with hxy | hyx
  · exact hordered hx hy hxy
  · simpa only [abs_sub_comm] using hordered hy hx hyx

/-- Equal parameter values identify the entire additive cocycle, not just its edge values. -/
theorem eq_cocycle_of_variationParam_eq
    (hadd : ∀ t ∈ s, Additive (B t)) {a x y : α}
    (ha : a ∈ s) (hx : x ∈ s) (hy : y ∈ s)
    (heq : variationParam B s a x = variationParam B s a y) : B x = B y := by
  apply (hadd x hx).ext_edgeValue (hadd y hy)
  intro e
  have bound {u v : α} (hu : u ∈ s) (hv : v ∈ s) (huv : u ≤ v)
      (hparam : variationParam B s a u = variationParam B s a v) :
      edgeValue (B u) e = edgeValue (B v) e := by
    have h := edgeCoeff_mul_abs_sub_le_variationParam_sub hM hbound hsum ha hu hv huv e
    rw [hparam, sub_self] at h
    have habs : |edgeValue (B u) e - edgeValue (B v) e| ≤ 0 :=
      le_of_not_gt (fun hp => (not_lt_of_ge h) (mul_pos (edgeCoeff_pos e) hp))
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm habs (abs_nonneg _)))
  rcases le_total x y with hxy | hyx
  · exact bound hx hy hxy heq
  · exact (bound hy hx hyx heq.symm).symm

end Bounds

end AhlbergHoffman.A2.PartB.CornerFlux
