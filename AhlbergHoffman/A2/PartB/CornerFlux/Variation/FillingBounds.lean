/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Filling
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Affine filling retains Lipschitz constants and coordinate variation -/

@[expose] public section

open Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.A2.PartB.CornerFlux

theorem fillScalar_add (K : Set ℝ) (f g : ℝ → ℝ) (a b t : ℝ) :
    fillScalar K (fun r => f r + g r) a b t =
      fillScalar K f a b t + fillScalar K g a b t := by
  simpa only [one_mul] using fillScalar_linear K f g a b 1 1 t

theorem fillScalar_sub (K : Set ℝ) (f g : ℝ → ℝ) (a b t : ℝ) :
    fillScalar K (fun r => f r - g r) a b t =
      fillScalar K f a b t - fillScalar K g a b t := by
  simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using fillScalar_linear K f g a b 1 (-1) t

theorem fillScalar_const_mul_id {K : Set ℝ} (hK : IsClosed K) {a b t : ℝ}
    (ha : a ∈ K) (hb : b ∈ K) (ht : t ∈ Icc a b) (C : ℝ) :
    fillScalar K (fun r => C * r) a b t = C * t := by
  simpa only [id_eq, zero_mul, add_zero, fillScalar_id hK ha hb ht] using
    fillScalar_linear K id id a b C 0 t

/-- If increments of `v` dominate the variation of `f` on the closed set,
their affine fillings have exactly the same domination property. -/
theorem fillScalar_increment_bound {K : Set ℝ} (hK : IsClosed K)
    {f v : ℝ → ℝ} {a b : ℝ} (ha : a ∈ K) (hb : b ∈ K)
    (hinc : ∀ x ∈ K, ∀ y ∈ K, x ≤ y → |f y - f x| ≤ v y - v x)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    |fillScalar K f a b y - fillScalar K f a b x| ≤
      fillScalar K v a b y - fillScalar K v a b x := by
  have hp : MonotoneOn (fun t => v t + f t) K := by
    intro x hx y hy hxy
    have h := (abs_le.mp (hinc x hx y hy hxy)).1
    linarith only [h]
  have hm : MonotoneOn (fun t => v t - f t) K := by
    intro x hx y hy hxy
    have h := (abs_le.mp (hinc x hx y hy hxy)).2
    linarith only [h]
  have hp' := monotoneOn_fillScalar hK ha hb hp hx hy hxy
  have hm' := monotoneOn_fillScalar hK ha hb hm hx hy hxy
  rw [fillScalar_add, fillScalar_add] at hp'
  rw [fillScalar_sub, fillScalar_sub] at hm'
  exact abs_le.mpr ⟨by linarith only [hp'], by linarith only [hm']⟩

/-- The original Lipschitz constant is retained throughout the filled interval. -/
theorem lipschitzOnWith_fillScalar {K : Set ℝ} (hK : IsClosed K)
    {f : ℝ → ℝ} {a b : ℝ} (ha : a ∈ K) (hb : b ∈ K) {C : ℝ≥0}
    (hf : LipschitzOnWith C f K) : LipschitzOnWith C (fillScalar K f a b) (Icc a b) := by
  have hinc (x : ℝ) (hx : x ∈ K) (y : ℝ) (hy : y ∈ K) (hxy : x ≤ y) :
      |f y - f x| ≤ (C : ℝ) * y - C * x := by
    simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy), mul_sub] using
      hf.dist_le_mul y hy x hx
  have hfill {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      |fillScalar K f a b y - fillScalar K f a b x| ≤ (C : ℝ) * y - C * x := by
    have h := fillScalar_increment_bound hK ha hb hinc hx hy hxy
    rwa [fillScalar_const_mul_id hK ha hb hy, fillScalar_const_mul_id hK ha hb hx] at h
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · have h := hfill hx hy hxy
    simpa only [Real.dist_eq, abs_sub_comm (fillScalar K f a b x),
      abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, mul_sub] using h
  · have h := hfill hy hx hyx
    simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx), mul_sub] using h

theorem eVariationOn_le_of_increment_bound {f v : ℝ → ℝ} {a b : ℝ}
    (hinc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → |f y - f x| ≤ v y - v x) :
    eVariationOn f (Icc a b) ≤ ENNReal.ofReal (v b - v a) := by
  have hmono : MonotoneOn v (Icc a b) := by
    intro x hx y hy hxy
    exact sub_nonneg.mp ((abs_nonneg _).trans (hinc x hx y hy hxy))
  apply iSup_le
  rintro ⟨n, u, hum, hus⟩
  have hab : a ≤ b := (hus 0).1.trans (hus 0).2
  calc
    _ ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (v (u (i + 1)) - v (u i)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (hinc _ (hus i) _ (hus (i + 1)) (hum (Nat.le_succ i)))
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, (v (u (i + 1)) - v (u i))) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      exact fun i _ => sub_nonneg.mpr (hmono (hus i) (hus (i + 1)) (hum (Nat.le_succ i)))
    _ = ENNReal.ofReal (v (u n) - v (u 0)) := by rw [Finset.sum_range_sub (fun i => v (u i))]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (sub_le_sub
      (hmono (hus n) ⟨hab, le_rfl⟩ (hus n).2)
      (hmono ⟨le_rfl, hab⟩ (hus 0) (hus 0).1))

/-- Affine filling adds no scalar coordinate variation. -/
theorem eVariationOn_fillScalar_le {K : Set ℝ} (hK : IsClosed K)
    {f : ℝ → ℝ} {a b : ℝ} (ha : a ∈ K) (hb : b ∈ K) (hbound : K ⊆ Icc a b)
    (hf : BoundedVariationOn f K) :
    eVariationOn (fillScalar K f a b) (Icc a b) ≤ eVariationOn f K := by
  have hinc (x : ℝ) (hx : x ∈ K) (y : ℝ) (hy : y ∈ K) (hxy : x ≤ y) :
      |f y - f x| ≤ variationOnFromTo f K a y - variationOnFromTo f K a x :=
    variationOnFromTo.abs_sub_le_sub_of_le hf.locallyBoundedVariationOn ha hx hy hxy
  have hfill := eVariationOn_le_of_increment_bound
    (fun x hx y hy hxy => fillScalar_increment_bound hK ha hb
      hinc hx hy hxy)
  have hab : a ≤ b := (hbound ha).2
  rw [fillScalar_eq_of_mem hb (hbound hb), fillScalar_eq_of_mem ha (hbound ha),
    variationOnFromTo.self, sub_zero, variationOnFromTo.eq_of_le _ _ hab,
    inter_eq_left.mpr hbound, ENNReal.ofReal_toReal hf] at hfill
  exact hfill

/-- Restricting the filled coordinate back to the closed set gives the reverse
inequality, so affine filling preserves its variation exactly. -/
theorem eVariationOn_fillScalar_eq {K : Set ℝ} (hK : IsClosed K)
    {f : ℝ → ℝ} {a b : ℝ} (ha : a ∈ K) (hb : b ∈ K) (hbound : K ⊆ Icc a b)
    (hf : BoundedVariationOn f K) :
    eVariationOn (fillScalar K f a b) (Icc a b) = eVariationOn f K := by
  apply le_antisymm (eVariationOn_fillScalar_le hK ha hb hbound hf)
  calc
    _ = eVariationOn (fillScalar K f a b) K :=
      eVariationOn.eq_of_eqOn (fun t ht => (fillScalar_eq_of_mem ht (hbound ht)).symm)
    _ ≤ _ := eVariationOn.mono _ hbound

theorem lipschitzOnWith_fillCocycle_coordinate {K : Set ℝ} (hK : IsClosed K)
    {F : ℝ → Cocycle} {a b : ℝ} (ha : a ∈ K) (hb : b ∈ K)
    {C : ℝ≥0} (x y : Vertex) (hf : LipschitzOnWith C (fun t => F t x y) K) :
    LipschitzOnWith C (fun t => fillCocycle K F a b t x y) (Icc a b) := by
  simpa only [fillCocycle_apply] using lipschitzOnWith_fillScalar hK ha hb hf

theorem eVariationOn_fillCocycle_coordinate {K : Set ℝ} (hK : IsClosed K)
    {F : ℝ → Cocycle} {a b : ℝ} (ha : a ∈ K) (hb : b ∈ K) (hbound : K ⊆ Icc a b)
    (x y : Vertex) (hf : BoundedVariationOn (fun t => F t x y) K) :
    eVariationOn (fun t => fillCocycle K F a b t x y) (Icc a b) =
      eVariationOn (fun t => F t x y) K := by
  simpa only [fillCocycle_apply] using eVariationOn_fillScalar_eq hK ha hb hbound hf

end AhlbergHoffman.A2.PartB.CornerFlux
