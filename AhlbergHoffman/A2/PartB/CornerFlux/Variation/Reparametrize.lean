/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Parameter
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Factoring the selected cocycles through their variation parameter -/

@[expose] public section

open Set
open scoped NNReal

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- The cumulative variation parameter identifies exactly equal cocycle
values on its fibers. Its quotient retains every coordinate's variation and
the prescribed edge Lipschitz constants. -/
theorem exists_variation_reparametrization {α : Type*} [LinearOrder α]
    {ω : Config} {B : α → Cocycle} {s : Set α} {M : EdgeIndex → ℝ}
    (hM : ∀ e, 0 ≤ M e)
    (hbound : ∀ e, eVariationOn (fun q => edgeValue (B q) e) s ≤ ENNReal.ofReal (M e))
    (hsum : Summable (fun e => edgeCoeff e * M e))
    (hadd : ∀ x ∈ s, Additive (B x)) (hdom : ∀ x ∈ s, IsDominated ω (B x))
    {a : α} (ha : a ∈ s) :
    ∃ D : ℝ → Cocycle,
      (∀ x ∈ s, D (variationParam B s a x) = B x) ∧
      (∀ t ∈ variationParam B s a '' s, Additive (D t) ∧ IsDominated ω (D t)) ∧
      (∀ e, LipschitzOnWith
        ⟨(edgeCoeff e)⁻¹, inv_nonneg.mpr (edgeCoeff_pos e).le⟩
        (fun t => edgeValue (D t) e) (variationParam B s a '' s)) ∧
      ∀ x y, eVariationOn (fun t => D t x y) (variationParam B s a '' s) =
        eVariationOn (fun q => B q x y) s := by
  classical
  let f : s → ℝ := fun x => variationParam B s a x
  let C : s → Cocycle := fun x => B x
  have hf : C.FactorsThrough f := by
    intro x y heq
    exact eq_cocycle_of_variationParam_eq hM hbound hsum hadd ha x.2 y.2 heq
  let D : ℝ → Cocycle := Function.extend f C (fun _ _ _ => 0)
  have hD (x : α) (hx : x ∈ s) : D (variationParam B s a x) = B x :=
    hf.extend_apply _ ⟨x, hx⟩
  refine ⟨D, hD, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hD x hx]
    exact ⟨hadd x hx, hdom x hx⟩
  · intro e
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    change |edgeValue (D (variationParam B s a x)) e -
        edgeValue (D (variationParam B s a y)) e| ≤
      (edgeCoeff e)⁻¹ * |variationParam B s a x - variationParam B s a y|
    rw [hD x hx, hD y hy]
    exact abs_edge_sub_le_variationParam hM hbound hsum ha hx hy e
  · intro x y
    rw [← eVariationOn.comp_eq_of_monotoneOn (fun t => D t x y)
      (variationParam B s a) (monotoneOn_variationParam hM hbound hsum ha)]
    exact eVariationOn.eq_of_eqOn (fun q hq => congrArg (fun C => C x y) (hD q hq))

end AhlbergHoffman.A2.PartB.CornerFlux
