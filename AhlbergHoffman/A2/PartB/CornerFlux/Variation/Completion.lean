/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Closure
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Reparametrize

/-! # Continuous completion after variation reparametrization -/

@[expose] public section

open Set
open scoped NNReal

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- The selected cocycle table has a continuous completion with the exact
coordinate variations, including every jump retained by the parameter.
This is the completion on the closed selected set; affine filling of its
complementary intervals is a separate operation. -/
theorem exists_continuous_variation_reparametrization {α : Type*} [LinearOrder α]
    {ω : Config} {B : α → Cocycle} {s : Set α} {M : EdgeIndex → ℝ}
    (hM : ∀ e, 0 ≤ M e)
    (hbound : ∀ e, eVariationOn (fun q => edgeValue (B q) e) s ≤ ENNReal.ofReal (M e))
    (hsum : Summable (fun e => edgeCoeff e * M e))
    (hadd : ∀ x ∈ s, Additive (B x)) (hdom : ∀ x ∈ s, IsDominated ω (B x))
    {a : α} (ha : a ∈ s) :
    ∃ F : ℝ → Cocycle,
      (∀ x y, ∃ K : ℝ≥0, LipschitzWith K (fun t => F t x y)) ∧
      (∀ x ∈ s, F (variationParam B s a x) = B x) ∧
      (∀ t ∈ closure (variationParam B s a '' s), Additive (F t) ∧ IsDominated ω (F t)) ∧
      (∀ e, LipschitzOnWith
        ⟨(edgeCoeff e)⁻¹, inv_nonneg.mpr (edgeCoeff_pos e).le⟩
        (fun t => edgeValue (F t) e) (closure (variationParam B s a '' s))) ∧
      (∀ x y, eVariationOn (fun t => F t x y) (closure (variationParam B s a '' s)) =
        eVariationOn (fun q => B q x y) s) ∧
      ∀ x ∈ s, ∀ y ∈ s, ∀ u v,
        eVariationOn (fun t => F t u v)
          (variationParam B s a '' s ∩ Icc (variationParam B s a x) (variationParam B s a y)) =
          eVariationOn (fun q => B q u v) (s ∩ Icc x y) := by
  obtain ⟨D, hD, hDdom, hDlip, hDvar⟩ :=
    exists_variation_reparametrization hM hbound hsum hadd hdom ha
  have hdedge (e : EdgeIndex) (u v : ℝ)
      (hu : u ∈ variationParam B s a '' s) (hv : v ∈ variationParam B s a '' s) :
      |edgeValue (D u) e - edgeValue (D v) e| ≤ (edgeCoeff e)⁻¹ * |u - v| := by
    have h := (hDlip e).dist_le_mul u hu v hv
    change |edgeValue (D u) e - edgeValue (D v) e| ≤ (edgeCoeff e)⁻¹ * |u - v| at h
    exact h
  obtain ⟨F, hFlip, hFD, hFdom, hFedge⟩ := exists_continuous_cocycle_extension
    (fun t ht => (hDdom t ht).1) (fun t ht => (hDdom t ht).2) hdedge
  have hF (x : α) (hx : x ∈ s) : F (variationParam B s a x) = B x :=
    (hFD _ ⟨x, hx, rfl⟩).trans (hD x hx)
  refine ⟨F, hFlip, hF, hFdom, hFedge, ?_, ?_⟩
  · intro x y
    have heq : eVariationOn (fun t => F t x y) (variationParam B s a '' s) =
        eVariationOn (fun t => D t x y) (variationParam B s a '' s) :=
      eVariationOn.eq_of_eqOn (fun t ht => congrArg (fun C => C x y) (hFD t ht))
    apply le_antisymm
    · exact (eVariationOn_closure_le (hFlip x y).choose_spec.continuous.continuousOn).trans_eq
        (heq.trans (hDvar x y))
    · rw [← hDvar x y, ← heq]
      exact eVariationOn.mono _ subset_closure
  · intro x hx y hy u v
    rw [← eVariationOn.comp_inter_Icc_eq_of_monotoneOn (fun t => F t u v)
      (variationParam B s a) (monotoneOn_variationParam hM hbound hsum ha) hx hy]
    exact eVariationOn.eq_of_eqOn
      (fun q hq => congrArg (fun C => C u v) (hF q hq.1))

end AhlbergHoffman.A2.PartB.CornerFlux
