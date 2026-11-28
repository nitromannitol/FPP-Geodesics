/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.RowLineAux.Velocity.Segments
public import AhlbergHoffman.A2.Statements.GeodesicLength
public import Mathlib.Data.Int.Interval

/-! # Linear bounds on the number of vertices of one bigeodesic in a box -/

@[expose] public section

open MeasureTheory Filter Set SimpleGraph
open scoped Topology

namespace AhlbergHoffman.A2.PartC.RowVelocity

/-- The event in A2 (vi), with the number of edges as the length convention. -/
def lengthEvent (C : ℝ) (n : ℕ) : Set Config :=
  {ω | ∀ x y : ℤ × ℤ, max |x.1| |x.2| ≤ n → max |y.1| |y.2| ≤ n →
    ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p → (p.length : ℝ) ≤ C * n}

theorem measurableSet_lengthEvent (C : ℝ) (n : ℕ) : MeasurableSet (lengthEvent C n) := by
  change MeasurableSet {ω | ∀ x y : ℤ × ℤ, _}
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun y => ?_
  refine MeasurableSet.iInter fun _hx => MeasurableSet.iInter fun _hy =>
    MeasurableSet.iInter fun p => MeasurableSet.iInter fun _hp => ?_
  have hg : MeasurableSet {ω | IsGeodesic ω p} :=
    measurableSet_eq_fun (Shape.measurable_walkCost p) (Shape.measurable_passageTime x y)
  exact hg.imp (MeasurableSet.const _)

/-- A finite subset of the line in the box is bounded by the length of the segment
between its first and last indices, plus one. The segment need not stay in the box. -/
theorem card_le_lengthEvent {ω : Config} (hω : IsMetricConfig ω)
    {ℓ : ℤ → ℤ × ℤ} (hℓ : IsBigeodesic ω ℓ) {C : ℝ} (hC : 0 ≤ C)
    {n : ℕ} (hn : ω ∈ lengthEvent C n) (S : Finset (ℤ × ℤ))
    (hS : ∀ x ∈ S, x ∈ range ℓ ∧ max |x.1| |x.2| ≤ (n : ℤ)) :
    (S.card : ℝ) ≤ C * n + 1 := by
  classical
  by_cases hne : S.Nonempty
  · let I : Finset ℤ := S.image (Function.invFun ℓ)
    have hI : I.Nonempty := hne.image _
    let a := I.min' hI
    let b := I.max' hI
    have ha : a ∈ I := Finset.min'_mem I hI
    have hb : b ∈ I := Finset.max'_mem I hI
    have hright : ∀ x ∈ S, ℓ (Function.invFun ℓ x) = x := by
      intro x hx
      exact Function.invFun_eq (hS x hx).1
    have hidx : ∀ k ∈ I, ℓ k ∈ S := by
      intro k hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hk
      rwa [hright x hx]
    have hab : a ≤ b := Finset.min'_le I b hb
    have hsub : S ⊆ (Finset.Icc a b).image ℓ := by
      intro x hx
      have hi : Function.invFun ℓ x ∈ I := Finset.mem_image_of_mem _ hx
      refine Finset.mem_image.2 ⟨Function.invFun ℓ x, ?_, hright x hx⟩
      exact Finset.mem_Icc.2 ⟨Finset.min'_le I _ hi, Finset.le_max' I _ hi⟩
    have hcard : S.card ≤ (Finset.Icc a b).card :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le)
    have hcardR : (S.card : ℝ) ≤ ((b - a).toNat : ℝ) + 1 := by
      have hi : (Finset.Icc a b).card = (b - a).toNat + 1 := by
        rw [Int.card_Icc]
        omega
      exact_mod_cast hi ▸ hcard
    have hlen := hn (ℓ a) (ℓ b) (hS _ (hidx a ha)).2 (hS _ (hidx b hb)).2
      (segment hℓ a b hab) (Glue.isPath_of_isGeodesic hω.1 (segment_isGeodesic hℓ a b hab))
      (segment_isGeodesic hℓ a b hab)
    rw [segment_length] at hlen
    linarith only [hcardR, hlen]
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty, Nat.cast_zero]
    exact add_nonneg (mul_nonneg hC (Nat.cast_nonneg n)) zero_le_one

end AhlbergHoffman.A2.PartC.RowVelocity
