/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Current.Trans
public import AhlbergHoffman.A2.PartB.CornerFlux.Current.Meas
public import AhlbergHoffman.A2.PartB.CornerFlux.Current.Maps
public import AhlbergHoffman.A2.PartB.CornerFlux.Velocity

/-!
# The orbit-good set of the translated maps

`GoodAt ζ`: the translated profile law holds at `(ζ.ω, ζ.t)` for the four neighbour cells.  The
set of states all of whose forward and backward iterates are `GoodAt` is invariant, measurable and
of full measure for a finite invariant measure of the two maps.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartB.CornerFlux

open Contour CrossingState Cur

variable {L : Config → ℝ} {B : Config → ℝ → Cocycle}

/-- The four dual unit steps. -/
def stepSet : Set Plane :=
  {toPlane (0, -1), toPlane (1, 0), toPlane (0, 1), toPlane (-1, 0)}

/-- The translated profile law at the four neighbour cells. -/
def GoodAt (ζ : CrossingState L B) : Prop :=
  ∀ z : Vertex, toPlane z ∈ stepSet → TransAt L B z ζ.ω ζ.t

theorem neg_mem_stepSet {x : Plane} (hx : x ∈ stepSet) : -x ∈ stepSet := by
  simp only [stepSet, mem_insert_iff, mem_singleton_iff] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl
  · right; right; left; ext k; fin_cases k <;> simp [toPlane]
  · right; right; right; ext k; fin_cases k <;> simp [toPlane]
  · left; ext k; fin_cases k <;> simp [toPlane]
  · right; left; ext k; fin_cases k <;> simp [toPlane]

theorem toPlane_successor_q_mem {ζ : CrossingState L B} (h : ζ.q = 0) :
    toPlane (crossingSuccessor L B ζ).q ∈ stepSet := by
  rw [toPlane_successor_q, h]
  have : toPlane (0 : Vertex) = 0 := by ext k; fin_cases k <;> simp [toPlane]
  rw [this, zero_add]
  exact crossingDisplacement_mem ζ

theorem toPlane_predecessor_q_mem {ζ : CrossingState L B} (h : ζ.q = 0) :
    toPlane (crossingPredecessor L B ζ).q ∈ stepSet := by
  have h1 := toPlane_predecessor_q ζ
  rw [h] at h1
  have : toPlane (0 : Vertex) = 0 := by ext k; fin_cases k <;> simp [toPlane]
  rw [this] at h1
  have h2 : toPlane (crossingPredecessor L B ζ).q =
      -crossingDisplacement L B (crossingPredecessor L B ζ) := by
    rw [eq_neg_iff_add_eq_zero]; exact h1.symm
  rw [h2]
  exact neg_mem_stepSet (crossingDisplacement_mem _)

theorem measurableSet_goodAt
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    (hL : Measurable L) : MeasurableSet {ζ : CrossingState L B | GoodAt ζ} := by
  have hc : Measurable (fun ζ : CrossingState L B => (ζ.ω, ζ.t)) :=
    (coord_measurable (L := L) (B := B)).fst.prodMk (coord_measurable.snd.fst)
  have : {ζ : CrossingState L B | GoodAt ζ} =
      ⋂ z : Vertex, {ζ | toPlane z ∈ stepSet → TransAt L B z ζ.ω ζ.t} := by
    ext ζ; simp [GoodAt]
  rw [this]
  refine MeasurableSet.iInter fun z => ?_
  by_cases hz : toPlane z ∈ stepSet
  · simpa [hz] using (measurableSet_transAt hd hL z).preimage hc
  · simp [hz]

/-- The set of states all of whose forward and backward iterates of `S` and `R` lie in `G`. -/
def IterGood {X : Type*} (S R : X → X) (G : Set X) : Set X :=
  {ξ | ∀ n : ℕ, S^[n] ξ ∈ G ∧ R^[n] ξ ∈ G}

theorem iterGood_succ {X : Type*} {S R : X → X} {G Xs : Set X}
    (hR : ∀ ξ ∈ Xs, R (S ξ) = ξ) {ξ : X} (hξ : ξ ∈ Xs) (h : ξ ∈ IterGood S R G) :
    S ξ ∈ IterGood S R G := by
  intro n
  refine ⟨?_, ?_⟩
  · rw [← Function.iterate_succ_apply]; exact (h (n + 1)).1
  · cases n with
    | zero => exact (h 1).1
    | succ n => rw [Function.iterate_succ_apply, hR ξ hξ]; exact (h n).2

theorem iterGood_swap {X : Type*} {S R : X → X} {G : Set X} :
    IterGood R S G = IterGood S R G := by
  ext ξ; simp only [IterGood, Set.mem_ofPred_eq, and_comm]

theorem measurableSet_iterGood {X : Type*} [MeasurableSpace X] {S R : X → X} {G : Set X}
    (hS : Measurable S) (hR : Measurable R) (hG : MeasurableSet G) :
    MeasurableSet (IterGood S R G) := by
  have : IterGood S R G = (⋂ n : ℕ, S^[n] ⁻¹' G) ∩ ⋂ n : ℕ, R^[n] ⁻¹' G := by
    ext ξ; simp [IterGood, forall_and]
  rw [this]
  exact (MeasurableSet.iInter fun n => hS.iterate n hG).inter
    (MeasurableSet.iInter fun n => hR.iterate n hG)

theorem iterGood_compl_null {X : Type*} [MeasurableSpace X] {M : Measure X} {S R : X → X}
    {G : Set X} (hS : MeasurePreserving S M M) (hR : MeasurePreserving R M M)
    (hG : MeasurableSet G) (h0 : M Gᶜ = 0) : M (IterGood S R G)ᶜ = 0 := by
  have : (IterGood S R G)ᶜ ⊆ (⋃ n : ℕ, S^[n] ⁻¹' Gᶜ) ∪ ⋃ n : ℕ, R^[n] ⁻¹' Gᶜ := by
    intro ξ hξ
    simp only [IterGood, mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_and_or] at hξ
    obtain ⟨n, h | h⟩ := hξ
    · exact Or.inl (mem_iUnion.2 ⟨n, h⟩)
    · exact Or.inr (mem_iUnion.2 ⟨n, h⟩)
  refine measure_mono_null this (measure_union_null (measure_iUnion_null fun n => ?_)
    (measure_iUnion_null fun n => ?_))
  · rw [(hS.iterate n).measure_preimage hG.compl.nullMeasurableSet, h0]
  · rw [(hR.iterate n).measure_preimage hG.compl.nullMeasurableSet, h0]

end AhlbergHoffman.A2.PartB.CornerFlux
