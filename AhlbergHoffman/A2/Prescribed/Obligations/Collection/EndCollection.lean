/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCoalescingFamily
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Prescribed.Core.DeletedDistance
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.EndCollectionAux

/-!
# The measurably enumerated covariant collection
Part III, Section 2 (lem:collection: "Run the construction at every feasible prefix at every site ... Translating permutes the countable indices").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- **The measurably enumerated covariant collection** (Part III, Section 2). Let `H₀ c` be, for each prefix `c`
at the origin, a Borel family of ends that is valid (represented at every vertex, starting with `c`, jointly a prefix limit along
one sequence tending to `F`) on every metric configuration satisfying an almost sure property `Cl` at which `c` is
feasible, where `F` is translation invariant. Conjugating by the lattice shifts gives a measurably enumerated
translation-covariant collection of ends (`IsEndCollection`), almost surely each member being a joint prefix limit along one
sequence of terminals tending to `F`, such that the member with index `ι x c` agrees with `c` from `x` whenever `c` is
feasible for the weights shifted by `x`. -/
theorem exists_endCollection_of_selector (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (F : Filter (ℤ × ℤ)) [F.NeBot] (hF : F ≤ cofinite)
    (hFshift : ∀ w : ℤ × ℤ, Filter.map (fun z : ℤ × ℤ => z + w) F = F)
    (T : ℕ → Set (ℤ × ℤ)) (hT : F.HasBasis (fun _ : ℕ => True) T)
    (Cl : Config → Prop) (hCl : ∀ᵐ ω ∂P, Cl ω)
    (H₀ : (Σ a : ℤ × ℤ, grid.Walk 0 a) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hH₀m : ∀ c y l, Measurable fun ω => H₀ c ω y l)
    (hH₀ : ∀ ω : Config, IsMetricConfig ω → Cl ω → ∀ c : Σ a : ℤ × ℤ, grid.Walk 0 a,
      (∃ᶠ z in F, ∃ p : grid.Walk 0 z, IsGeodesic ω p ∧ c.2.length < p.length ∧
        ∀ l ≤ c.2.length, p.getVert l = c.2.getVert l) →
      IsRepresentedEnd ω (H₀ c ω) ∧ (∀ l ≤ c.2.length, H₀ c ω 0 l = c.2.getVert l) ∧
        ∃ ζ : ℕ → ℤ × ℤ, Tendsto ζ atTop F ∧ ∀ (y : ℤ × ℤ) (m : ℕ), ∀ᶠ k in atTop,
          ∃ p : grid.Walk y (ζ k), IsGeodesic ω p ∧ m < p.length ∧
            ∀ l ≤ m, p.getVert l = H₀ c ω y l) :
    ∃ (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
      (ι : (ℤ × ℤ) → (Σ a : ℤ × ℤ, grid.Walk 0 a) → ℕ),
      IsEndCollection P H B ∧
      (∀ᵐ ω ∂P, ∀ i : ℕ, ∃ ζ : ℕ → ℤ × ℤ, Tendsto ζ atTop F ∧ ∀ (x : ℤ × ℤ) (m : ℕ),
        ∀ᶠ k in atTop, ∃ p : grid.Walk x (ζ k), IsGeodesic ω p ∧ m < p.length ∧
          ∀ l ≤ m, p.getVert l = H i ω x l) ∧
      ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (c : Σ a : ℤ × ℤ, grid.Walk 0 a),
        (∃ᶠ z in F, ∃ p : grid.Walk 0 z, IsGeodesic (latticeShift x ω) p ∧ c.2.length < p.length ∧
          ∀ l ≤ c.2.length, p.getVert l = c.2.getVert l) →
        ∀ l ≤ c.2.length, H (ι x c) ω x l = x + c.2.getVert l := by
  classical
  have hinv : IsTranslationInvariant P := hP.ergodic.1
  have : Nonempty ((ℤ × ℤ) × (Σ a : ℤ × ℤ, grid.Walk 0 a)) := ⟨(0, endCollTrivial)⟩
  obtain ⟨idx, hidx⟩ := exists_surjective_nat ((ℤ × ℤ) × (Σ a : ℤ × ℤ, grid.Walk 0 a))
  obtain ⟨ι, hι⟩ : ∃ ι : (ℤ × ℤ) → (Σ a : ℤ × ℤ, grid.Walk 0 a) → ℕ,
      ∀ x c, idx (ι x c) = (x, c) := ⟨fun x c => Function.surjInv hidx (x, c),
        fun x c => Function.surjInv_eq hidx (x, c)⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ, ∀ i ω y k,
      H i ω y k = endCollMember F H₀ (idx i).1 (idx i).2 ω y k := ⟨_, fun _ _ _ _ => rfl⟩
  have hHm : ∀ i, Measurable (H i) := fun i =>
    measurable_pi_iff.2 fun y => measurable_pi_iff.2 fun k => by
      simp only [hH]
      exact measurable_endCollMember F T hT H₀ hH₀m _ _ y k
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ, ∀ i, B i =
      endCollBusemann (fun ω => H i ω 0) := ⟨fun i => endCollBusemann (fun ω => H i ω 0),
        fun _ => rfl⟩
  have hgood : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ,
      IsMetricConfig (latticeShift x ω) ∧ Cl (latticeShift x ω) := by
    filter_upwards [ae_forall_latticeShift hinv (ae_isMetricConfig P hP),
      ae_forall_latticeShift hinv hCl] with ω h1 h2 x using ⟨h1 x, h2 x⟩
  have hvalid : ∀ᵐ ω ∂P, ∀ i, IsRepresentedEnd ω (H i ω) ∧
      (∃ ζ : ℕ → ℤ × ℤ, Tendsto ζ atTop F ∧ ∀ (y : ℤ × ℤ) (m : ℕ), ∀ᶠ k in atTop,
        ∃ p : grid.Walk y (ζ k), IsGeodesic ω p ∧ m < p.length ∧ ∀ l ≤ m, p.getVert l = H i ω y l) := by
    filter_upwards [hgood] with ω hω i
    have h := endCollMember_good hF hFshift hH₀ (hω (idx i).1).1 (hω (idx i).1).2 (idx i).2
    have hHi : H i ω = endCollMember F H₀ (idx i).1 (idx i).2 ω := by
      funext y k
      exact hH i ω y k
    rw [hHi]
    exact ⟨h.1, h.2.1⟩
  refine ⟨H, B, ι, ⟨hHm, fun i x y => ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hB i]
    exact measurable_endCollBusemann ((measurable_pi_apply (0 : ℤ × ℤ)).comp (hHm i)) x y
  · filter_upwards [hvalid] with ω hω i
    refine ⟨(hω i).1, ?_⟩
    rw [hB i]
    exact isBusemann_endCollBusemann (fun ω => H i ω 0) ((hω i).1.1 0).2
  · refine Filter.Eventually.of_forall fun ω z i => ⟨ι ((idx i).1 - z) (idx i).2, fun x k => ?_⟩
    rw [hH, hH, hι]
    exact endCollMember_shift_left F H₀ z (idx i).1 (idx i).2 ω x k
  · refine Filter.Eventually.of_forall fun ω z j => ⟨ι ((idx j).1 + z) (idx j).2, fun x k => ?_⟩
    rw [hH, hH, hι]
    exact endCollMember_shift_right F H₀ z (idx j).1 (idx j).2 ω x k
  · filter_upwards [hvalid] with ω hω i
    exact (hω i).2
  · filter_upwards [hgood] with ω hω x c hfe l hl
    have h := (endCollMember_good hF hFshift hH₀ (hω x).1 (hω x).2 c).2.2 hfe l hl
    rw [hH, hι]
    exact h

end AhlbergHoffman.A2.Prescribed
