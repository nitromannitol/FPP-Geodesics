/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Core.Arrows

/-!
# A sub-family of a collection that is almost surely nonempty is a collection
Part IV, Section 3; Part II, Section 5.2 (groups and their collections of increments translate with the weights); a possibly empty sub-collection is never stated as an `IsEndCollection`.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- **A sub-family of a collection that is almost surely nonempty is a collection** (Part IV, Section 3; Part II, Section 5.2). Let `(H, B)` be a measurably enumerated covariant collection of represented ends and `G i ω`
a measurable, covariant membership predicate that holds almost surely for some index. Then there is a collection
`(H', B')` whose members are, almost surely, exactly those of `(H, B)` with `G`, with repetitions allowed. -/
theorem exists_endCollection_of_subfamily (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hHB : IsEndCollection P H B) (G : ℕ → Config → Prop) (hGm : ∀ i, MeasurableSet {ω | G i ω})
    (hGc : ∀ᵐ ω ∂P, ∀ (z : ℤ × ℤ) (i j : ℕ),
      (∀ x k, H j (latticeShift z ω) x k = H i ω (x + z) k - z) → (G j (latticeShift z ω) ↔ G i ω))
    (hne : ∀ᵐ ω ∂P, ∃ i, G i ω) :
    ∃ (H' : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (B' : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ),
      IsEndCollection P H' B' ∧ ∀ᵐ ω ∂P,
        (∀ i, ∃ j, G j ω ∧ H' i ω = H j ω ∧ B' i ω = B j ω) ∧
        ∀ j, G j ω → ∃ i, H' i ω = H j ω ∧ B' i ω = B j ω := by
  classical
  obtain ⟨hH1, hB1, hH3, hH4, hH5⟩ := hHB
  -- almost surely `G` is nonempty at every lattice translate
  have hneShift : ∀ᵐ ω ∂P, ∀ z : ℤ × ℤ, ∃ i, G i (latticeShift z ω) := by
    rw [ae_all_iff]
    intro z
    exact (hP.ergodic.1 z).quasiMeasurePreserving.ae hne
  -- the least index of `G`, with junk value `0` when `G` is empty
  have hp : ∀ ω, ∃ n, (G n ω ∨ ∀ i, ¬ G i ω) := by
    intro ω
    by_cases h : ∃ i, G i ω
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, Or.inl hi⟩
    · exact ⟨0, Or.inr (not_exists.mp h)⟩
  have hpm : ∀ n, MeasurableSet {ω | G n ω ∨ ∀ i, ¬ G i ω} := by
    intro n
    have hset : {ω | G n ω ∨ ∀ i, ¬ G i ω} = {ω | G n ω} ∪ (⋃ i, {ω | G i ω})ᶜ := by
      ext ω
      simp
    rw [hset]
    exact (hGm n).union (MeasurableSet.iUnion hGm).compl
  have hj0 : ∀ ω, (∃ i, G i ω) → G (Nat.find (hp ω)) ω := by
    intro ω hω
    obtain ⟨i, hi⟩ := hω
    rcases Nat.find_spec (hp ω) with h | h
    · exact h
    · exact absurd hi (h i)
  obtain ⟨H', hH'⟩ : ∃ H' : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ, ∀ i ω,
      H' i ω = if G i ω then H i ω else H (Nat.find (hp ω)) ω :=
    ⟨fun i ω => if G i ω then H i ω else H (Nat.find (hp ω)) ω, fun _ _ => rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B' : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ, ∀ i ω,
      B' i ω = if G i ω then B i ω else B (Nat.find (hp ω)) ω :=
    ⟨fun i ω => if G i ω then B i ω else B (Nat.find (hp ω)) ω, fun _ _ => rfl⟩
  have hGH : ∀ i ω, G i ω → H' i ω = H i ω := by
    intro i ω h
    rw [hH']
    simp [h]
  have hGB : ∀ i ω, G i ω → B' i ω = B i ω := by
    intro i ω h
    rw [hB']
    simp [h]
  have hsel : ∀ ω, (∃ i, G i ω) →
      ∀ i, ∃ j, G j ω ∧ H' i ω = H j ω ∧ B' i ω = B j ω := by
    intro ω hω i
    by_cases hi : G i ω
    · exact ⟨i, hi, hGH i ω hi, hGB i ω hi⟩
    · refine ⟨Nat.find (hp ω), hj0 ω hω, ?_, ?_⟩
      · rw [hH']
        simp [hi]
      · rw [hB']
        simp [hi]
  refine ⟨H', B', ?_, ?_⟩
  · unfold IsEndCollection
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      have hm : Measurable fun ω => if G i ω then H i ω else H (Nat.find (hp ω)) ω :=
        Measurable.ite (hGm i) (hH1 i) (Measurable.find hH1 hpm hp)
      have hfun : H' i = fun ω => if G i ω then H i ω else H (Nat.find (hp ω)) ω :=
        funext (hH' i)
      rw [hfun]
      exact hm
    · intro i x y
      have hm : Measurable fun ω =>
          if G i ω then B i ω x y else B (Nat.find (hp ω)) ω x y :=
        Measurable.ite (hGm i) (hB1 i x y)
          (Measurable.find (f := fun n ω => B n ω x y) (fun n => hB1 n x y) hpm hp)
      have hfun : (fun ω => B' i ω x y) =
          fun ω => if G i ω then B i ω x y else B (Nat.find (hp ω)) ω x y := by
        funext ω
        rw [hB' i ω]
        by_cases h : G i ω <;> simp [h]
      rw [hfun]
      exact hm
    · filter_upwards [hH3, hne] with ω hω hneω
      intro i
      obtain ⟨j, -, hj1, hj2⟩ := hsel ω hneω i
      rw [hj1, hj2]
      exact hω j
    · filter_upwards [hH4, hne, hGc] with ω hω4 hneω hGω
      intro z i
      obtain ⟨i', hGi', hi'⟩ := hsel ω hneω i
      obtain ⟨j, hj⟩ := hω4 z i'
      have hGj : G j (latticeShift z ω) := (hGω z i' j hj).2 hGi'
      refine ⟨j, fun x k => ?_⟩
      rw [hGH j _ hGj, hi'.1]
      exact hj x k
    · filter_upwards [hH5, hneShift, hGc] with ω hω5 hneω hGω
      intro z j
      obtain ⟨j', hGj', hj'⟩ := hsel (latticeShift z ω) (hneω z) j
      obtain ⟨i, hi⟩ := hω5 z j'
      have hGi : G i ω := (hGω z i j' hi).1 hGj'
      refine ⟨i, fun x k => ?_⟩
      rw [hGH i ω hGi, hj'.1]
      exact hi x k
  · filter_upwards [hne] with ω hneω
    refine ⟨fun i => hsel ω hneω i, fun j hj => ⟨j, ?_, ?_⟩⟩
    · exact hGH j ω hj
    · exact hGB j ω hj

end AhlbergHoffman.A2.EndBoundary
