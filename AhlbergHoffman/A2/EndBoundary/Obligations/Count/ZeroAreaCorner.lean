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
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ZeroAreaCornerAuxCollection
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ZeroAreaCornerAuxStrip
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.SubfamilyCollection
public import AhlbergHoffman.A2.Faces.Obligations.Area.ZeroArea

/-!
# Zero area for the ends directed to a fixed direction
Part II, Section 5.2; Part IV, Section 5.2 (eq:per-group for a prescribed corner: chord a + βb parallel to u; the group of ends directed to u as one collection).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- **Zero area for the ends directed to a fixed direction** (Part II, Section 5.2; Part IV, Section 5.2). Under
A2, let `(H, B)` be a measurably enumerated covariant collection of represented ends and `u` a unit vector. Almost surely
the face supremum `H_F` of the sub-collection of members whose set of accumulation directions is `{u}` vanishes on every
unit face. -/
theorem ae_faceSup_cornerGroup_eq_zero (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hHB : IsEndCollection P H B) (u : Plane) (hu : ‖u‖ = 1) :
    ∀ᵐ ω ∂P, ∀ c : ℤ × ℤ,
      faceSup ω (fun i : {i : ℕ // dir (H i ω 0) = {u}} => H i.1 ω) (fun i => B i.1 ω) (unitFace c) = 0 := by
  classical
  let G : ℕ → Config → Prop := fun i ω => dir (H i ω 0) = {u}
  have hGm : ∀ i, MeasurableSet {ω | G i ω} := by
    intro i
    exact (measurableSet_arm_events (fun ω => H i ω 0)
      (fun k => (measurable_pi_apply k).comp ((measurable_pi_apply 0).comp (hHB.1 i)))).1 u
  have hGc := cornerArea_covariant P hP H B hHB u
  let E : Set Config := {ω | ∃ i, G i ω}
  have hEm : MeasurableSet E := by
    have he : E = ⋃ i : ℕ, {ω | G i ω} := by ext ω; simp only [E, mem_ofPred_eq, mem_iUnion]
    rw [he]
    exact MeasurableSet.iUnion hGm
  have hEc : ∀ᵐ ω ∂P, ∀ z : ℤ × ℤ, latticeShift z ω ∈ E ↔ ω ∈ E := by
    filter_upwards [hGc, hHB.2.2.2.1, hHB.2.2.2.2] with ω hc hf hb z
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨i, hi⟩ := hb z j
      exact ⟨i, (hc z i j hi).mp hj⟩
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := hf z i
      exact ⟨j, (hc z i j hj).mpr hi⟩
  rcases cornerArea_dichotomy P hP E hEm hEc with hnull | hfull
  · filter_upwards [hnull] with ω hω c
    let : IsEmpty {i : ℕ // dir (H i ω 0) = {u}} :=
      ⟨fun i => hω ⟨i.1, i.2⟩⟩
    exact faceSup_of_isEmpty ω _ _ (unitFace c)
  · obtain ⟨H', B', hcol, hsame⟩ :=
      exists_endCollection_of_subfamily P hP H B hHB G hGm hGc hfull
    have hd : ∀ᵐ ω ∂P, ∀ i, dir (H' i ω 0) = {u} := by
      filter_upwards [hsame] with ω hω i
      obtain ⟨j, hj, he, -⟩ := hω.1 i
      rw [he]
      exact hj
    obtain ⟨a, ha, β, hβ, t, ht⟩ := cornerArea_chord u hu
    have hs := cornerArea_strip P hP μ hμ H' B' hcol u hd a ha β hβ t ht
    have hz := Faces.faceSup_eq_zero_of_strip P hP H' B' hcol a ha β hβ hs
    filter_upwards [hz, hsame] with ω hzero hω c
    apply le_antisymm ?_ zero_le
    rw [← hzero c]
    apply cornerArea_faceSup_le
    intro i
    exact hω.2 i.1 i.2

end AhlbergHoffman.A2.EndBoundary
