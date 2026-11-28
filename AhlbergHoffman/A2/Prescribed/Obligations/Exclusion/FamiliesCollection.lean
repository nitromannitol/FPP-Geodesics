/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Obligations.Calibration.BusemannField

/-!
# Two coalescing families form a collection of ends
Part II, Section 5.1; Part III, Section 4.3 ("include the two families with H({u}) in the square comparison").
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Two coalescing families form a collection of ends** (Part II, Section 5.1; Part III, Section 4.3). For two covariant
coalescing families `G₁, G₂` there are Busemann fields `B i` such that `i ↦ G₁` (even `i`), `i ↦ G₂` (odd `i`) is a
measurably enumerated covariant collection of represented ends. -/
theorem exists_endCollection_of_coalescingFamilies (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (G₁ G₂ : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (h₁ : IsCoalescingFamily P G₁)
    (h₂ : IsCoalescingFamily P G₂) :
    ∃ B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ,
      IsEndCollection P (fun i => if i % 2 = 0 then G₁ else G₂) B := by
  obtain ⟨b₁, hb₁m, hb₁B, -⟩ := AhlbergHoffman.A2.Faces.exists_busemann_field P hP G₁ h₁
  obtain ⟨b₂, hb₂m, hb₂B, -⟩ := AhlbergHoffman.A2.Faces.exists_busemann_field P hP G₂ h₂
  obtain ⟨hm₁, hr₁, hcov₁, hco₁⟩ := h₁
  obtain ⟨hm₂, hr₂, hcov₂, hco₂⟩ := h₂
  refine ⟨fun i => if i % 2 = 0 then b₁ else b₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i % 2 = 0
    · simpa only [hi, ↓reduceIte] using hm₁
    · simpa only [hi, ↓reduceIte] using hm₂
  · intro i x y
    by_cases hi : i % 2 = 0
    · simpa only [hi, ↓reduceIte] using hb₁m x y
    · simpa only [hi, ↓reduceIte] using hb₂m x y
  · filter_upwards [hr₁, hco₁, hb₁B, hr₂, hco₂, hb₂B] with ω r₁ c₁ B₁ r₂ c₂ B₂ i
    by_cases hi : i % 2 = 0
    · simp only [hi, ↓reduceIte]
      exact ⟨⟨r₁, c₁⟩, B₁⟩
    · simp only [hi, ↓reduceIte]
      exact ⟨⟨r₂, c₂⟩, B₂⟩
  · filter_upwards [hcov₁, hcov₂] with ω c₁ c₂ z i
    refine ⟨i, fun x k => ?_⟩
    by_cases hi : i % 2 = 0
    · simp only [hi, ↓reduceIte]
      exact congrFun (c₁ x z) k
    · simp only [hi, ↓reduceIte]
      exact congrFun (c₂ x z) k
  · filter_upwards [hcov₁, hcov₂] with ω c₁ c₂ z j
    refine ⟨j, fun x k => ?_⟩
    by_cases hj : j % 2 = 0
    · simp only [hj, ↓reduceIte]
      exact congrFun (c₁ x z) k
    · simp only [hj, ↓reduceIte]
      exact congrFun (c₂ x z) k

end AhlbergHoffman.A2.Prescribed
