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

/-!
# Union of two collections of ends
Part II, Section 5.1; Part III, Sections 4.2 and 4.3 (finite unions and additional prescribed covariant families in the square comparison); Part IV, Section 2.1.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Union of two collections of ends** (Part II, Section 5.1; Part III, Section 4.2). Interleaving two measurably
enumerated covariant collections of represented ends (even indices from the first, odd from the second) is again one. -/
theorem isEndCollection_interleave (P : Measure Config)
    (H₁ H₂ : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (B₁ B₂ : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (h₁ : IsEndCollection P H₁ B₁) (h₂ : IsEndCollection P H₂ B₂) :
    IsEndCollection P (fun i => if i % 2 = 0 then H₁ (i / 2) else H₂ (i / 2))
      (fun i => if i % 2 = 0 then B₁ (i / 2) else B₂ (i / 2)) := by
  have e0 : ∀ m : ℕ, (2 * m) % 2 = 0 ∧ (2 * m) / 2 = m := fun m => ⟨by omega, by omega⟩
  have e1 : ∀ m : ℕ, ¬ ((2 * m + 1) % 2 = 0) ∧ (2 * m + 1) / 2 = m :=
    fun m => ⟨by omega, by omega⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := h₁
  obtain ⟨b1, b2, b3, b4, b5⟩ := h₂
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i % 2 = 0
    · simpa [hi] using a1 (i / 2)
    · simpa [hi] using b1 (i / 2)
  · intro i x y
    by_cases hi : i % 2 = 0
    · simpa [hi] using a2 (i / 2) x y
    · simpa [hi] using b2 (i / 2) x y
  · filter_upwards [a3, b3] with ω ha hb i
    by_cases hi : i % 2 = 0
    · simpa [hi] using ha (i / 2)
    · simpa [hi] using hb (i / 2)
  · filter_upwards [a4, b4] with ω ha hb z i
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' i
    · obtain ⟨j, hj⟩ := ha z m
      refine ⟨2 * j, fun x k => ?_⟩
      simpa [(e0 j).1, (e0 j).2, (e0 m).1, (e0 m).2] using hj x k
    · obtain ⟨j, hj⟩ := hb z m
      refine ⟨2 * j + 1, fun x k => ?_⟩
      simpa [(e1 j).1, (e1 j).2, (e1 m).1, (e1 m).2] using hj x k
  · filter_upwards [a5, b5] with ω ha hb z j
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' j
    · obtain ⟨i, hi⟩ := ha z m
      refine ⟨2 * i, fun x k => ?_⟩
      simpa [(e0 i).1, (e0 i).2, (e0 m).1, (e0 m).2] using hi x k
    · obtain ⟨i, hi⟩ := hb z m
      refine ⟨2 * i + 1, fun x k => ?_⟩
      simpa [(e1 i).1, (e1 i).2, (e1 m).1, (e1 m).2] using hi x k

end AhlbergHoffman.A2.Faces
