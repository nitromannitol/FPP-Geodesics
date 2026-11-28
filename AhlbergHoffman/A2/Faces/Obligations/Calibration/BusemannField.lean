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
public import AhlbergHoffman.A2.Faces.Obligations.Calibration.BusemannFieldAux

/-!
# The Busemann field of a coalescing family
Part II, (2.5) and Section 2 (the Busemann function of a covariant coalescing family is a covariant measurable dominated additive field).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **The Busemann field of a coalescing family** (Part II, (2.5) and Section 2). For a covariant
coalescing family there is a jointly measurable field `b` which is almost surely the Busemann function of the
family and is covariant under the lattice shifts. -/
theorem exists_busemann_field (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hG : IsCoalescingFamily P G) :
    ∃ b : Config → ℤ × ℤ → ℤ × ℤ → ℝ, (∀ x y : ℤ × ℤ, Measurable fun ω => b ω x y) ∧
      (∀ᵐ ω ∂P, IsBusemann ω (G ω 0) (b ω)) ∧
      ∀ᵐ ω ∂P, ∀ z x y : ℤ × ℤ, b (latticeShift z ω) x y = b ω (x + z) (y + z) := by
  obtain ⟨hGm, hGr, hGcov, hGc⟩ := hG
  have hE := busemannField_stationaryExtension hP
  have hBus : ∀ᵐ ω ∂P, ∀ x, IsBusemann ω (G ω x) (busemannFieldLim G ω) := by
    filter_upwards [hGr, hGc] with ω h1 h2 x using busemannField_isBusemann h1 h2 x
  obtain ⟨b, hbm, hbc, hbae⟩ := hE.exists_covariant_cocycle
    (aemeasurable_busemannFieldLim hGm hBus) (busemannField_ae_covariant hP hBus hGcov)
  refine ⟨b, hbm, ?_, Eventually.of_forall fun ω z x y => ?_⟩
  · filter_upwards [hBus, hbae] with ω h1 h2
    rw [h2]
    exact h1 0
  · have he : R418.envAct z ω = latticeShift z ω := by
      rw [latticeShift_eq_shift]
    rw [← he]
    exact hbc ω z x y

end AhlbergHoffman.A2.Faces
