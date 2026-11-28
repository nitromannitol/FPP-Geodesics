/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Obligations.Area.FaceSupMeasurable
public import AhlbergHoffman.A2.Faces.Obligations.Area.FaceSupLawAux

/-!
# Every face of `Q_N` has the same law
Part II, Sections 5.1 and 5.2 (every face of Q_N has the law of the face at the origin: stationarity of P).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Every face of `Q_N` has the same law** (Part II, Sections 5.1 and 5.2). For a translation
covariant collection of ends, the expectation of the sum over the unit faces of the square `Q_N` of the truncated
face suprema is `N²` times the expectation at the face at the origin. -/
theorem lintegral_sum_min_faceSup_axisFace (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hHB : IsEndCollection P H B) (a : ℤ × ℤ)
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) (N : ℕ) :
    ∫⁻ ω, ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        min (faceSup ω (fun i => H i ω) (fun i => B i ω)
          (axisFace a ((j : ℤ) • a + (k : ℤ) • rotZ a))) 1 ∂P =
      (N : ENNReal) ^ 2 * ∫⁻ ω, min (faceSup ω (fun i => H i ω) (fun i => B i ω) (unitFace 0)) 1 ∂P := by
  have hmeas : ∀ W : List (ℤ × ℤ), Measurable fun ω =>
      min (faceSup ω (fun i => H i ω) (fun i => B i ω) W) 1 := fun W =>
    (measurable_faceSup H B hHB.1 hHB.2.1 W).min measurable_const
  rw [lintegral_finsetSum _ (fun j _ => Finset.measurable_sum _ fun k _ => hmeas _)]
  have hterm : ∀ j ∈ Finset.range N, ∫⁻ ω, ∑ k ∈ Finset.range N,
      min (faceSup ω (fun i => H i ω) (fun i => B i ω)
        (axisFace a ((j : ℤ) • a + (k : ℤ) • rotZ a))) 1 ∂P =
      (N : ENNReal) * ∫⁻ ω, min (faceSup ω (fun i => H i ω) (fun i => B i ω) (unitFace 0)) 1 ∂P := by
    intro j _
    rw [lintegral_finsetSum _ (fun k _ => hmeas _)]
    rw [Finset.sum_congr rfl (fun k _ => faceSupLaw_lintegral_axisFace P hP H B hHB a ha _)]
    simp
  rw [Finset.sum_congr rfl hterm]
  simp [pow_two, mul_assoc]

end AhlbergHoffman.A2.Faces
