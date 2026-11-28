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
public import AhlbergHoffman.A2.Faces.Obligations.Area.FaceSupMeasurableAux
public import AhlbergHoffman.A2.Faces.Obligations.Area.FaceSupMeasurableAuxTest

/-!
# Measurability of the face supremum
Part II, Section 5.1 (H_F is measurable by countable finite lists, the order test and the integral of piecewise linear functions); Part IV, (5.1); Part II, Section 5.2.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Measurability of the face supremum** (Part II, Section 5.1). For a countably enumerated
collection of ends whose representatives and Busemann values are measurable in the configuration, the face
supremum `H_F` is a measurable function of the configuration. -/
theorem measurable_faceSup (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hHm : ∀ i, Measurable (H i))
    (hBm : ∀ i x y, Measurable fun ω => B i ω x y) (W : List (ℤ × ℤ)) :
    Measurable fun ω => faceSup ω (fun i => H i ω) (fun i => B i ω) W := by
  classical
  unfold faceSup
  refine Measurable.iSup fun l => ?_
  have hset := faceSupMeas_measurableSet_isCCWEndList (fun i ω => H i ω 0)
    (fun i => (measurable_pi_apply (0 : ℤ × ℤ)).comp (hHm i)) l
  have hsum : Measurable fun ω => ENNReal.ofReal (listSum ω (l.map fun i => B i ω 0) W) :=
    ENNReal.measurable_ofReal.comp
      (faceSupMeas_measurable_listSum (fun i ω x => B i ω 0 x) (fun i x => hBm i 0 x) l W)
  have h : (fun ω : Config => ⨆ (_ : IsCCWEndList (l.map fun i => H i ω 0)),
      ENNReal.ofReal (listSum ω (l.map fun i => B i ω 0) W)) = fun ω =>
      if IsCCWEndList (l.map fun i => H i ω 0) then
        ENNReal.ofReal (listSum ω (l.map fun i => B i ω 0) W) else 0 := by
    funext ω
    rw [iSup_eq_if, bot_eq_zero]
  rw [h]
  exact Measurable.ite hset hsum measurable_const

end AhlbergHoffman.A2.Faces
