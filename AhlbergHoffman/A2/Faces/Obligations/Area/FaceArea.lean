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
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Obligations.Area.FaceAreaReal

/-!
# Equation `eq:face-area`
Part II, Section 5.1 and (5.3) (eq:face-index and eq:face-area).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Equation `eq:face-area`** (Part II, Section 5.1 and (5.3)). On a metric configuration, for three
represented ends in counterclockwise order with Busemann functions `B_a, B_b, B_d` and potentials `φ_i = B_i(0, ·)`,
the area of the offsets giving three strict colours on a unit face equals `∮ (φ_a dφ_b + φ_b dφ_d + φ_d dφ_a)`. -/
theorem faceArea_eq_listSum (ω : Config) (hω : IsMetricConfig ω) (Ha Hb Hd : ℤ × ℤ → ℕ → ℤ × ℤ)
    (Ba Bb Bd : ℤ × ℤ → ℤ × ℤ → ℝ) (ha : IsRepresentedEnd ω Ha) (hb : IsRepresentedEnd ω Hb)
    (hd : IsRepresentedEnd ω Hd) (hBa : IsBusemann ω (Ha 0) Ba) (hBb : IsBusemann ω (Hb 0) Bb)
    (hBd : IsBusemann ω (Hd 0) Bd) (hccw : EndsCCW (Ha 0) (Hb 0) (Hd 0)) (c : ℤ × ℤ) :
    faceArea (Ba 0) (Bb 0) (Bd 0) (unitFace c) =
      ENNReal.ofReal (listSum ω [Ba 0, Bb 0, Bd 0] (unitFace c)) := by
  obtain ⟨hfin, -, hreal⟩ := faceArea_toReal_eq_listSum ω hω ![Ha, Hb, Hd] ![Ba, Bb, Bd]
    (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption) hccw c
  change faceArea (Ba 0) (Bb 0) (Bd 0) (unitFace c) ≠ ⊤ at hfin
  change (faceArea (Ba 0) (Bb 0) (Bd 0) (unitFace c)).toReal =
    listSum ω [Ba 0, Bb 0, Bd 0] (unitFace c) at hreal
  rw [← hreal]
  exact (ENNReal.ofReal_toReal hfin).symm

end AhlbergHoffman.A2.Faces
