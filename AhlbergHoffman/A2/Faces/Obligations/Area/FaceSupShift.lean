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
public import AhlbergHoffman.A2.Faces.Obligations.Area.FaceSupShiftAuxEnds

/-!
# Covariance of the face supremum
Part II, Section 5.1 (translations add only constants to the potentials, and the integral of an exact increment around a face is zero); Part II, Section 5.2.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Covariance of the face supremum** (Part II, Section 5.1). For a translation-covariant
collection of represented ends, almost surely the face supremum at the unit face `c` of the shifted configuration
is the face supremum at the unit face `c + z` of the original configuration. -/
theorem faceSup_latticeShift (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hHB : IsEndCollection P H B) (z c : ℤ × ℤ) :
    ∀ᵐ ω ∂P, faceSup (latticeShift z ω) (fun i => H i (latticeShift z ω))
        (fun i => B i (latticeShift z ω)) (unitFace c) =
      faceSup ω (fun i => H i ω) (fun i => B i ω) (unitFace (c + z)) := by
  obtain ⟨-, -, h3, h4, h5⟩ := hHB
  have h3' := (hP.ergodic.1 z).quasiMeasurePreserving.ae
    (p := fun ω' : Config => ∀ i, IsRepresentedEnd ω' (H i ω') ∧
      IsBusemann ω' (H i ω' 0) (B i ω')) h3
  filter_upwards [ae_isMetricConfig P hP, h3, h3', h4, h5] with ω hω h3 h3' h4 h5
  choose φ hφ using h5 z
  choose ψ hψ using h4 z
  refine le_antisymm (iSup₂_le fun l hl => ?_) (iSup₂_le fun l hl => ?_)
  · obtain ⟨hiff, hsum⟩ := faceSupShift_transfer z c ω hω H B h3 (fun j => (h3' j).2) l
      (fun a => a) φ (fun a _ => hφ a)
    have hl' : IsCCWEndList ((l.map φ).map fun i => H i ω 0) := by
      rw [List.map_map]
      exact hiff.1 hl
    calc ENNReal.ofReal (listSum (latticeShift z ω) (l.map fun i => B i (latticeShift z ω) 0)
          (unitFace c))
        = ENNReal.ofReal (listSum ω ((l.map φ).map fun i => B i ω 0) (unitFace (c + z))) := by
          rw [List.map_map]
          exact congrArg _ hsum
      _ ≤ _ := le_faceSup ω _ _ _ (l.map φ) hl'
  · obtain ⟨hiff, hsum⟩ := faceSupShift_transfer z c ω hω H B h3 (fun j => (h3' j).2) l
      ψ (fun a => a) (fun a _ => hψ a)
    have hl' : IsCCWEndList ((l.map ψ).map fun i => H i (latticeShift z ω) 0) := by
      rw [List.map_map]
      exact hiff.2 hl
    calc ENNReal.ofReal (listSum ω (l.map fun i => B i ω 0) (unitFace (c + z)))
        = ENNReal.ofReal (listSum (latticeShift z ω)
            ((l.map ψ).map fun i => B i (latticeShift z ω) 0) (unitFace c)) := by
          rw [List.map_map]
          exact congrArg _ hsum.symm
      _ ≤ _ := le_faceSup (latticeShift z ω) _ _ _ (l.map ψ) hl'

end AhlbergHoffman.A2.Faces
