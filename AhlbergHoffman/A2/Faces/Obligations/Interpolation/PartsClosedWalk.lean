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
public import AhlbergHoffman.A2.Faces.Obligations.Interpolation.PartsClosedWalkAux

/-!
# Integration by parts on a closed walk
Part II, (5.3) (integration by parts on the closed path) and Section 5.1 (a one-end or two-end list sum is zero).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Integration by parts on a closed walk** (Part II, (5.3)). For potentials `f, g`
dominated along the consecutive pairs of a closed vertex list `W`, `∮ f dg + ∮ g df = 0`. In particular
`∮ f df = 0`. -/
theorem loopIntegral_add_swap (ω : Config) (f g : ℤ × ℤ → ℝ) (W : List (ℤ × ℤ))
    (hf : ∀ p ∈ W.zip (W.rotate 1), |f p.1 - f p.2| ≤ (passageTime ω p.1 p.2 : ℝ))
    (hg : ∀ p ∈ W.zip (W.rotate 1), |g p.1 - g p.2| ≤ (passageTime ω p.1 p.2 : ℝ)) :
    loopIntegral ω f g W + loopIntegral ω g f W = 0 := by
  have hmap : ∀ p ∈ W.zip (W.rotate 1), bondIntegral ω f g p.1 p.2 + bondIntegral ω g f p.1 p.2 =
      f p.2 * g p.2 - f p.1 * g p.1 := fun p hp =>
    AhlbergHoffman.A2.bondIntegral_add_swap ω f g p.1 p.2 (hf p hp) (hg p hp)
  have hfst : (W.zip (W.rotate 1)).map Prod.fst = W := List.map_fst_zip (by simp)
  have hsnd : (W.zip (W.rotate 1)).map Prod.snd = W.rotate 1 := List.map_snd_zip (by simp)
  have hperm : ((W.rotate 1).map fun a => f a * g a).sum = (W.map fun a => f a * g a).sum :=
    ((List.rotate_perm W 1).map fun a => f a * g a).sum_eq
  have h2 : ((W.zip (W.rotate 1)).map fun p => f p.2 * g p.2) =
      (W.rotate 1).map fun a => f a * g a := by
    have := congrArg (List.map fun a => f a * g a) hsnd
    rw [List.map_map] at this
    exact this
  have h1 : ((W.zip (W.rotate 1)).map fun p => f p.1 * g p.1) = W.map fun a => f a * g a := by
    have := congrArg (List.map fun a => f a * g a) hfst
    rw [List.map_map] at this
    exact this
  have key : ((W.zip (W.rotate 1)).map fun p => f p.2 * g p.2).sum =
      ((W.zip (W.rotate 1)).map fun p => f p.2 * g p.2 - f p.1 * g p.1).sum +
        ((W.zip (W.rotate 1)).map fun p => f p.1 * g p.1).sum := by
    rw [← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    ring
  unfold loopIntegral
  rw [← List.sum_map_add, List.map_congr_left hmap]
  rw [h1, h2, hperm] at key
  linarith

end AhlbergHoffman.A2.Faces
