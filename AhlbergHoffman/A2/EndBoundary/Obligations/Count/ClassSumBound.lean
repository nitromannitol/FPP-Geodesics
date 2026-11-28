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
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Obligations.Area.FaceSupSquareBound
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ClassVariation
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ClassSumBoundAux

/-!
# The perimeter bound summed over the groups
Part II, (5.5) and Section 5.2 (the bound eq:class-product summed over the groups, using eq:class-variation, then the sum over the faces of Q_N).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- **The perimeter bound summed over the groups** (Part II, (5.5) and Section 5.2). On a metric
configuration, for countably many represented ends with extreme asymptotes, the sum over the classes of ends with a
common asymptote of the face suprema, summed over the faces of `Q_N = [0, N]²`, is at most `8` times the sum over the
perimeter steps of `(R* + 2 S) S`, where `R*` is the largest range of one class at the pair `(π x, x)`. -/
theorem sum_slopeClass_faceSup_le (μ : PlaneNorm) (ω : Config) (hω : IsMetricConfig ω)
    (H : ℕ → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (hlin : ∀ i, ∃ r ∈ extremeSlopes μ, BusemannLinearTo ω (H i 0) r) (N : ℕ) :
    ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      ∑' i : ℕ, Set.indicator {i : ℕ | ∀ m < i, ¬ ∃ r : Plane →L[ℝ] ℝ,
          BusemannLinearTo ω (H i 0) r ∧ BusemannLinearTo ω (H m 0) r}
        (fun i => faceSup ω (fun l : {l : ℕ // ∃ r : Plane →L[ℝ] ℝ,
          BusemannLinearTo ω (H i 0) r ∧ BusemannLinearTo ω (H l 0) r} => H l.1) (fun l => B l.1)
          (unitFace ((j : ℤ), (k : ℤ)))) i ≤
    8 * (((squarePerimeter (1, 0) N).zip ((squarePerimeter (1, 0) N).rotate 1)).map fun p =>
      ((⨆ i : ℕ, busemannRange (fun l : {l : ℕ // ∃ r : Plane →L[ℝ] ℝ,
          BusemannLinearTo ω (H i 0) r ∧ BusemannLinearTo ω (H l 0) r} => B l.1)
          (columnProj (1, 0) 0 p.1) p.1) +
        2 * ENNReal.ofReal ((passageTime ω p.1 p.2 : ℝ) +
          (passageTime ω (columnProj (1, 0) 0 p.1) (columnProj (1, 0) 0 p.2) : ℝ))) *
        ENNReal.ofReal ((passageTime ω p.1 p.2 : ℝ) +
          (passageTime ω (columnProj (1, 0) 0 p.1) (columnProj (1, 0) 0 p.2) : ℝ))).sum := by
  classical
  have hface : ∀ j k : ℕ, unitFace ((j : ℤ), (k : ℤ)) =
      axisFace (1, 0) ((j : ℤ) • ((1 : ℤ), (0 : ℤ)) + (k : ℤ) • rotZ (1, 0)) := by
    intro j k
    simp [unitFace, rotZ]
  have hT0 : ∀ u v : ℤ × ℤ, (0 : ℝ) ≤ (passageTime ω u v : ℝ) := fun u v => NNReal.coe_nonneg _
  refine (classSumBound_combine
    {i : ℕ | ∀ m < i, ¬ ∃ r : Plane →L[ℝ] ℝ,
      BusemannLinearTo ω (H i 0) r ∧ BusemannLinearTo ω (H m 0) r}
    (fun i j k => faceSup ω (fun l : {l : ℕ // ∃ r : Plane →L[ℝ] ℝ,
          BusemannLinearTo ω (H i 0) r ∧ BusemannLinearTo ω (H l 0) r} => H l.1) (fun l => B l.1)
          (unitFace ((j : ℤ), (k : ℤ)))) N
    ((squarePerimeter (1, 0) N).zip ((squarePerimeter (1, 0) N).rotate 1))
    (fun p => (⨆ i : ℕ, busemannRange (fun l : {l : ℕ // ∃ r : Plane →L[ℝ] ℝ,
          BusemannLinearTo ω (H i 0) r ∧ BusemannLinearTo ω (H l 0) r} => B l.1)
          (columnProj (1, 0) 0 p.1) p.1) +
        2 * ENNReal.ofReal ((passageTime ω p.1 p.2 : ℝ) +
          (passageTime ω (columnProj (1, 0) 0 p.1) (columnProj (1, 0) 0 p.2) : ℝ)))
    (fun i p => cyclicVariation (fun l : {l : ℕ // ∃ r : Plane →L[ℝ] ℝ,
          BusemannLinearTo ω (H i 0) r ∧ BusemannLinearTo ω (H l 0) r} => H l.1) (fun l => B l.1)
          p.1 p.2)
    (fun i p => cyclicVariation (fun l : {l : ℕ // ∃ r : Plane →L[ℝ] ℝ,
          BusemannLinearTo ω (H i 0) r ∧ BusemannLinearTo ω (H l 0) r} => H l.1) (fun l => B l.1)
          (columnProj (1, 0) 0 p.1) (columnProj (1, 0) 0 p.2))
    (fun p => 8 * ENNReal.ofReal (passageTime ω p.1 p.2 : ℝ))
    (fun p => 8 * ENNReal.ofReal (passageTime ω (columnProj (1, 0) 0 p.1)
      (columnProj (1, 0) 0 p.2) : ℝ))
    ?_ ?_ ?_).trans ?_
  · intro i _
    have h := AhlbergHoffman.A2.Faces.sum_faceSup_le_perimeter_variation ω hω
      (fun l : {l : ℕ // ∃ r : Plane →L[ℝ] ℝ,
          BusemannLinearTo ω (H i 0) r ∧ BusemannLinearTo ω (H l 0) r} => H l.1) (fun l => B l.1)
      (fun l => hH l.1) (fun l => hB l.1) (1, 0) (Or.inl rfl) 0 (by simp) N
    simp only [← hface] at h
    refine h.trans (List.sum_le_sum fun p _ => ?_)
    gcongr
    exact le_iSup (fun i : ℕ => busemannRange (fun l : {l : ℕ // ∃ r : Plane →L[ℝ] ℝ,
          BusemannLinearTo ω (H i 0) r ∧ BusemannLinearTo ω (H l 0) r} => B l.1)
          (columnProj (1, 0) 0 p.1) p.1) i
  · intro p _
    exact tsum_cyclicVariation_slopeClass_le μ ω hω H B hH hB hlin p.1 p.2
  · intro p _
    exact tsum_cyclicVariation_slopeClass_le μ ω hω H B hH hB hlin _ _
  · rw [← List.sum_map_mul_left]
    refine le_of_eq (congrArg List.sum (List.map_congr_left fun p _ => ?_))
    rw [← mul_add, ← ENNReal.ofReal_add (hT0 _ _) (hT0 _ _)]
    ring

end AhlbergHoffman.A2.EndBoundary
