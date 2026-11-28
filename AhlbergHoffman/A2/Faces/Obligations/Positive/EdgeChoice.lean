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
public import AhlbergHoffman.A2.Faces.Obligations.Positive.EdgeChoiceAux
public import AhlbergHoffman.A2.Faces.Obligations.Positive.EdgeChoiceAuxGeometry

/-!
# Choice of the edge and of the offsets
Part II, Section 5.3 (prop:positive-area#choose-edge, #positive-gap, #choose-s, #two-color-rays, #defect-positive, #choose-offsets, #d-at-endpoint, #colors-past-witnesses); Part II, Section 5.1; Part IV, Section 4.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Choice of the edge and of the offsets** (Part II, Section 5.3). Let `a, b, d` be three
represented ends, pairwise distinct. There are an edge `xy` of a representative of `b` (tight for the Busemann function of `b`), whose first step differs from the
first step of the `a`-ray from `x`, and offsets `(s, t)` outside the countable tie set such that, in the offset
scores, the `a`-ray from `x` never has colour `b`, the `b`-ray from `y` never has colour `a`, the late vertices of the
two rays have colours `a` and `b`, every vertex has a strict colour, and one of `x, y` has colour `d`. -/
theorem exists_edge_and_offsets (ω : Config) (hω : IsMetricConfig ω)
    (H : Fin 3 → ℤ × ℤ → ℕ → ℤ × ℤ) (B : Fin 3 → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (h01 : ¬ Coalesce (H 0 0) (H 1 0)) (h12 : ¬ Coalesce (H 1 0) (H 2 0))
    (h02 : ¬ Coalesce (H 0 0) (H 2 0)) :
    ∃ (x y : ℤ × ℤ) (s t : ℝ) (S : Fin 3 → ℤ × ℤ → ℝ),
      IsTightSuccessor ω (B 1) x y ∧ H 0 x 1 ≠ y ∧
      S = offsetScores (B 0 0) (B 1 0) (B 2 0) s t ∧
      (∀ k, S 1 (H 0 x k) < S 0 (H 0 x k)) ∧ (∀ k, S 0 (H 1 y k) < S 1 (H 1 y k)) ∧
      (∀ w, ∃ i, IsStrictColor S i w) ∧ (IsStrictColor S 2 x ∨ IsStrictColor S 2 y) ∧
      (∃ K : ℕ, ∀ k ≥ K, IsStrictColor S 0 (H 0 x k)) ∧
      (∃ K : ℕ, ∀ k ≥ K, IsStrictColor S 1 (H 1 y k)) := by
  obtain ⟨x, y, htight, hstep, hgap⟩ :=
    edgeChoice_edge hω (hH 0) (hH 1) (hB 0) (hB 1) h01
  obtain ⟨s, t, ha, hb, hstrict, hd, hlatea, hlateb⟩ :=
    edgeChoice_offsets (B 0 0) (B 1 0) (B 2 0) (H 0 x) (H 1 y) x y
      ((hH 0).apply_zero x) ((hH 1).apply_zero y) hgap
      (edgeChoice_difference_mono (hH 0) (hB 0) (hB 1) x)
      (edgeChoice_difference_mono (hH 1) (hB 1) (hB 0) y)
      (edgeChoice_difference_mono (hH 0) (hB 0) (hB 2) x)
      (edgeChoice_difference_mono (hH 1) (hB 1) (hB 2) y)
      (edgeChoice_positive_gain hω (hH 0) (hH 2) (hB 0) (hB 2) h02 x)
      (edgeChoice_positive_gain hω (hH 1) (hH 2) (hB 1) (hB 2) h12 y)
  exact ⟨x, y, s, t, offsetScores (B 0 0) (B 1 0) (B 2 0) s t,
    htight, hstep, rfl, ha, hb, hstrict, hd, hlatea, hlateb⟩

end AhlbergHoffman.A2.Faces
