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
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics
public import AhlbergHoffman.A2.Faces.Obligations.Calibration.MergerAux

/-!
# Calibration at a merger
Part II, Lemma 2.3 and Section 2 (lem:compactness, first three assertions, on the metric event `Ω_metric`).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Calibration at a merger** (Part II, Lemma 2.3 and Section 2, `lem:compactness`). On a metric
configuration, let `H` be a represented end and `b` a dominated additive cocycle calibrating every `H x`. Then `b`
is the Busemann function of the end, its only tight step at each `x` is the first step of `H x`, and every other
ray from `x` has a strictly positive defect `T - b` on some finite prefix. -/
theorem calibration_merger (ω : Config) (hω : IsMetricConfig ω) (H : ℤ × ℤ → ℕ → ℤ × ℤ)
    (hH : IsRepresentedEnd ω H) (b : ℤ × ℤ → ℤ × ℤ → ℝ) (hb : IsCocycle b) (hdom : IsDominated ω b)
    (hcal : ∀ x : ℤ × ℤ, Calibrates ω b (H x)) :
    IsBusemann ω (H 0) b ∧ (∀ x y : ℤ × ℤ, IsTightSuccessor ω b x y → y = H x 1) ∧
      ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, g ≠ H x → ∃ k : ℕ, b x (g k) < (passageTime ω x (g k) : ℝ) := by
  have hBus := merger_isBusemann_all hH hb hcal
  obtain ⟨-, hcompat, htight⟩ :=
    AhlbergHoffman.A2.PartA.coalescing_family_busemann hω hH.1 hH.2 (hBus 0)
  have hfirst : ∀ x y : ℤ × ℤ, IsTightSuccessor ω b x y → y = H x 1 := fun x y h =>
    (htight x y).1 h
  exact ⟨hBus 0, hfirst, fun x g hg hne =>
    merger_exists_pos_defect hH hb hdom hfirst hcompat x g hg hne⟩

end AhlbergHoffman.A2.Faces
