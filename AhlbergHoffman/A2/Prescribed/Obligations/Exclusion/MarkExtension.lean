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
public import AhlbergHoffman.R418.Basic.Extension
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.MarkExtensionAuxMain

/-!
# A stationary mark space over the distinct ends of a finite covariant collection
Part III, Section 4.1 (subsec:ancestry: "order the finitely many ends covariantly"), with a mark space in place of the covariant ordering.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **A stationary mark space over the distinct ends of a finite covariant collection** (Part III, Section 4.1, with a mark space in place of the covariant ordering). Let `(H, B)` be a measurably enumerated covariant
collection of represented ends of which, almost surely, at most `m` members have pairwise distinct ends. Then there are a
count `N ω` of distinct ends, a measurable selection `e` of one member per mark, and a stationary extension
`(Config × Fin m, Q, τ, Prod.fst)` of `P` under which the selected member is translation covariant, `Q`-full measurable
events contain almost every configuration together with all of its marks `j < N ω`, and almost surely every member
coalesces at the origin with a selected one. -/
theorem exists_markExtension_of_endCollection (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hHB : IsEndCollection P H B) (m : ℕ)
    (hm : ∀ᵐ ω ∂P, ∀ s : Finset ℕ,
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Coalesce (H i ω 0) (H j ω 0)) → s.card ≤ m) :
    ∃ (N : Config → ℕ) (e : Config × Fin m → ℕ) (Q : Measure (Config × Fin m))
      (τ : ℤ × ℤ → Config × Fin m → Config × Fin m),
      R418.IsStationaryExtension P Q τ Prod.fst ∧ Measurable e ∧
      (∀ᵐ w ∂Q, ∀ (z x : ℤ × ℤ) (k : ℕ), H (e (τ z w)) (τ z w).1 x k = H (e w) w.1 (x + z) k - z) ∧
      (∀ S : Set (Config × Fin m), MeasurableSet S → (∀ᵐ w ∂Q, w ∈ S) →
        ∀ᵐ ω ∂P, ∀ j : Fin m, (j : ℕ) < N ω → (ω, j) ∈ S) ∧
      ∀ᵐ ω ∂P, ∀ i : ℕ, ∃ j : Fin m, (j : ℕ) < N ω ∧ Coalesce (H i ω 0) (H (e (ω, j)) ω 0) := by
  exact markExt_main P hP H B hHB m hm

end AhlbergHoffman.A2.Prescribed
