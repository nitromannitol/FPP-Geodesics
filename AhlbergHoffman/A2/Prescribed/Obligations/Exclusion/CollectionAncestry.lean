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
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.MarkExtension
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.CollectionAncestryAux

/-!
# Finite ancestor sets for the ends of a finite covariant collection
Part III, Section 4.1 (subsec:ancestry and eq:ancestry: ordering finitely many ends covariantly and counting ancestors); Part III, Section 4.2 ("ordering them as in Section subsec:ancestry gives finite ancestor sets").
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Finite ancestor sets for the ends of a finite covariant collection** (Part III, Section 4.1). Let
`(H, B)` be a measurably enumerated covariant collection of represented ends such that, almost surely, at most `m`
members have pairwise distinct ends. Then almost surely every member has finite ancestor sets at every vertex. -/
theorem ae_finite_ancestors_of_endCollection (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hHB : IsEndCollection P H B) (m : ℕ)
    (hm : ∀ᵐ ω ∂P, ∀ s : Finset ℕ,
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Coalesce (H i ω 0) (H j ω 0)) → s.card ≤ m) :
    ∀ᵐ ω ∂P, ∀ (i : ℕ) (y : ℤ × ℤ), (ancestors (H i ω) y).Finite := by
  obtain ⟨N, e, Q, τ, hE, he, hcov, hS, hco⟩ :=
    exists_markExtension_of_endCollection P hP H B hHB m hm
  have hrep : ∀ᵐ ω ∂P, ∀ i, IsRepresentedEnd ω (H i ω) := by
    filter_upwards [hHB.2.2.1] with ω hω i
    exact (hω i).1
  have hQ : ∀ᵐ w ∂Q, ∀ y : ℤ × ℤ, (ancestors (H (e w) w.1) y).Finite :=
    collectionAncestry_ae_finite hP hE hHB.1 he hrep hcov
  have hSmeas : MeasurableSet {w : Config × Fin m | ∀ y : ℤ × ℤ, (ancestors (H (e w) w.1) y).Finite} :=
    collectionAncestry_measurableSet_finite_ancestors
      (F := fun w : Config × Fin m => H (e w) w.1)
      (fun x k => collectionAncestry_measurable_select measurable_fst hHB.1 he x k)
  have hP' := hS _ hSmeas hQ
  filter_upwards [hP', hco, hrep, AhlbergHoffman.A2.ae_isMetricConfig P hP] with ω hω hcoω hrepω hmet i y
  obtain ⟨j, hjN, hjc⟩ := hcoω i
  have heq := collectionAncestry_eq_of_coalesce hmet (hrepω i) (hrepω (e (ω, j))) hjc
  rw [heq]
  exact hω j hjN y

end AhlbergHoffman.A2.Prescribed
