/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.EventuallyToContactIff

/-!
# Countable geodesic tests are Borel

Source: Part I, Section 9 (the event A and the sets D_n are countable tests, hence Borel).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Countable geodesic tests are Borel** (Part I, Section 9). For a nonempty compact `K`, a finite set `X` of
starting sites and a property `Ψ` of walks, the event that for all terminals `z → K` and every `b ∈ X` a geodesic
walk from `b` to `z` exists and every geodesic walk from `b` to `z` satisfies `Ψ` is measurable. -/
theorem measurableSet_eventually_toContact_isGeodesic {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty)
    (X : Finset (ℤ × ℤ)) (Ψ : ∀ b z : ℤ × ℤ, grid.Walk b z → Prop) :
    MeasurableSet {ω : Config | ∀ᶠ z in toContact K, ∀ b ∈ X,
      (∃ p : grid.Walk b z, IsGeodesic ω p) ∧ ∀ p : grid.Walk b z, IsGeodesic ω p → Ψ b z p} := by
  classical
  -- For fixed `b, z` the walks `grid.Walk b z` form a countable type.
  have hcount : ∀ b z : ℤ × ℤ, Countable (grid.Walk b z) := fun b z =>
    SimpleGraph.Walk.support_injective.countable
  -- Each geodesicity test is a Borel set.
  have hgeo : ∀ {b z : ℤ × ℤ} (p : grid.Walk b z), MeasurableSet {ω : Config | IsGeodesic ω p} :=
    fun {b z} p => measurableSet_eq_fun (Shape.measurable_walkCost p) (Shape.measurable_passageTime b z)
  -- The test at a fixed pair `(b, z)` is a countable union and a countable intersection of Borel sets.
  have hpair : ∀ b z : ℤ × ℤ, MeasurableSet {ω : Config |
      (∃ p : grid.Walk b z, IsGeodesic ω p) ∧ ∀ p : grid.Walk b z, IsGeodesic ω p → Ψ b z p} := by
    intro b z
    have := hcount b z
    have hex : MeasurableSet {ω : Config | ∃ p : grid.Walk b z, IsGeodesic ω p} := by
      have : {ω : Config | ∃ p : grid.Walk b z, IsGeodesic ω p} = ⋃ p : grid.Walk b z,
          {ω : Config | IsGeodesic ω p} := by ext; simp
      rw [this]
      exact MeasurableSet.iUnion fun p => hgeo p
    have hall : MeasurableSet {ω : Config | ∀ p : grid.Walk b z, IsGeodesic ω p → Ψ b z p} := by
      have : {ω : Config | ∀ p : grid.Walk b z, IsGeodesic ω p → Ψ b z p} = ⋂ p : grid.Walk b z,
          {ω : Config | IsGeodesic ω p → Ψ b z p} := by ext; simp
      rw [this]
      refine MeasurableSet.iInter fun p => ?_
      by_cases hΨ : Ψ b z p
      · simp only [hΨ, imp_true_iff, ofPred_true]
        exact MeasurableSet.univ
      · simp only [hΨ, imp_false]
        exact (hgeo p).compl
    exact hex.inter hall
  -- The tails of the terminal filter reduce the eventuality to countably many tests.
  have key : {ω : Config | ∀ᶠ z in toContact K, ∀ b ∈ X,
      (∃ p : grid.Walk b z, IsGeodesic ω p) ∧ ∀ p : grid.Walk b z, IsGeodesic ω p → Ψ b z p} =
      ⋃ j : ℕ, ⋂ z : ℤ × ℤ, ⋂ (_ : (j : ℝ) ≤ ‖toPlane z‖),
        ⋂ (_ : Metric.infDist (unitDir z) K < 1 / ((j : ℝ) + 1)), ⋂ b ∈ X,
          {ω : Config | (∃ p : grid.Walk b z, IsGeodesic ω p) ∧
            ∀ p : grid.Walk b z, IsGeodesic ω p → Ψ b z p} := by
    ext ω
    rw [mem_ofPred_eq, eventually_toContact_iff hK hne]
    simp only [mem_iUnion, mem_iInter, mem_ofPred_eq]
  rw [key]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iInter fun z => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => Finset.measurableSet_biInter X fun b _ => hpair b z

end AhlbergHoffman.Ordinary
