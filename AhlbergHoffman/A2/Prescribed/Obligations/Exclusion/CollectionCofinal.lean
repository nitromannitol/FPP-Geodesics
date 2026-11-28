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
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.CofinalBounds
public import AhlbergHoffman.A2.Faces.Obligations.Collection.LateDifferences
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.CollectionCofinalAux

/-!
# Cofinal bounds for the Busemann fields of a collection
Part III, Section 4.2 (subsec:finite: "Section 4 applies even to a different member and pair at each scale"; the test of eq:strip along every sequence of perimeter vertices, with an actual terminal at radius > N^2 and angular distance < 1/N from the prescribed set); Part II, Section 3.2.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Cofinal bounds for the Busemann fields of a collection** (Part III, Section 4.2, with Part II, Section 3.2).
Let `(H, B)` be a measurably enumerated covariant collection of represented ends and `U` a compact set of unit vectors.
Almost surely, for all sequences of scales `R n → ∞`, starts `x n = O (R n)`, ends `y n` with `(y n - x n) / R n → v` and
members `i n` (a different member at each scale), each of which is the joint prefix limit at all sites of the geodesics
to one sequence of terminals tending to `U`, the normalized differences `B (i n) (x n) (y n) / R n` are eventually within
`ε` of the range of the evaluations at `v` of the supporting forms at the directions of `U`. -/
theorem ae_collection_cofinal_bounds (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (U : Set Plane)
    (hUc : IsCompact U) (hUne : U.Nonempty) (hU1 : ∀ u ∈ U, ‖u‖ = 1) (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hHB : IsEndCollection P H B) :
    ∀ᵐ ω ∂P, ∀ (v : Plane) (R : ℕ → ℝ) (x y : ℕ → ℤ × ℤ) (i : ℕ → ℕ),
      (∀ n, ∃ z : ℕ → ℤ × ℤ, Tendsto z atTop (terminalFilter U) ∧
        ∀ (x' : ℤ × ℤ) (m : ℕ), ∀ᶠ k in atTop, ∃ p : grid.Walk x' (z k), IsGeodesic ω p ∧
          m < p.length ∧ ∀ l ≤ m, p.getVert l = H (i n) ω x' l) →
      Tendsto R atTop atTop → (∃ C : ℝ, ∀ n, ‖toPlane (x n)‖ ≤ C * R n) →
      Tendsto (fun n => (R n)⁻¹ • (toPlane (y n) - toPlane (x n))) atTop (𝓝 v) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        (∃ u ∈ U, ∃ r ∈ supportSet μ ((μ.1 u)⁻¹ • u), r v - ε ≤ B (i n) ω (x n) (y n) / R n) ∧
        ∃ u ∈ U, ∃ r ∈ supportSet μ ((μ.1 u)⁻¹ • u), B (i n) ω (x n) (y n) / R n ≤ r v + ε := by
  filter_upwards [ae_isMetricConfig P hP, ae_cofinal_bounds P hP μ hμ, hHB.2.2.1] with ω hω hcof hend
  intro v R x y i hz hR hC hv ε hε
  obtain ⟨C, hC⟩ := hC
  choose Z hZt hZ using hz
  have hw : ∀ n : ℕ, ∃ w : ℤ × ℤ, ((n : ℝ) + 1) * (R n + 1) ≤ ‖toPlane w‖ ∧
      Metric.infDist (unitDir w) U < 1 / ((n : ℝ) + 1) ∧
      (passageTime ω (x n) w : ℝ) - passageTime ω (y n) w = B (i n) ω (x n) (y n) := fun n =>
    collectionCofinal_exists_terminal ω hω (H (i n) ω) (hend (i n)).1 (B (i n) ω) (hend (i n)).2 U
      (Z n) (hZt n) (hZ n) (x n) (y n) _ _ (by positivity)
  choose w hw1 hw2 hw3 using hw
  by_contra hcon
  obtain ⟨φ, hφ, hφn⟩ := Filter.extraction_of_frequently_atTop (not_eventually.1 hcon)
  obtain ⟨u, huU, ψ, hψ, hlim⟩ := collectionCofinal_subseq_limit hUc hUne w hw2 φ hφ
  have hφψ : Tendsto (φ ∘ ψ) atTop atTop := (hφ.comp hψ).tendsto_atTop
  have key := hcof u (hU1 u huU) v (R ∘ φ ∘ ψ) (x ∘ φ ∘ ψ) (y ∘ φ ∘ ψ) (w ∘ φ ∘ ψ)
    (hR.comp hφψ) ⟨C, fun k => hC _⟩
    ((collectionCofinal_ratio_tendsto hR w hw1).comp hφψ) hlim (hv.comp hφψ) ε hε
  obtain ⟨k, hk⟩ := key.exists
  refine hφn (ψ k) ?_
  simp only [Function.comp_apply, hw3] at hk
  obtain ⟨⟨r₁, hr₁, h₁⟩, r₂, hr₂, h₂⟩ := hk
  exact ⟨⟨u, huU, r₁, hr₁, h₁⟩, u, huU, r₂, hr₂, h₂⟩

end AhlbergHoffman.A2.Prescribed
