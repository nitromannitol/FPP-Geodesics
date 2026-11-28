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
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.RetainedSitesAuxArms

/-!
# The last occupied row site of each direction exists
Part IV, Section 6 ("For each direction occurring on the row keep its last marked site. This site exists by the same four-line and positive-half-row argument, now applied pathwise to each occurring direction").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- **The last occupied row site of each direction exists** (Part IV, Section 6). Almost
surely, if the occupied site `iτ` of the row has selected direction `v = d ω (iτ)` not parallel to `τ`, then among the
occupied row sites with direction exactly `v` there is a last one, `jτ`, `j ≥ i`. -/
theorem ae_exists_lastOccupied_of_direction (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm)
    (q : Config → ℤ × ℤ → ℤ → ℤ × ℤ)
    (hql : ∀ᵐ ω ∂P, ∀ o, IsOccupied ω o → q ω o 0 = o ∧ Function.Injective (q ω o) ∧
      IsBigeodesic ω (q ω o) ∧ ∃ hq : ∀ k, grid.Adj (q ω o k) (q ω o (k + 1)), HasBlockBounds ω (q ω o) hq)
    (hthree : ∀ᵐ ω ∂P, ∀ (o : Fin 3 → ℤ × ℤ) (s : Fin 3 → ℤ), (∀ i, IsOccupied ω (o i)) →
      (∀ i, s i = 1 ∨ s i = -1) →
      (∀ i j, i ≠ j → ¬ Coalesce (fun k : ℕ => q ω (o i) (s i * k)) (fun k : ℕ => q ω (o j) (s j * k))) →
      ¬ ((∃ u : Plane, (supportSet μ ((μ.1 u)⁻¹ • u)).Nontrivial ∧
            ∀ i, dir (fun k : ℕ => q ω (o i) (s i * k)) = {u}) ∨
         ∃ r : Plane →L[ℝ] ℝ, ∀ i, BusemannLinearTo ω (fun k : ℕ => q ω (o i) (s i * k)) r ∧
            ∃ v ∈ dir (fun k : ℕ => q ω (o i) (s i * k)), ¬ (supportSet μ ((μ.1 v)⁻¹ • v)).Nontrivial))
    (d : Config → ℤ × ℤ → Plane)
    (hd : ∀ᵐ ω ∂P, ∀ z : ℤ × ℤ, IsOccupied ω z → ∃ r₁ r₂ : Plane →L[ℝ] ℝ,
        dir (fun k : ℕ => q ω z k) = {d ω z} ∧ dir (fun k : ℕ => q ω z (-(k : ℤ))) = {-(d ω z)} ∧
        contactArc μ r₁ = {d ω z} ∧ contactArc μ r₂ = {-(d ω z)} ∧
        BusemannLinearTo ω (fun k : ℕ => q ω z k) r₁ ∧
        BusemannLinearTo ω (fun k : ℕ => q ω z (-(k : ℤ))) r₂)
    (τ : ℤ × ℤ) :
    ∀ᵐ ω ∂P, ∀ i : ℤ, IsOccupied ω (i • τ) → (¬ ∃ c : ℝ, toPlane τ = c • d ω (i • τ)) →
      ∃ j : ℤ, i ≤ j ∧ IsOccupied ω (j • τ) ∧ d ω (j • τ) = d ω (i • τ) ∧
        ∀ l : ℤ, j < l → IsOccupied ω (l • τ) → d ω (l • τ) ≠ d ω (i • τ) := by
  classical
  filter_upwards [AhlbergHoffman.A2.ae_isMetricConfig P hP, hql, hthree, hd] with ω hmet hqlω hthω hdω
  intro i hocc hnpar
  have hbdd : BddAbove {j : ℤ | i ≤ j ∧ IsOccupied ω (j • τ) ∧ d ω (j • τ) = d ω (i • τ)} := by
    refine retainedSites_bddAbove μ ω hmet (q ω) (fun o ho => ?_) hthω (d ω) hdω τ (d ω (i • τ)) hnpar _
      (fun j hj => hj.2)
    obtain ⟨a, b, c, -⟩ := hqlω o ho
    exact ⟨a, b, c⟩
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨j, ⟨hij, hjo, hjd⟩, hjmax⟩ := Int.exists_greatest_of_bdd
    (P := fun j => i ≤ j ∧ IsOccupied ω (j • τ) ∧ d ω (j • τ) = d ω (i • τ))
    ⟨M, fun z hz => hM hz⟩ ⟨i, le_rfl, hocc, rfl⟩
  refine ⟨j, hij, hjo, hjd, fun l hl hlo hld => ?_⟩
  have hlj := hjmax l ⟨hij.trans hl.le, hlo, hld⟩
  omega

end AhlbergHoffman.A2.EndBoundary
