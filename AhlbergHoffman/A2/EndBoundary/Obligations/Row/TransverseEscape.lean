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
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.TransverseEscapeAux
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.TransverseEscapeAuxArm
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.TransverseEscapeAuxHit

/-!
# Transverse escape of the excess
Part IV, Section 6 (eq:transverse-escape).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- **Transverse escape of the excess** (Part IV, Section 6, `eq:transverse-escape`).
On a configuration with rooted shape `μ`, let `q` be an injective bigeodesic with the block bounds of `lem:oneblock`
whose arms have Busemann functions `B⁺, B⁻` asymptotically linear to forms with singleton contact arcs `{v}` and
`{-v}`, and let `τ` be a lattice vector not parallel to `v`. Then `d_q(q_0 + iτ) = (B⁺ + B⁻)(q_0 + iτ, q_0) → ∞`
as `|i| → ∞`. -/
theorem tendsto_excess_atTop_of_transverse (μ : PlaneNorm) (ω : Config) (hω : IsShapeConfig μ ω)
    (q : ℤ → ℤ × ℤ) (hq : ∀ j : ℤ, grid.Adj (q j) (q (j + 1))) (hinj : Function.Injective q)
    (hbi : IsBigeodesic ω q) (hbb : HasBlockBounds ω q hq) (v : Plane) (r₁ r₂ : Plane →L[ℝ] ℝ)
    (hr₁ : contactArc μ r₁ = {v}) (hr₂ : contactArc μ r₂ = {-v})
    (hl₁ : BusemannLinearTo ω (fun k : ℕ => q (k : ℤ)) r₁)
    (hl₂ : BusemannLinearTo ω (fun k : ℕ => q (-(k : ℤ))) r₂)
    (Bp Bm : ℤ × ℤ → ℤ × ℤ → ℝ) (hBp : IsBusemann ω (fun k : ℕ => q (k : ℤ)) Bp)
    (hBm : IsBusemann ω (fun k : ℕ => q (-(k : ℤ))) Bm) (τ : ℤ × ℤ)
    (hτ : ¬ ∃ c : ℝ, toPlane τ = c • v) :
    Tendsto (fun i : ℤ => Bp (q 0 + i • τ) (q 0) + Bm (q 0 + i • τ) (q 0)) cofinite atTop := by
  have hmetric : IsMetricConfig ω := hω.isMetricConfig
  rw [Filter.tendsto_atTop]
  intro b
  by_contra hb
  rw [Filter.not_eventually] at hb
  have hfreq : ∃ᶠ i in cofinite, Bp (q 0 + i • τ) (q 0) + Bm (q 0 + i • τ) (q 0) < b :=
    hb.mono fun i hi => not_le.1 hi
  obtain ⟨w, σ, hhit⟩ := transverseEscape_fixed_hit ω hmetric q hq hinj hbi hbb Bp Bm hBp hBm
    (fun i : ℤ => q 0 + i • τ) b hfreq
  obtain ⟨ε, φ, hε, hφ, hP⟩ := transverseEscape_exists_sign_subseq hhit
  have hτ0 : toPlane τ ≠ 0 := fun h => hτ ⟨0, by rw [h, zero_smul]⟩
  apply hτ
  cases σ
  · obtain ⟨c, hc⟩ := transverseEscape_arm μ ω hω.2 _ r₂ (-v) hr₂ hl₂ Bm hBm w (q 0) τ hτ0 ε hε
      φ hφ (fun n => by simpa using hP n)
    exact ⟨-c, by rw [hc, smul_neg, neg_smul]⟩
  · obtain ⟨c, hc⟩ := transverseEscape_arm μ ω hω.2 _ r₁ v hr₁ hl₁ Bp hBp w (q 0) τ hτ0 ε hε
      φ hφ (fun n => by simpa using hP n)
    exact ⟨c, hc⟩

end AhlbergHoffman.A2.EndBoundary
