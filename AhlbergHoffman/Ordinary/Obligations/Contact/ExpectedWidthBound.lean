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
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Ordinary.Obligations.Contact.ExpectedWidthBoundAuxAssemble

/-!
# The expected width on a marked grid

Source: Part I, Section 8 ("For a prescribed interior `r`, take `d = k e₁`, mark the sites with `2H_{x_i} < k`, `Z_i = W_r(x_i, x_{j(i)})`; (8.2) bounds the width by `(P_t - P_s)`; (8.1) bounds the chord error; (8.3) gives `E Z₀ ≤ k(t - s)`").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The expected width on a marked grid** (Part I, Section 8). Under the broader law, let `U` be a compact set of unit
vectors in the open upper half-plane and `fs`, `fr`, `ft` supporting forms with contacts in `U`, ordered from left to
right, with `fs e₁ ≤ ft e₁`. For a site `x₀` and a spacing `k ≥ 1`, call the sites `x₀` and `x₀ + (k, 0)` marked if
the offset test holds at `(k - 1) / 2` (that is, the offset `H` satisfies `2 H < k`). Then the integral, over the event
that both are marked, of the width at `fr` of the pair `(x₀, x₀ + (k, 0))` is at most `k (ft e₁ - fs e₁)`. -/
theorem lintegral_width_le_of_marked (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (U : Set Plane) (hU : IsCompact U)
    (hU1 : ∀ u ∈ U, ‖u‖ = 1 ∧ 0 < u 1) (fs fr ft : Plane →L[ℝ] ℝ)
    (hs : IsSupporting μ fs) (hr : IsSupporting μ fr) (ht : IsSupporting μ ft)
    (hsU : contactArc μ fs ⊆ U) (hrU : contactArc μ fr ⊆ U) (htU : contactArc μ ft ⊆ U)
    (hsr : ∀ u ∈ contactArc μ fs, ∀ v ∈ contactArc μ fr, u 0 * v 1 < v 0 * u 1)
    (hrt : ∀ u ∈ contactArc μ fr, ∀ v ∈ contactArc μ ft, u 0 * v 1 < v 0 * u 1)
    (hst : fs (!₂[1, 0]) ≤ ft (!₂[1, 0])) (x₀ : ℤ × ℤ) (k : ℕ) (hk : 0 < k) :
    ∫⁻ ω in {ω : Config | (∀ᶠ z in toContact U, ∀ p : grid.Walk x₀ z, p.IsPath → IsGeodesic ω p →
        ∀ w ∈ p.support, w.2 ≤ x₀.2 → ‖toPlane (w - x₀)‖ ≤ (((k - 1) / 2 : ℕ) : ℝ)) ∧
      (∀ᶠ z in toContact U, ∀ p : grid.Walk (x₀ + ((k : ℤ), 0)) z, p.IsPath → IsGeodesic ω p →
        ∀ w ∈ p.support, w.2 ≤ (x₀ + ((k : ℤ), 0)).2 → ‖toPlane (w - (x₀ + ((k : ℤ), 0)))‖ ≤ (((k - 1) / 2 : ℕ) : ℝ))},
      ENNReal.ofReal
        (Filter.limsup (fun z : ℤ × ℤ => (passageTime ω x₀ z : ℝ) - passageTime ω (x₀ + ((k : ℤ), 0)) z)
            (toContact (contactArc μ fr)) -
          Filter.liminf (fun z : ℤ × ℤ => (passageTime ω x₀ z : ℝ) - passageTime ω (x₀ + ((k : ℤ), 0)) z)
            (toContact (contactArc μ fr))) ∂P ≤
      ENNReal.ofReal ((k : ℝ) * (ft (!₂[1, 0]) - fs (!₂[1, 0]))) := by
  exact ExpectedWidthBoundAux.lintegral_width_le P hP μ hμ U hU hU1 fs fr ft hs hr ht hsU hrU htU hsr hrt hst x₀ k hk

end AhlbergHoffman.Ordinary
