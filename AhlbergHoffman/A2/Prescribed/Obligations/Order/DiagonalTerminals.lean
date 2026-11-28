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
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.DiagonalTerminalsAux

/-!
# Deterministic terminals along which differences converge to the limit field
Part III, Section 4.3 ("choose one deterministic terminal z_i ... so that all these equalities hold with probability at least 1 - 2^{-i}. Summable errors give Delta_{z_i} -> B almost surely at all pairs"); the terminals are deterministic with summable errors, not sample-dependent diagonal terminals.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Deterministic terminals along which differences converge to the limit field** (Part III, Section 4.3). Let `bs n → b` almost surely at all pairs, and let, for each `n`, the differences to the terminals
`z n k` almost surely eventually equal `bs n` at every pair, with `z n k ∈ S n` eventually in `k`. Then there are
deterministic `ζ n = z n (k n) ∈ S n` such that almost surely `T(x, ζ n) - T(y, ζ n) → b x y` at every pair. -/
theorem exists_terminals_tendsto_limit (P : Measure Config) [IsProbabilityMeasure P]
    (bs : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (b : Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hbs : ∀ n x y, Measurable fun ω => bs n ω x y)
    (hlim : ∀ᵐ ω ∂P, ∀ x y : ℤ × ℤ, Tendsto (fun n => bs n ω x y) atTop (𝓝 (b ω x y)))
    (z : ℕ → ℕ → ℤ × ℤ) (S : ℕ → Set (ℤ × ℤ)) (hzS : ∀ n, ∀ᶠ k in atTop, z n k ∈ S n)
    (hlate : ∀ n, ∀ᵐ ω ∂P, ∀ x y : ℤ × ℤ, ∀ᶠ k in atTop,
      (passageTime ω x (z n k) : ℝ) - passageTime ω y (z n k) = bs n ω x y) :
    ∃ ζ : ℕ → ℤ × ℤ, (∀ n, ζ n ∈ S n) ∧ ∀ᵐ ω ∂P, ∀ x y : ℤ × ℤ,
      Tendsto (fun n => (passageTime ω x (ζ n) : ℝ) - passageTime ω y (ζ n)) atTop (𝓝 (b ω x y)) := by
  classical
  have hex : ∀ n, ∃ k, z n k ∈ S n ∧ P (diagTermBad bs z n k) ≤ (2⁻¹ : ENNReal) ^ n :=
    fun n => diagTermBad_exists_index P bs hbs z S hzS hlate n
  choose k hkS hkP using hex
  refine ⟨fun n => z n (k n), hkS, ?_⟩
  have hsum : ∑' n, P (diagTermBad bs z n (k n)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hkP)
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_ne_top
  filter_upwards [ae_eventually_notMem hsum, hlim] with ω hω hω'
  intro x y
  refine Tendsto.congr' ?_ (hω' x y)
  filter_upwards [hω, diagTermBox_eventually x, diagTermBox_eventually y] with n hn hx hy
  by_contra hne
  exact hn ⟨x, hx, y, hy, fun h => hne h.symm⟩

end AhlbergHoffman.A2.Prescribed
