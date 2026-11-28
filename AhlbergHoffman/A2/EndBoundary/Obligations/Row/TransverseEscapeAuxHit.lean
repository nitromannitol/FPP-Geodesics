/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.EscapeHit
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.Finite

/-!
# One fixed hit of the block for infinitely many sites

Part IV, (6.2) and Section 6. If the excess `d_q(y_i) = (B⁺ + B⁻)(y_i, q_0)` is below
a fixed bound for infinitely many sites `y_i`, then, by the block bounds of `lem:oneblock` and the
escape-hit lemma, each such site hits the finite interval `q[K + 1, m]`, so one pair `(w, σ)` with
`T(y_i, w) = B_σ(y_i, w)` serves infinitely many sites (pigeonhole over the finitely many pairs).

* `transverseEscape_fixed_hit`: the pigeonhole statement.
-/

public section

open Filter Set Topology
open scoped NNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- **One fixed hit for infinitely many sites.** On a metric configuration, if the excess of a bigeodesic
with block bounds is below a fixed bound at infinitely many of the sites `y i`, then one site `w` and one
sign `σ` satisfy `T(y_i, w) = B_σ(y_i, w)` for infinitely many `i`. -/
theorem transverseEscape_fixed_hit (ω : Config) (hω : IsMetricConfig ω) (q : ℤ → ℤ × ℤ)
    (hq : ∀ j : ℤ, grid.Adj (q j) (q (j + 1))) (hinj : Function.Injective q)
    (hbi : IsBigeodesic ω q) (hbb : HasBlockBounds ω q hq) (Bp Bm : ℤ × ℤ → ℤ × ℤ → ℝ)
    (hBp : IsBusemann ω (fun k : ℕ => q (k : ℤ)) Bp)
    (hBm : IsBusemann ω (fun k : ℕ => q (-(k : ℤ))) Bm) (y : ℤ → ℤ × ℤ) (b : ℝ)
    (hfreq : ∃ᶠ i in cofinite, Bp (y i) (q 0) + Bm (y i) (q 0) < b) :
    ∃ (w : ℤ × ℤ) (σ : Bool), ∃ᶠ i in cofinite,
      (passageTime ω (y i) w : ℝ) = if σ then Bp (y i) w else Bm (y i) w := by
  obtain ⟨K, hK⟩ := exists_nat_ge b
  obtain ⟨m, hKm, hblock⟩ := (hbb (K + 1) (by omega)).1
  by_contra hcon
  push Not at hcon
  have hfin : (q '' Set.Icc ((K + 1 : ℕ) : ℤ) (m : ℤ)).Finite := (Set.finite_Icc _ _).image q
  have hev : ∀ᶠ i in cofinite, ∀ w ∈ q '' Set.Icc ((K + 1 : ℕ) : ℤ) (m : ℤ), ∀ σ : Bool,
      ¬ ((passageTime ω (y i) w : ℝ) = if σ then Bp (y i) w else Bm (y i) w) := by
    rw [Filter.eventually_all_finite hfin]
    intro w _
    rw [Filter.eventually_all]
    intro σ
    exact hcon w σ
  obtain ⟨i, hi1, hi2⟩ := (hfreq.and_eventually hev).exists
  have hlt : Bp (y i) (q 0) + Bm (y i) (q 0) < ((K + 1 : ℕ) : ℝ) := by
    have : b ≤ ((K + 1 : ℕ) : ℝ) := by push_cast; linarith
    linarith
  obtain ⟨w, σ, hw, hhit⟩ := exists_blockHit_of_small_excess ω hω q hq hinj hbi Bp Bm hBp hBm
    ((K + 1 : ℕ) : ℤ) (m : ℤ) (by positivity) (by exact_mod_cast hKm) ((K + 1 : ℕ) : ℝ) hblock
    (y i) hlt
  exact hi2 w hw σ hhit

end AhlbergHoffman.A2.EndBoundary
