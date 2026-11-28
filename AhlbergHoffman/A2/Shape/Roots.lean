/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.SpineErgodic
public import AhlbergHoffman.A2.Shape.RootsAux

/-!
# Remote and moving roots

With `R_a(x) = sup_z (|T(x, x + z) - μ(z)| - a |z|)₊ < ∞` (finite at every root by
the fixed-root shape estimate at every root), choose `M` with `P(R_a(0) > M) < (b/4)²`; the
square ergodic theorem for the indicator of `{R_a > M}` (density of bad sites) bounds the density of bad
sites, so every remote `x` has a good site `p` with `|p - x| ≤ b |x|`, and the triangle inequality at `p`
gives `|T(x, x + z) - μ(z)| ≤ a |z| + (2a + 2c_μ) b |x| + 2M` (remote roots; the deterministic steps are
`R418.exists_good_near` and `R418.abs_sub_le_of_near` of `R418/Metric/Moving.lean`). The
moving-root estimate follows from the remote-root estimate and the fixed-root estimate at the
finitely many near roots (deterministic).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- **The shape estimate at every root**: the fixed-root shape event intersected over all countable
translates. -/
theorem ae_forall_root_tendsto_of_isShapeNorm {P : Measure Config}
    (hinv : IsTranslationInvariant P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Tendsto (fun z : ℤ × ℤ =>
      |(passageTime ω x (x + z) : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0) :=
  ae_forall_root_tendsto_of_isShapeNorm' hinv hμ

open Classical in
/-- **Density of bad sites** (square averages of an indicator): if
`P(A) < θ`, then almost surely the sites `p ∈ [-r, r]²` with `θ_p ω ∈ A` number at most
`θ (2r+1)²` for all large `r`. -/
theorem ae_eventually_card_filter_le_of_ergodic {P : Measure Config} [IsProbabilityMeasure P]
    (hP : IsTranslationErgodic P) {A : Set Config} (hA : MeasurableSet A) {θ : ℝ}
    (hθ : P.real A < θ) :
    ∀ᵐ ω ∂P, ∃ r₀ : ℕ, ∀ r ≥ r₀,
      (((Shape.box r).filter fun p => latticeShift p ω ∈ A).card : ℝ) ≤ θ * (2 * r + 1) ^ 2 :=
  ae_eventually_card_filter_le_of_ergodic' hP hA hθ

/-- **Remote roots** (the root-shape estimate for a shape norm `μ`). -/
theorem ae_remote_roots_of_isShapeNorm {P : Measure Config} [IsProbabilityMeasure P]
    (hP : IsTranslationErgodic P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ η : ℝ, 0 < η → ∃ N₀ : ℝ, ∀ x : ℤ × ℤ, N₀ ≤ ‖toPlane x‖ → ∀ z : ℤ × ℤ,
      |(passageTime ω x (x + z) : ℝ) - μ.1 (toPlane z)| ≤ η * max ‖toPlane x‖ ‖toPlane z‖ :=
  ae_remote_roots_of_isShapeNorm' hP hμ

/-- **Moving roots from remote roots, deterministic form**: the root-shape estimate
together with fixed-root shape on bounded roots gives the moving-root estimate. -/
theorem moving_roots_of_remote_roots (ω : Config) (g : ℤ × ℤ → ℝ)
    (hfar : ∀ η : ℝ, 0 < η → ∃ N₀ : ℝ, ∀ x : ℤ × ℤ, N₀ ≤ ‖toPlane x‖ → ∀ z : ℤ × ℤ,
      |(passageTime ω x (x + z) : ℝ) - g z| ≤ η * max ‖toPlane x‖ ‖toPlane z‖)
    (hroot : ∀ x : ℤ × ℤ, Tendsto (fun z : ℤ × ℤ =>
      |(passageTime ω x (x + z) : ℝ) - g z| / ‖toPlane z‖) cofinite (𝓝 0))
    (R η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : ℤ × ℤ, (|(x.1 : ℝ)| ≤ R * n ∧ |(x.2 : ℝ)| ≤ R * n) →
      (|(y.1 : ℝ)| ≤ R * n ∧ |(y.2 : ℝ)| ≤ R * n) →
        |(passageTime ω x y : ℝ) - g (y - x)| ≤ η * n :=
  moving_roots_of_remote_roots' ω g hfar hroot R η hη

end AhlbergHoffman.A2
