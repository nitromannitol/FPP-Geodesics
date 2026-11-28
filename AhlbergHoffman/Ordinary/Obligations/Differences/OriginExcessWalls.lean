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
public import AhlbergHoffman.Infra.Shape.Lattice
import AhlbergHoffman.Ordinary.Obligations.Differences.OriginExcessWallsAuxAssembly

/-!
# The lower bound of (7.3) for a bracket of two walls

Source: Part I, Section 7 ((7.3), lower bound: cancellation at the hit tail vertex, (W), (M), error max_Q μ(u - Q̂) + o(1)).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The lower bound of (7.3) for a bracket of two walls** (Part I, Section 7). Suppose rooted shape and the box
estimate (M) hold for `ω`, and `w 0`, `w 1` are two periodic walls through `0` (simple lattice lines with
`w i (j N_i) = j Q_i`) satisfying the wall estimate (W), with directions `v i = Q_i / |Q_i|` at an angle below `90°` and
`u` strictly between them. Let `R n → ∞`, `p n = -R n u + O(1)` and `z n` far with `|z n| / R n → ∞`, `ẑ n → u`.
Then for every `λ < 1` and `ε > 0`, for all large `n` the excess of passage from `p n` to `z n` through `0` is at most
`(max_i (μ(u) - λ μ(v i) + μ(u - v i)) + ε) R n`. -/
theorem eventually_passExcess_le_of_two_walls (ω : Config) (μ : PlaneNorm)
    (hroot : Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0))
    (hM : ∀ A : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop, ∀ x y : ℤ × ℤ, Shape.supNorm x ≤ A * R →
      Shape.supNorm y ≤ A * R → |(passageTime ω x y : ℝ) - μ.1 (toPlane y - toPlane x)| ≤ ε * R)
    (w : Fin 2 → ℤ → ℤ × ℤ) (N : Fin 2 → ℕ+) (Q : Fin 2 → ℤ × ℤ) (v : Fin 2 → Plane)
    (hadj : ∀ i n, grid.Adj (w i n) (w i (n + 1))) (hinj : ∀ i, Function.Injective (w i)) (h0 : ∀ i, w i 0 = 0)
    (hper : ∀ i (j : ℤ), w i (j * N i) = j • Q i) (hv : ∀ i, v i = ‖toPlane (Q i)‖⁻¹ • toPlane (Q i))
    (hW : ∀ i, ∀ lam : ℝ, lam < 1 → ∃ C : ℝ, ∀ s t : ℤ, s < 0 → 0 ≤ t →
      lam * passageTime ω (w i s) (w i 0) - C ≤ (passageTime ω (w i s) (w i t) : ℝ) - passageTime ω (w i 0) (w i t))
    (hne : v 0 ≠ v 1) (harc : 0 < inner ℝ (v 0) (v 1)) (u : Plane) (hu : ‖u‖ = 1)
    (hbr : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ u = c₁ • v 0 + c₂ • v 1) (R : ℕ → ℕ) (hR : Tendsto R atTop atTop)
    (p z : ℕ → ℤ × ℤ) (hp : ∃ C : ℝ, ∀ n, ‖toPlane (p n) + (R n : ℝ) • u‖ ≤ C)
    (hz : Tendsto (fun n => ‖toPlane (z n)‖ / R n) atTop atTop)
    (hzu : Tendsto (fun n => unitDir (z n)) atTop (𝓝 u)) (lam ε : ℝ) (hlam : lam < 1) (hε : 0 < ε) :
    ∀ᶠ n in atTop, passExcess ω 0 (p n) (z n) ≤
      (max (μ.1 u - lam * μ.1 (v 0) + μ.1 (u - v 0)) (μ.1 u - lam * μ.1 (v 1) + μ.1 (u - v 1)) + ε) * R n := by
  -- rooted shape is not needed: the box estimate (M) already gives all three passage times
  have _ := hroot
  exact OriginExcessWallsAux.passExcess_le_of_two_walls_main ω μ hM w N Q v hadj hinj h0 hper hv hW hne harc u hu hbr
    R hR p z hp hz hzu lam ε hlam hε

end AhlbergHoffman.Ordinary
