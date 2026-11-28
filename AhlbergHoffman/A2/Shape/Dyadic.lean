/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.Basic
public import AhlbergHoffman.A2.Shape.DiameterAux
public import AhlbergHoffman.A2.Shape.ShapeDetAux

/-!
# Dyadic squares and the fixed-root shape theorem

Deterministic statements, for every configuration `ω`. The argument is Hölder on dyadic squares, with
no maximal operator.

* Paths inside a square: joining the ordered pairs of a square `Q` of side `L` by
  horizontal-then-vertical paths inside `Q` uses each edge at most `L³` times, so
  `∑_{x, w ∈ Q} T(x, w) ≤ L³ ∑_{z ∈ Q} f_z`.
* The diameter of a dyadic square: for `p > 2`, `α = 1 - 2/p`, a square of side `2^j`
  has `max_{x, y ∈ Q} T(x, y) ≤ C_p 2^{jα} (∑_{z ∈ Q} f_z^p)^{1/p}` with
  `C_p = 10 / (1 - 2^{-α})` (paths inside a square, finite Hölder, the parent–child bound
  `T(v_{Q'}, v_Q) ≤ A_{Q'} + 4 A_Q`, and the geometric series over the dyadic chain).
* The fixed-root shape theorem, deterministic form: radial limits in every lattice direction and
  `∑_{|z|_∞ ≤ N} f_z^p ≤ C (2N+1)²` give `|T(0, z) - μ(z)| = o(|z|)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- **Paths inside a square**: `∑_{x, w ∈ Q} T(x, w) ≤ L³ ∑_{z ∈ Q} f_z`
for the square `Q = a + [0, L)²`. -/
theorem sum_sum_passageTime_square_le (ω : Config) (a : ℤ × ℤ) (L : ℕ) :
    ∑ x ∈ square a L, ∑ w ∈ square a L, (passageTime ω x w : ℝ) ≤
      (L : ℝ) ^ 3 * ∑ z ∈ square a L, vertexWeight ω z :=
  sum_sum_passageTime_square_le' ω a L

/-- **The diameter of a dyadic square**: for
`p > 2` and `α = 1 - 2/p`, any two points of a square `Q` of side `2^j` satisfy
`T(x, y) ≤ 10 / (1 - 2^{-α}) · (2^j)^α · (∑_{z ∈ Q} f_z^p)^{1/p}`. -/
theorem passageTime_le_of_mem_square {p : ℝ} (hp : 2 < p) (ω : Config) (a : ℤ × ℤ) (j : ℕ)
    {x y : ℤ × ℤ} (hx : x ∈ square a (2 ^ j)) (hy : y ∈ square a (2 ^ j)) :
    (passageTime ω x y : ℝ) ≤
      10 / (1 - (2 : ℝ) ^ (-(1 - 2 / p))) * ((2 : ℝ) ^ j) ^ (1 - 2 / p) *
        (∑ z ∈ square a (2 ^ j), vertexWeight ω z ^ p) ^ (1 / p) :=
  passageTime_le_of_mem_square' hp ω a j hx hy

/-- **The fixed-root shape theorem, deterministic form**:
if `T(0, n q)/n → μ(q)` for every `q ∈ ℤ²` and the energy `∑_{|z|_∞ ≤ N} f_z^p` is `O(N²)` for
some `p > 2`, then `|T(0, z) - μ(z)| / |z| → 0`. -/
theorem tendsto_of_radial_of_energy (μ : Seminorm ℝ Plane) {A : ℝ} (hA : ∀ v, μ v ≤ A * ‖v‖)
    {p : ℝ} (hp : 2 < p) (ω : Config)
    (hrad : ∀ q : ℤ × ℤ, Tendsto (fun n : ℕ => (passageTime ω 0 (n • q) : ℝ) / n) atTop
      (𝓝 (μ (toPlane q))))
    (hen : ∃ C : ℝ, ∀ N : ℕ, ∑ z ∈ Shape.box N, vertexWeight ω z ^ p ≤ C * (2 * N + 1) ^ 2) :
    Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ (toPlane z)| / ‖toPlane z‖) cofinite
      (𝓝 0) :=
  tendsto_of_radial_of_energy' μ hA hp ω hrad hen

end AhlbergHoffman.A2
