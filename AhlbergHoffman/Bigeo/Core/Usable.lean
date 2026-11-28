/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core.Paths
public import AhlbergHoffman.Statements.HEdge
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# The edge law, usable thresholds, weight-usable edges

* `edgeLaw P`: the common law `ν` of the edge weights, the law of the weight of the horizontal edge at
  the origin (under (A1), `P = ν^E`, so every edge has this law).
* `IsUsableThresholds ν a₀ b₀`: `a₀ < b₀`, `p_a = ν([0, a₀]) > 0` and
  `q = ν([0, b₀)) < 1/64` (then `p_b = 1 - q > 63/64`). (One also asks `a_inf < a₀`; under (A1) it
  follows from `p_a > 0` and atomlessness.)
* `usableCount ω b₀ p`: the number of weight-usable edges (`t_e ≥ b₀`) along a walk, counted along its steps
  (for a simple path, the number of its weight-usable edges).
* `usableFrom b₀ n₀ x`: `U_{n₀}(x)`, every simple path from `x` of length `d ≥ n₀` has at least
  `d/2` weight-usable edges.
* `usableBox b₀ n`: `U_n^edge`, every simple path starting in `[-3n, 3n]²` of length
  `j ≥ n/2` has at least `j/2` weight-usable edges.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace AhlbergHoffman.Bigeo

/-- **The edge law `ν`** (line 99): the law of the weight of the horizontal edge at the origin. -/
noncomputable def edgeLaw (P : Measure Config) : Measure ℝ≥0 :=
  P.map (fun ω : Config => ω (hEdge 0))

/-- **Usable thresholds** (display `eq:usable-thresh`): `a₀ < b₀`, `p_a = ν([0, a₀]) > 0`,
`q = ν([0, b₀)) < 1/64`. -/
def IsUsableThresholds (ν : Measure ℝ≥0) (a₀ b₀ : ℝ≥0) : Prop :=
  a₀ < b₀ ∧ 0 < ν (Iic a₀) ∧ ν (Iio b₀) < 1 / 64

open Classical in
/-- The number of **weight-usable** steps (`t_e ≥ b₀`) of a walk. -/
noncomputable def usableCount (ω : Config) (b₀ : ℝ≥0) {u v : ℤ × ℤ} (p : grid.Walk u v) : ℕ :=
  p.darts.countP fun d => decide (b₀ ≤ ω ⟨d.edge, d.edge_mem⟩)

/-- **`U_{n₀}(x)`**: every simple path from `x` of length `d ≥ n₀` has at least
`d/2` weight-usable edges. -/
def usableFrom (b₀ : ℝ≥0) (n₀ : ℕ) (x : ℤ × ℤ) : Set Config :=
  {ω | ∀ (y : ℤ × ℤ) (p : grid.Walk x y), p.IsPath → n₀ ≤ p.length →
    p.length ≤ 2 * usableCount ω b₀ p}

/-- **`U_n^edge`** (display `eq:Un-tail`): every simple path starting in `[-3n, 3n]² ∩ ℤ²` of length
`j ≥ n/2` has at least `j/2` weight-usable edges. -/
def usableBox (b₀ : ℝ≥0) (n : ℕ) : Set Config :=
  {ω | ∀ x : ℤ × ℤ, |x.1| ≤ 3 * (n : ℤ) → |x.2| ≤ 3 * (n : ℤ) →
    ∀ (y : ℤ × ℤ) (p : grid.Walk x y), p.IsPath → n ≤ 2 * p.length →
      p.length ≤ 2 * usableCount ω b₀ p}

theorem usableCount_le_length (ω : Config) (b₀ : ℝ≥0) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    usableCount ω b₀ p ≤ p.length := by
  unfold usableCount
  exact (List.countP_le_length).trans (le_of_eq p.length_darts)

theorem usableFrom_mono (b₀ : ℝ≥0) {n₀ n₁ : ℕ} (h : n₀ ≤ n₁) (x : ℤ × ℤ) :
    usableFrom b₀ n₀ x ⊆ usableFrom b₀ n₁ x :=
  fun _ hω y p hp hl => hω y p hp (h.trans hl)

end AhlbergHoffman.Bigeo
