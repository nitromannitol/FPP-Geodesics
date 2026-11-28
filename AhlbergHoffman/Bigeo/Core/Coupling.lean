/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core.Chart
public import Mathlib.Probability.ProductMeasure

/-!
# The horizontal-cut coupling

In a chart with coordinates `(w₁, w₂)`:
* `cutRow J n` = `H_n = {z : z₂ = -n}` and `upperEdges J n` = `𝓔_n^+ = {{x, y} : x₂ ≥ -n, y₂ ≥ -n}`;
* `AuxConfig` = `Ω_aux`: an array `Ξ = (A^{(n)}, D^{(n)})_{n}` of pairs of configurations (index `n : ℕ`; the
  usual index is `n ≥ 1`), with law `auxLaw P`, the product of copies of `P ⊗ P` (i.i.d. copies of `P`);
* `cutV J n U Ξ` = `V_n` (the weights of `U` on `𝓔_n^+`, those of `A^{(n)}` elsewhere) and `cutW J n U Ξ` =
  `W_n` (those of `D^{(n)}` on `𝓔_n^+`, those of `U` elsewhere).
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.Bigeo

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- The horizontal cut `H_n = {z ∈ ℤ² : z₂ = -n}` in chart coordinates (line 1337). -/
def cutRow (J : Chart μ D₀) (n : ℕ) : Set (ℤ × ℤ) := {z | J.x2 z = -(n : ℤ)}

/-- `𝓔_n^+ = {{x, y} ∈ 𝓔 : x₂ ≥ -n, y₂ ≥ -n}` in chart coordinates (line 1337). -/
def upperEdges (J : Chart μ D₀) (n : ℕ) : Set Edge :=
  {e | ∀ w ∈ (e : Sym2 (ℤ × ℤ)), -(n : ℤ) ≤ J.x2 w}

/-- The auxiliary array `Ξ = (A^{(n)}, D^{(n)})_n` of pairs of configurations (line 1338). -/
abbrev AuxConfig : Type := ℕ → Config × Config

/-- The law `P_aux` of the auxiliary array: i.i.d. copies of `P` (line 1338). -/
noncomputable def auxLaw (P : Measure Config) [IsProbabilityMeasure P] : Measure AuxConfig :=
  Measure.infinitePi fun _ : ℕ => P.prod P

open Classical in
/-- `V_n` (display `eq:cut-coupling`): the weights of `U` on `𝓔_n^+` and those of `A^{(n)}` elsewhere. -/
noncomputable def cutV (J : Chart μ D₀) (n : ℕ) (U : Config) (Ξ : AuxConfig) : Config :=
  fun e => if e ∈ upperEdges J n then U e else (Ξ n).1 e

open Classical in
/-- `W_n` (display `eq:cut-coupling`): the weights of `D^{(n)}` on `𝓔_n^+` and those of `U` elsewhere. -/
noncomputable def cutW (J : Chart μ D₀) (n : ℕ) (U : Config) (Ξ : AuxConfig) : Config :=
  fun e => if e ∈ upperEdges J n then (Ξ n).2 e else U e

instance (P : Measure Config) [IsProbabilityMeasure P] : IsProbabilityMeasure (auxLaw P) := by
  unfold auxLaw; infer_instance

theorem measurable_cutV (J : Chart μ D₀) (n : ℕ) :
    Measurable fun p : Config × AuxConfig => cutV J n p.1 p.2 := by
  classical
  refine measurable_pi_iff.2 fun e => ?_
  by_cases he : e ∈ upperEdges J n
  · simp only [cutV, he, ite_true]
    exact (measurable_pi_apply e).comp measurable_fst
  · simp only [cutV, he, ite_false]
    exact (measurable_pi_apply e).comp
      (measurable_fst.comp ((measurable_pi_apply n).comp measurable_snd))

theorem measurable_cutW (J : Chart μ D₀) (n : ℕ) :
    Measurable fun p : Config × AuxConfig => cutW J n p.1 p.2 := by
  classical
  refine measurable_pi_iff.2 fun e => ?_
  by_cases he : e ∈ upperEdges J n
  · simp only [cutW, he, ite_true]
    exact (measurable_pi_apply e).comp
      (measurable_snd.comp ((measurable_pi_apply n).comp measurable_snd))
  · simp only [cutW, he, ite_false]
    exact (measurable_pi_apply e).comp measurable_fst

theorem cutV_of_mem {J : Chart μ D₀} {n : ℕ} {U : Config} {Ξ : AuxConfig} {e : Edge}
    (he : e ∈ upperEdges J n) : cutV J n U Ξ e = U e := by
  simp [cutV, he]

theorem cutW_of_not_mem {J : Chart μ D₀} {n : ℕ} {U : Config} {Ξ : AuxConfig} {e : Edge}
    (he : e ∉ upperEdges J n) : cutW J n U Ξ e = U e := by
  simp [cutW, he]

end AhlbergHoffman.Bigeo
