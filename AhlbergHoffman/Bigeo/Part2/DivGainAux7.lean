/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part2.DivGainAux6

/-!
# Helpers for P2-17: the gain along a set of region edges
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

open Classical in
theorem gain_sum_ge (S : PertSetup μ D₀) (P : Measure Config) {k : ℤ} {R : ℕ}
    {ω : TripleConfig} (hZ : ∀ e, S.b₀ ≤ raiseVar ω e) (E : Finset Edge)
    (hE : ∀ e ∈ E, e ∈ S.region k R) :
    ((S.b₀ : ℝ) - S.a₀) * ((E.filter fun e => S.ξ P e ω).card : ℝ) ≤
      ∑ e ∈ E, ((S.env P k R ω e : ℝ) - baseEnv ω e) := by
  have hcard : ((E.filter fun e => S.ξ P e ω).card : ℝ) = ∑ e ∈ E, if S.ξ P e ω then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
  rw [hcard, Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  have hX : S.env P k R ω e = S.Xhat P ω e := S.env_of_mem P (hE e he)
  by_cases hξ : S.ξ P e ω
  · have h1 : S.Xhat P ω e = raiseVar ω e := by simp [PertSetup.Xhat, hξ]
    have h2 : baseEnv ω e ≤ S.a₀ := hξ.1
    have h3 := hZ e
    rw [hX, h1]
    simp only [hξ, ite_true, mul_one]
    have : (S.b₀ : ℝ) ≤ raiseVar ω e := by exact_mod_cast h3
    have h2' : (baseEnv ω e : ℝ) ≤ S.a₀ := by exact_mod_cast h2
    linarith
  · have h1 : S.Xhat P ω e = baseEnv ω e := by simp [PertSetup.Xhat, hξ]
    rw [hX, h1]
    simp [hξ]

end AhlbergHoffman.Bigeo.Part2
