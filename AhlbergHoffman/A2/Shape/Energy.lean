/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.SpineErgodic
public import AhlbergHoffman.A2.Shape.Moments
public import AhlbergHoffman.A2.Shape.DyadicAux

/-!
# The energy of large boxes

The function `f_0^p` is integrable by A2 (ii). The full-group square ergodic theorem gives
`∑_{z ∈ K_{2^k}} f_z^p ≤ C(ω) 2^{2k}` for all sufficiently large `k`. With the exponent chosen in
`(2, q)` for the `q > 2` of the moment bound on `f_0`, `f_0^p ∈ L^{q/p}` with `q/p > 1`, so the lattice square ergodic
theorem (`Spine.ae_tendsto_latticeSquareAverage`, which needs `r > 1`) applies; with `f_z = f_0 ∘ θ_z`
the averages `(2N+1)⁻² ∑_{|z|_∞ ≤ N} f_z^p` converge, hence are bounded.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- **Energy bound**: for some `p > 2`, almost surely
`∑_{|z|_∞ ≤ N} f_z^p ≤ C (2N+1)²` for all `N`, with `C` depending on `ω`. -/
theorem exists_ae_energy_bound {P : Measure Config} [IsProbabilityMeasure P]
    (hP : IsTranslationErgodic P) (hm : HasMomentTwoPlus P) :
    ∃ p : ℝ, 2 < p ∧ ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ N : ℕ,
      ∑ z ∈ Shape.box N, vertexWeight ω z ^ p ≤ C * (2 * N + 1) ^ 2 := by
  obtain ⟨q, hq, hf⟩ := exists_memLp_vertexWeight hm
  set p : ℝ := (2 + q) / 2 with hpdef
  have hp2 : 2 < p := by rw [hpdef]; linarith
  have hpq : p < q := by rw [hpdef]; linarith
  have hp0 : 0 < p := by linarith
  refine ⟨p, hp2, ?_⟩
  have hF : MemLp (fun ω => vertexWeight ω 0 ^ p) (ENNReal.ofReal (q / p)) P := by
    have h := hf.norm_rpow_div (ENNReal.ofReal p)
    rw [ENNReal.toReal_ofReal hp0.le, ← ENNReal.ofReal_div_of_pos hp0] at h
    have e : (fun x : Config => ‖vertexWeight x 0‖ ^ p) = fun ω => vertexWeight ω 0 ^ p := by
      funext x
      rw [Real.norm_of_nonneg (vertexWeight_nonneg x 0)]
    rwa [e] at h
  have hr : (1 : ℝ≥0∞) < ENNReal.ofReal (q / p) := by
    rw [← ENNReal.ofReal_one]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    rw [one_lt_div hp0]
    exact hpq
  filter_upwards [Spine.ae_tendsto_latticeSquareAverage P hP hr hF] with ω hω
  obtain ⟨B, hB⟩ := hω.bddAbove_range
  refine ⟨B, fun N => ?_⟩
  have h := hB ⟨N, rfl⟩
  have hpos : (0 : ℝ) < (2 * N + 1) ^ 2 := by positivity
  rw [div_le_iff₀ hpos] at h
  have e : ∑ i ∈ Finset.Icc (-(N : ℤ)) N, ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
      vertexWeight (latticeShift (i, j) ω) 0 ^ p = ∑ z ∈ Shape.box N, vertexWeight ω z ^ p := by
    rw [Shape.box, Finset.sum_product]
    simp only [vertexWeight_latticeShift]
  rw [e] at h
  exact h

end AhlbergHoffman.A2
