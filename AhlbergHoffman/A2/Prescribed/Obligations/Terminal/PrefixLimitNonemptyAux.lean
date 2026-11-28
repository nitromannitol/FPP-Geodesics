/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.R418.Basic.Plane
public import AhlbergHoffman.R418.Exist.MeanLimit
public import AhlbergHoffman.R418.Trap.Shift
public import AhlbergHoffman.R418.Trap.Walk

/-!
# Helpers for `prefixLimitSet_nonempty`

* `prefixLimitAux_terminalTail_nonempty`: every tail of the terminal filter `z → U` contains a
  lattice point (round `N u` for a point `u` of `U` and `N` large);
* `prefixLimitAux_length_gt`: a walk from `x` to a terminal of a deep tail is long.
-/

public section

open Set

namespace AhlbergHoffman.A2.Prescribed

/-- Every tail `terminalTail U (j + 1)` of the terminal filter is nonempty: the lattice points
closest to `N u`, for `u ∈ U` and `N = 2 j + 4`, lie in it. -/
theorem prefixLimitAux_terminalTail_nonempty {U : Set Plane} (hUne : U.Nonempty)
    (hU1 : ∀ u ∈ U, ‖u‖ = 1) (j : ℕ) : (terminalTail U (j + 1)).Nonempty := by
  obtain ⟨u, hu⟩ := hUne
  have hu1 := hU1 u hu
  set N : ℝ := 2 * (j : ℝ) + 4 with hN
  have hNpos : 0 < N := by positivity
  obtain ⟨z, hz⟩ := R418.Exist.exists_round_point (N • u)
  have hb : ‖N • u‖ = N := by
    rw [norm_smul, hu1, Real.norm_eq_abs, abs_of_pos hNpos, mul_one]
  have hnorm : N - 1 ≤ ‖toPlane z‖ := by
    have h := abs_norm_sub_norm_le (toPlane z) (N • u)
    rw [abs_le] at h
    linarith [h.1]
  have hb0 : N • u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hb
    exact hNpos.ne hb
  refine ⟨z, ?_, ?_⟩
  · -- escape of the terminal
    have h1 := R418.norm_toPlane_le_abs_add_abs z
    have h2 : (j : ℝ) + 1 < max |(z.1 : ℝ)| |(z.2 : ℝ)| := by
      rcases le_total |(z.1 : ℝ)| |(z.2 : ℝ)| with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    have h3 : ((j + 1 : ℕ) : ℤ) < max |z.1| |z.2| := by
      have : (((j + 1 : ℕ) : ℤ) : ℝ) < ((max |z.1| |z.2| : ℤ) : ℝ) := by
        push_cast
        exact h2
      exact_mod_cast this
    exact h3
  · -- the direction of the terminal is close to `u`
    have hupos : 0 < (((j + 1 : ℕ) : ℝ)) := by positivity
    have hdist : dist (unitDir z) u ≤ 2 / N := by
      have hs : ‖N • u‖⁻¹ • (N • u) = u := by
        rw [hb, smul_smul, inv_mul_cancel₀ hNpos.ne', one_smul]
      rw [dist_eq_norm]
      have := R418.Trap.norm_unitDir_sub_le (a := toPlane z) (b := N • u) hb0
      rw [hs, hb] at this
      refine this.trans ?_
      rw [div_le_div_iff_of_pos_right hNpos]
      linarith
    have hinf : Metric.infDist (unitDir z) U ≤ dist (unitDir z) u := Metric.infDist_le_dist_of_mem hu
    refine lt_of_le_of_lt (hinf.trans hdist) ?_
    rw [div_lt_div_iff₀ hNpos hupos]
    push_cast
    rw [hN]
    nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- A walk from `x` to a terminal of the tail `terminalTail U (j + 1)` has length at least
`j + 2 - |x₁| - |x₂|`. -/
theorem prefixLimitAux_length_gt {U : Set Plane} {j : ℕ} {x z : ℤ × ℤ}
    (hz : z ∈ terminalTail U (j + 1)) (p : grid.Walk x z) :
    (j : ℤ) + 2 ≤ (p.length : ℤ) + |x.1| + |x.2| := by
  have hbox : |(p.getVert p.length).1 - x.1| ≤ (p.length : ℤ) ∧
      |(p.getVert p.length).2 - x.2| ≤ (p.length : ℤ) :=
    R418.Trap.getVert_mem_pathBox p p.length (Set.mem_univ _)
  rw [SimpleGraph.Walk.getVert_length] at hbox
  obtain ⟨h1, h2⟩ := hbox
  have hz1 : ((j + 1 : ℕ) : ℤ) < max |z.1| |z.2| := hz.1
  push_cast at hz1
  rw [abs_le] at h1 h2
  rcases lt_max_iff.1 hz1 with h | h
  · rcases abs_cases z.1 with ⟨e, _⟩ | ⟨e, _⟩ <;>
      rcases abs_cases x.1 with ⟨e', _⟩ | ⟨e', _⟩ <;>
        rcases abs_cases x.2 with ⟨e'', _⟩ | ⟨e'', _⟩ <;> omega
  · rcases abs_cases z.2 with ⟨e, _⟩ | ⟨e, _⟩ <;>
      rcases abs_cases x.1 with ⟨e', _⟩ | ⟨e', _⟩ <;>
        rcases abs_cases x.2 with ⟨e'', _⟩ | ⟨e'', _⟩ <;> omega

end AhlbergHoffman.A2.Prescribed
