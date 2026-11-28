/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.Supply

/-!
# Helpers for the density of a covariant set of positive probability

The relative-distance supply `AhlbergHoffman.A2.PartB.Late.ae_exists_good_near` is phrased with the
natural-number sup norm on `ℤ × ℤ`. These lemmas translate it to the real coordinate form used in
`eq:density`, and perform the deterministic bookkeeping (finitely many exceptional points, a fixed
site) once a full-measure family of good-source statements is available.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- The natural-number sup norm of a lattice point, cast to `ℝ`, is the maximum of the absolute
values of its coordinates. -/
theorem densityAux_supNorm_cast (x : ℤ × ℤ) :
    (Shape.supNorm x : ℝ) = max |(x.1 : ℝ)| |(x.2 : ℝ)| := by
  simp [Shape.supNorm, Nat.cast_max]

/-- The sup norm of a difference of lattice points, in real coordinates. -/
theorem densityAux_supNorm_sub_cast (v x : ℤ × ℤ) :
    (Shape.supNorm (v - x) : ℝ) = max |(v.1 : ℝ) - x.1| |(v.2 : ℝ) - x.2| := by
  rw [densityAux_supNorm_cast]
  simp

/-- Deterministic part of `eq:density`. Suppose a site `v₀` is in the covariant set, and for every
`K` and every `j` the points `x` outside a finite set have a site of the covariant set at
sup distance at most `(1 / (j + 1) / (K + 1)) * |x|_∞`. Then, for every `K` and `ε > 0`, all large `N`
and every `x` with `|x|_∞ ≤ K N` have a site of the covariant set at sup distance at most `ε N`. -/
theorem densityAux_eventually_near (G : Set (ℤ × ℤ)) (v₀ : ℤ × ℤ) (hv₀ : v₀ ∈ G)
    (hgood : ∀ (K j : ℕ), ∀ᶠ x : ℤ × ℤ in cofinite, ∃ v : ℤ × ℤ, v ∈ G ∧
      (Shape.supNorm (v - x) : ℝ) ≤ (1 / ((j : ℝ) + 1) / ((K : ℝ) + 1)) * Shape.supNorm x)
    (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ℤ × ℤ,
      max |(x.1 : ℝ)| |(x.2 : ℝ)| ≤ K * N →
        ∃ v : ℤ × ℤ, v ∈ G ∧ max |(v.1 : ℝ) - x.1| |(v.2 : ℝ) - x.2| ≤ ε * N := by
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  have hjε : 1 / ((j : ℝ) + 1) ≤ ε := hj.le
  have hfin := Filter.eventually_cofinite.mp (hgood K j)
  have hbad : ∀ᶠ N : ℕ in atTop, ∀ x ∈ {x : ℤ × ℤ | ¬ ∃ v : ℤ × ℤ, v ∈ G ∧
      (Shape.supNorm (v - x) : ℝ) ≤ (1 / ((j : ℝ) + 1) / ((K : ℝ) + 1)) * Shape.supNorm x},
      max |(v₀.1 : ℝ) - x.1| |(v₀.2 : ℝ) - x.2| ≤ ε * N := by
    rw [Filter.eventually_all_finite hfin]
    intro x _
    have hlim : Tendsto (fun N : ℕ => ε * (N : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hε
    exact hlim.eventually_ge_atTop _
  filter_upwards [hbad] with N hN x hx
  by_cases hxF : x ∈ {x : ℤ × ℤ | ¬ ∃ v : ℤ × ℤ, v ∈ G ∧
      (Shape.supNorm (v - x) : ℝ) ≤ (1 / ((j : ℝ) + 1) / ((K : ℝ) + 1)) * Shape.supNorm x}
  · exact ⟨v₀, hv₀, hN x hxF⟩
  · simp only [mem_ofPred_eq, not_not] at hxF
    obtain ⟨v, hvG, hv⟩ := hxF
    refine ⟨v, hvG, ?_⟩
    rw [← densityAux_supNorm_sub_cast]
    rw [densityAux_supNorm_cast x] at hv
    have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hc : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) / ((K : ℝ) + 1) := by positivity
    have h1 : (1 / ((j : ℝ) + 1) / ((K : ℝ) + 1)) * max |(x.1 : ℝ)| |(x.2 : ℝ)| ≤
        1 / ((j : ℝ) + 1) * N := by
      calc _ ≤ (1 / ((j : ℝ) + 1) / ((K : ℝ) + 1)) * (K * N) :=
            mul_le_mul_of_nonneg_left hx hc
        _ = 1 / ((j : ℝ) + 1) * ((K : ℝ) / ((K : ℝ) + 1)) * N := by field_simp
        _ ≤ 1 / ((j : ℝ) + 1) * 1 * N := by
            gcongr
            rw [div_le_one hK1]
            linarith
        _ = 1 / ((j : ℝ) + 1) * N := by ring
    have h2 : 1 / ((j : ℝ) + 1) * N ≤ ε * N :=
      mul_le_mul_of_nonneg_right hjε hN0
    linarith

end AhlbergHoffman.A2.Prescribed
