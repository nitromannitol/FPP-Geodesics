/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Prescribed.Core.Staircase
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Infra.Planar.Lattice
public import AhlbergHoffman.Infra.Shape.Norm
public import AhlbergHoffman.Infra.Shape.Radial

/-!
# Helpers for the lower bound of the side distance

* `wallLowerBound_sideDist_lt_top`: two vertices `ℓ m`, `ℓ n` (`m ≤ n`) of a line contained in `S` have a
  finite intrinsic distance in `S` (walk along the line);
* `wallLowerBound_exists_linear_lower`: on the rooted shape event, a sequence of lattice points at `ℓ¹`
  distance `i` from `x` has passage time to `x` at least `c₁ i - c₂`, with `c₁ > 0`.
-/

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- A line contained in `S` gives, for `m ≤ n`, a walk inside `S` from `ℓ m` to `ℓ n`. -/
theorem wallLowerBound_exists_walk {ℓ : ℤ → ℤ × ℤ} (hℓ : Planar.IsLine Planar.squareLattice ℓ)
    {S : Set (ℤ × ℤ)} (hS : Set.range ℓ ⊆ S) (m : ℤ) :
    ∀ n : ℤ, m ≤ n → ∃ p : grid.Walk (ℓ m) (ℓ n), ∀ v ∈ p.support, v ∈ S := by
  have hg : grid = Planar.squareLattice := Planar.squareLattice_eq_fromRel.symm
  intro n hmn
  induction n, hmn using Int.leInduction with
  | base => exact ⟨SimpleGraph.Walk.nil, by simpa using hS ⟨m, rfl⟩⟩
  | succ n _ ih =>
    obtain ⟨p, hp⟩ := ih
    have hadj : grid.Adj (ℓ n) (ℓ (n + 1)) := by
      rw [hg]
      exact hℓ.adj n
    refine ⟨p.concat hadj, fun v hv => ?_⟩
    rw [SimpleGraph.Walk.support_concat, List.mem_append,
      List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact hp v hv
    · exact hS ⟨n + 1, rfl⟩

/-- Two vertices `ℓ m`, `ℓ n` (`m ≤ n`) of a line contained in `S` are at finite intrinsic distance. -/
theorem wallLowerBound_sideDist_lt_top (ω : Config) {ℓ : ℤ → ℤ × ℤ}
    (hℓ : Planar.IsLine Planar.squareLattice ℓ) {S : Set (ℤ × ℤ)} (hS : Set.range ℓ ⊆ S)
    {m n : ℤ} (hmn : m ≤ n) : sideDist ω S (ℓ m) (ℓ n) ≠ ⊤ := by
  obtain ⟨p, hp⟩ := wallLowerBound_exists_walk hℓ hS m n hmn
  exact (sideDist_lt_top ω S p hp).ne

/-- **Linear growth of the passage time to the root** on the rooted shape event. If `p i` is at `ℓ¹`
distance `i` from `x`, then `T(p i, x) ≥ c₁ i - c₂` for some `c₁ > 0`, `c₂`. -/
theorem wallLowerBound_exists_linear_lower (μ : PlaneNorm) (ω : Config) (hω : IsShapeConfig μ ω)
    (x : ℤ × ℤ) (p : ℕ → ℤ × ℤ) (hp : ∀ i : ℕ, |(p i).1 - x.1| + |(p i).2 - x.2| = (i : ℤ)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ i : ℕ, c₁ * i - c₂ ≤ (passageTime ω (p i) x : ℝ) := by
  obtain ⟨c, hc, hcμ⟩ := Convex.exists_pos_mul_norm_le μ.2
  have hev := (hω.tendsto x).eventually (eventually_lt_nhds (half_pos hc))
  rw [eventually_cofinite] at hev
  obtain ⟨R, hR⟩ := (hev.image fun z : ℤ × ℤ => |z.1| + |z.2|).bddAbove
  refine ⟨c / 4, c / 4 * (max R 0 : ℤ), by positivity, fun i => ?_⟩
  have hT0 : (0 : ℝ) ≤ passageTime ω (p i) x := NNReal.coe_nonneg _
  by_cases hi : (i : ℤ) ≤ max R 0
  · have hi' : (i : ℝ) ≤ ((max R 0 : ℤ) : ℝ) := by exact_mod_cast hi
    nlinarith
  · replace hi := not_le.mp hi
    set z : ℤ × ℤ := p i - x with hz
    have hzl1 : |z.1| + |z.2| = (i : ℤ) := by simpa [hz] using hp i
    have hzF : z ∉ {z : ℤ × ℤ | ¬ (|(passageTime ω x (x + z) : ℝ) - μ.1 (toPlane z)| /
        ‖toPlane z‖ < c / 2)} := by
      intro hmem
      have h := hR ⟨z, hmem, rfl⟩
      simp only [hzl1] at h
      omega
    simp only [Set.mem_ofPred_eq, not_not] at hzF
    have hxz : x + z = p i := by simp [hz]
    rw [hxz] at hzF
    have hnorm : (i : ℝ) ≤ 2 * ‖toPlane z‖ := by
      have h1 := Shape.abs_fst_le_norm_toPlane z
      have h2 := Shape.abs_snd_le_norm_toPlane z
      have h3 : ((|z.1| + |z.2| : ℤ) : ℝ) = i := by rw [hzl1]; simp
      push_cast at h3
      linarith
    have hnpos : 0 < ‖toPlane z‖ := by
      have : (0 : ℝ) < i := by
        have : (0 : ℤ) < i := lt_of_le_of_lt (le_max_right R 0) hi
        exact_mod_cast this
      linarith
    rw [div_lt_iff₀ hnpos] at hzF
    have hsymm : (passageTime ω (p i) x : ℝ) = passageTime ω x (p i) := by
      rw [Shape.passageTime_symm ω (p i) x]
    have hμz := hcμ (toPlane z)
    have habs := neg_abs_le ((passageTime ω x (p i) : ℝ) - μ.1 (toPlane z))
    rw [hsymm]
    have hM0 : (0 : ℝ) ≤ ((max R 0 : ℤ) : ℝ) := by exact_mod_cast le_max_right R 0
    nlinarith [mul_le_mul_of_nonneg_left hnorm hc.le, mul_nonneg hc.le hM0]

end AhlbergHoffman.A2.Prescribed
