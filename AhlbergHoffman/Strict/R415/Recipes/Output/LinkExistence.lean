/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Output.Attainment
public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Digital
public import AhlbergHoffman.Strict.Roads.Tracking
import Mathlib.Tactic

/-! # The link class is nonempty, and its endpoints are distinct

The link class is the class between consecutive walls at a row; a straight
lattice crossing near the row is a competitor.

Two walls that track vertical lines at horizontal distance more than twice their tracking
radius have no common vertex, so the two endpoints of every link code are
distinct. For nonemptiness, take on each wall the vertex at the first cut of its clock at
the row level; it lies within the tracking radius plus one lattice step of the row. Join the
two vertices by the digital segment. Every point of
the segment is a convex combination of its endpoints, with parameter `(k + θ)/length`
monotone in the traversal order, up to the lattice error `2‖frame‖/n`; so it satisfies the
band, strip and drawdown constraints once the lattice padding is below the margins, and
the link class is nonempty. This file proves the geometric steps: the vertex at the integer
part of a parameter is within one unit of the walk point
(`norm_toPlane_floor_sub_walkPoint_le`), and the points of the digital segment are convex
combinations of its endpoints up to a vector of norm at most `2`
(`finiteWalkPoint_digitalSegment`, `digitalSegment_point_clm`).
-/

@[expose] public noncomputable section

open Set
open scoped Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Output

open Deterministic.Slots Recipes.Primary

/-! ### Distinct endpoints -/

/-! ### The digital segment as a link route -/

theorem length_digitalSegment_real (x₀ x₁ : ℤ × ℤ)
    (ha : 0 < directionLength (toPlane (x₁ - x₀))) :
    ((digitalSegment x₀ x₁ ha).length : ℝ) = directionLength (toPlane (x₁ - x₀)) := by
  set a := toPlane (x₁ - x₀)
  set m := staircasePeriod a (x₁ - x₀)
  have hm : (m : ℝ) = directionLength a := by
    simpa only [one_mul] using staircasePeriod_cast a (x₁ - x₀) 1 (one_smul ℝ _).symm
  have hm₀ : (0 : ℤ) ≤ m := by exact_mod_cast hm.symm.le.trans' ha.le
  rw [digitalSegment_length]
  change (((m.toNat : ℕ) : ℤ) : ℝ) = _
  rw [Int.toNat_of_nonneg hm₀, hm]

/-- A convex combination of two numbers bounded by `c` in absolute value. -/
theorem abs_convex_le {τ u v c : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (hu : |u| ≤ c) (hv : |v| ≤ c) :
    |(1 - τ) * u + τ * v| ≤ c := by
  have h := abs_add_le ((1 - τ) * u) (τ * v)
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg h0] at h
  have := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h1)
  have := mul_le_mul_of_nonneg_left hv h0
  linarith

/-- The vertices of the digital segment: the straight interpolation up to one unit per
coordinate. -/
theorem toPlane_digitalSegment_getVert (x₀ x₁ : ℤ × ℤ)
    (ha : 0 < directionLength (toPlane (x₁ - x₀))) (i : ℕ)
    (hi : i ≤ (digitalSegment x₀ x₁ ha).length) :
    ∃ e : Plane, |e 0| ≤ 1 ∧ |e 1| ≤ 1 ∧
      toPlane ((digitalSegment x₀ x₁ ha).getVert i) =
        toPlane x₀ + ((i : ℝ) / directionLength (toPlane (x₁ - x₀))) •
          (toPlane x₁ - toPlane x₀) + e := by
  let a := toPlane (x₁ - x₀)
  let t := (i : ℝ) / directionLength a
  have herr := straightVertex_error a ha i
  have h0 : |(toPlane (straightVertex a i) - t • a) 0| ≤ 1 := herr.1
  have h1 : |(toPlane (straightVertex a i) - t • a) 1| ≤ 1 := herr.2
  refine ⟨toPlane (straightVertex a i) - t • a, h0, h1, ?_⟩
  rw [digitalSegment_getVert x₀ x₁ ha i hi, R418.toPlane_add]
  dsimp only [a, t]
  rw [R418.toPlane_sub]
  module

/-- **Points of the digital segment**: a convex combination of the endpoints, with parameter
`(k + θ)/length` in `[0, 1]`, up to a vector of norm at most `2`. -/
theorem finiteWalkPoint_digitalSegment {x₀ x₁ : ℤ × ℤ}
    (ha : 0 < directionLength (toPlane (x₁ - x₀)))
    (k : Fin (digitalSegment x₀ x₁ ha).length) (θ : unitInterval) :
    0 ≤ ((k : ℝ) + θ) / directionLength (toPlane (x₁ - x₀)) ∧
      ((k : ℝ) + θ) / directionLength (toPlane (x₁ - x₀)) ≤ 1 ∧
      ∃ err : Plane, ‖err‖ ≤ 2 ∧ finiteWalkPoint (digitalSegment x₀ x₁ ha) k θ =
        (1 - ((k : ℝ) + θ) / directionLength (toPlane (x₁ - x₀))) • toPlane x₀ +
          (((k : ℝ) + θ) / directionLength (toPlane (x₁ - x₀))) • toPlane x₁ + err := by
  have hlen := length_digitalSegment_real x₀ x₁ ha
  have hk : ((k : ℕ) : ℝ) + 1 ≤ directionLength (toPlane (x₁ - x₀)) := by
    rw [← hlen]
    exact_mod_cast Nat.add_one_le_iff.mpr k.2
  have hθ0 : (0 : ℝ) ≤ θ := θ.2.1
  have hθ1 : (θ : ℝ) ≤ 1 := θ.2.2
  refine ⟨div_nonneg (by positivity) ha.le, (div_le_one ha).mpr (by linarith), ?_⟩
  obtain ⟨e₀, he₀0, he₀1, hv₀⟩ := toPlane_digitalSegment_getVert x₀ x₁ ha k k.2.le
  obtain ⟨e₁, he₁0, he₁1, hv₁⟩ := toPlane_digitalSegment_getVert x₀ x₁ ha ((k : ℕ) + 1) k.2
  refine ⟨(1 - (θ : ℝ)) • e₀ + (θ : ℝ) • e₁, ?_, ?_⟩
  · refine (norm_le_abs_coordinates _).trans ?_
    have h0 : ((1 - (θ : ℝ)) • e₀ + (θ : ℝ) • e₁) 0 = (1 - (θ : ℝ)) * e₀ 0 + (θ : ℝ) * e₁ 0 :=
      rfl
    have h1 : ((1 - (θ : ℝ)) • e₀ + (θ : ℝ) • e₁) 1 = (1 - (θ : ℝ)) * e₀ 1 + (θ : ℝ) * e₁ 1 :=
      rfl
    have b0 := abs_convex_le hθ0 hθ1 he₀0 he₁0
    have b1 := abs_convex_le hθ0 hθ1 he₀1 he₁1
    rw [h0, h1]
    linarith
  · simp only [finiteWalkPoint]
    rw [hv₀, hv₁]
    push_cast
    module

/-- The digital segment read through a continuous linear functional. -/
theorem digitalSegment_point_clm (ℓ : Plane →L[ℝ] ℝ) {x₀ x₁ : ℤ × ℤ}
    (ha : 0 < directionLength (toPlane (x₁ - x₀)))
    (k : Fin (digitalSegment x₀ x₁ ha).length) (θ : unitInterval) :
    |ℓ (finiteWalkPoint (digitalSegment x₀ x₁ ha) k θ) -
        ((1 - ((k : ℝ) + θ) / directionLength (toPlane (x₁ - x₀))) * ℓ (toPlane x₀) +
          (((k : ℝ) + θ) / directionLength (toPlane (x₁ - x₀))) * ℓ (toPlane x₁))| ≤
      2 * ‖ℓ‖ := by
  obtain ⟨-, -, err, herr, hpt⟩ := finiteWalkPoint_digitalSegment ha k θ
  rw [hpt, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, add_sub_cancel_left]
  calc |ℓ err| ≤ ‖ℓ‖ * ‖err‖ := by simpa only [Real.norm_eq_abs] using ℓ.le_opNorm err
    _ ≤ ‖ℓ‖ * 2 := by gcongr
    _ = 2 * ‖ℓ‖ := mul_comm _ _

/-! ### Wall vertices near a row -/

/-- The vertex at the integer part of a parameter is within one unit of the walk point. -/
theorem norm_toPlane_floor_sub_walkPoint_le (W : ParametrizedWalk) (u : ℝ) :
    ‖toPlane (W.1.1 ⌊u⌋) - walkPoint W u‖ ≤ 1 := by
  set v := W.1.1 ⌊u⌋
  set v' := W.1.1 (⌊u⌋ + 1)
  have hwp : walkPoint W u = (1 - (u - ⌊u⌋)) • toPlane v + (u - ⌊u⌋) • toPlane v' := rfl
  have hfr0 : 0 ≤ u - ⌊u⌋ := sub_nonneg.mpr (Int.floor_le u)
  have hfr1 : u - ⌊u⌋ ≤ 1 := by linarith [Int.lt_floor_add_one u]
  have hdiff : toPlane v - walkPoint W u = (u - ⌊u⌋) • (toPlane v - toPlane v') := by
    rw [hwp]
    module
  have hadj : ‖toPlane v' - toPlane v‖ = 1 := Roads.norm_toPlane_sub_of_adj (W.2.1 ⌊u⌋)
  rw [hdiff, norm_smul, Real.norm_of_nonneg hfr0, norm_sub_rev, hadj, mul_one]
  exact hfr1

/-! ### Nonemptiness of the link class -/

end AhlbergHoffman.Strict.R415.Recipes.Output
