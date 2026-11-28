/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Separation.Orbit
public import AhlbergHoffman.A2.PartB.CornerFlux.Separation.Cone

/-!
# The linear asymptotics of the dual line of an orbit

The velocity of an orbit (averages of the displacements, forward and backward) gives the
asymptotics `ℓ n = n • V + o(|n|)` of its dual line.
-/

@[expose] public section

open Filter Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

open Contour Separation

theorem abs_sub_mul_le (F c ε m : ℝ) (hm : 0 < m) (h : |m⁻¹ * F - c| < ε) :
    |F - m * c| ≤ ε * m := by
  have e : F - m * c = m * (m⁻¹ * F - c) := by field_simp
  rw [e, abs_mul, abs_of_pos hm]
  nlinarith [abs_nonneg (m⁻¹ * F - c)]

theorem asym_of_two_sided (f : ℤ → ℝ) (c : ℝ)
    (hF : Tendsto (fun m : ℕ => (m : ℝ)⁻¹ * f m) atTop (𝓝 c))
    (hB : Tendsto (fun m : ℕ => (m : ℝ)⁻¹ * f (-(m : ℤ))) atTop (𝓝 (-c))) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℤ, (N : ℝ) ≤ |(n : ℝ)| → |f n - n * c| ≤ ε * |(n : ℝ)| := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := Metric.tendsto_atTop.1 hF ε hε
  obtain ⟨N₂, h₂⟩ := Metric.tendsto_atTop.1 hB ε hε
  refine ⟨max (max N₁ N₂) 1, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := le_trans (by exact_mod_cast le_max_right _ _) hn
  have hn2 : (N₁ : ℝ) ≤ |(n : ℝ)| :=
    le_trans (by exact_mod_cast (le_max_left _ _).trans (le_max_left _ _)) hn
  have hn3 : (N₂ : ℝ) ≤ |(n : ℝ)| :=
    le_trans (by exact_mod_cast (le_max_right _ _).trans (le_max_left _ _)) hn
  rcases le_or_gt 0 n with h0 | h0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    simp only [Int.cast_natCast, Nat.abs_cast] at hn1 hn2 ⊢
    have hmpos : (0 : ℝ) < m := by linarith
    have := h₁ m (by exact_mod_cast hn2)
    rw [Real.dist_eq] at this
    exact abs_sub_mul_le _ _ _ _ hmpos this
  · obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat h0.le
    subst hm
    simp only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast] at hn1 hn3 ⊢
    have hmpos : (0 : ℝ) < m := by linarith
    have := h₂ m (by exact_mod_cast hn3)
    rw [Real.dist_eq] at this
    have h3 := abs_sub_mul_le _ (-c) ε m hmpos (by simpa using this)
    have e : f (-(m : ℤ)) - -(m : ℝ) * c = f (-(m : ℤ)) - (m : ℝ) * (-c) := by ring
    rw [e]
    exact h3

section

variable {L : Config → ℝ} {B : Config → ℝ → Cocycle}

theorem toPlane_orbCell_nat (ξ : CrossingState L B) (k : ℕ) :
    toPlane (orbCell ξ k) = toPlane (orbCell ξ 0) +
      ∑ j ∈ Finset.range k, crossingDisplacement L B ((crossingSuccessor L B)^[j] ξ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := toPlane_successor_q (orb ξ k)
    rw [← orb_succ] at h
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, ← orb_natCast]
    push_cast
    exact h

theorem toPlane_orbCell_neg (ξ : CrossingState L B) (k : ℕ) :
    toPlane (orbCell ξ (-(k : ℤ))) = toPlane (orbCell ξ 0) -
      ∑ j ∈ Finset.range k, crossingDisplacement L B ((crossingPredecessor L B)^[j + 1] ξ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := toPlane_predecessor_q (orb ξ (-(k : ℤ)))
    rw [← orb_pred] at h
    have e : -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, orb_neg_natCast ξ (k + 1)] at h
    have h2 : toPlane ((crossingPredecessor L B)^[k + 1] ξ).q +
        crossingDisplacement L B ((crossingPredecessor L B)^[k + 1] ξ) =
        toPlane (orbCell ξ 0) -
          ∑ j ∈ Finset.range k, crossingDisplacement L B ((crossingPredecessor L B)^[j + 1] ξ) :=
      h.symm.trans ih
    have h3 := eq_sub_of_add_eq h2
    rw [Finset.sum_range_succ, ← sub_sub, ← h3]
    show toPlane (orb ξ (-((k + 1 : ℕ) : ℤ))).q = _
    rw [orb_neg_natCast]

theorem tendsto_coord {u : ℕ → Plane} {w : Plane} (h : Tendsto u atTop (𝓝 w)) (i : Fin 2) :
    Tendsto (fun n => u n i) atTop (𝓝 (w i)) :=
  ((EuclideanSpace.proj i).continuous.tendsto w).comp h

theorem asym_coord {V : CrossingState L B → Plane} {ξ : CrossingState L B}
    (hV : OrbitVelocity (crossingSuccessor L B) (crossingPredecessor L B)
      (crossingDisplacement L B) V ξ) (i : Fin 2) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℤ, (N : ℝ) ≤ |(n : ℝ)| →
      |(toPlane (orbCell ξ n)) i - n * V ξ i| ≤ ε * |(n : ℝ)| := by
  have hF := tendsto_coord hV.1 i
  have hB := tendsto_coord hV.2 i
  have h0 : Tendsto (fun m : ℕ => (m : ℝ)⁻¹ * (toPlane (orbCell ξ 0)) i) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
      ((toPlane (orbCell ξ 0)) i)
  refine asym_of_two_sided _ (V ξ i) ?_ ?_
  · convert h0.add hF using 1
    · funext m
      rw [toPlane_orbCell_nat]
      simp [mul_add]
    · simp
  · convert h0.add hB using 1
    · funext m
      rw [toPlane_orbCell_neg]
      simp [mul_sub]
      ring
    · simp

/-- The linear asymptotics of the dual line of an orbit with velocity `V ξ`. -/
theorem asym_orbCell {V : CrossingState L B → Plane} {ξ : CrossingState L B}
    (hV : OrbitVelocity (crossingSuccessor L B) (crossingPredecessor L B)
      (crossingDisplacement L B) V ξ) : Asym (orbCell ξ) (V ξ 0) (V ξ 1) := by
  intro ε hε
  obtain ⟨N₀, h₀⟩ := asym_coord hV 0 ε hε
  obtain ⟨N₁, h₁⟩ := asym_coord hV 1 ε hε
  refine ⟨max N₀ N₁, fun n hn => ⟨?_, ?_⟩⟩
  · have := h₀ n (le_trans (by exact_mod_cast le_max_left _ _) hn)
    simpa [toPlane] using this
  · have := h₁ n (le_trans (by exact_mod_cast le_max_right _ _) hn)
    simpa [toPlane] using this

end

end AhlbergHoffman.A2.PartB.CornerFlux
