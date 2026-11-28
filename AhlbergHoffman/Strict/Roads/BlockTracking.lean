/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.ClockScale
import AhlbergHoffman.R418.Basic.Plane

/-! # Tracking for the concatenation of confined patches -/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.Roads

theorem concatenatedWalk_tracking {z : ℤ × ℤ} (hz : z ≠ 0) (π : ℤ → grid.Walk 0 z)
    (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) {R : ℝ}
    (hπ : ∀ k x, x ∈ (π k).support → ‖frame (toPlane x)‖ ≤ R) (u : ℝ) :
    ‖frame (walkPoint (concatenatedWalk hz π) u -
      blockClock (patchLengths hz π) u • toPlane z)‖ ≤ R + ‖frame (toPlane z)‖ := by
  let l := patchLengths hz π
  let i : ℤ := ⌊u⌋
  let k := blockIndex l i
  have h0 : blockStart l k ≤ i := blockStart_blockIndex_le l i
  have h1 : i < blockStart l (k + 1) := lt_blockStart_blockIndex_add_one l i
  have h0' : blockStart (patchLengths hz π) k ≤ i := h0
  have h1' : i < blockStart (patchLengths hz π) (k + 1) := h1
  have hf0 : (i : ℝ) ≤ u := Int.floor_le u
  have hf1 : u < (i : ℝ) + 1 := Int.lt_floor_add_one u
  have hu : (blockStart l k : ℝ) ≤ u ∧ u ≤ blockStart l (k + 1) := by
    constructor
    · have hh : (blockStart l k : ℝ) ≤ i := by exact_mod_cast h0
      exact hh.trans hf0
    · have hh : (i : ℝ) + 1 ≤ blockStart l (k + 1) := by exact_mod_cast h1
      exact hf1.le.trans hh
  have hc0 : (k : ℝ) ≤ blockClock l u := by
    rw [← blockClock_start l k]
    exact (blockClock_strictMono l).monotone hu.1
  have hc1 : blockClock l u ≤ (k : ℝ) + 1 := by
    have hh := (blockClock_strictMono l).monotone hu.2
    simpa only [blockClock_start, Int.cast_add, Int.cast_one] using hh
  let t := u - (i : ℝ)
  have ht0 : 0 ≤ t := sub_nonneg.2 hf0
  have ht1 : t ≤ 1 := by dsimp only [t]; linarith only [hf1]
  let x := (π k).getVert (i - blockStart l k).toNat
  let y := (π k).getVert (i + 1 - blockStart l k).toNat
  have hx : ‖frame (toPlane x)‖ ≤ R := hπ k x ((π k).getVert_mem_support _)
  have hy : ‖frame (toPlane y)‖ ≤ R := hπ k y ((π k).getVert_mem_support _)
  have hw : walkPoint (concatenatedWalk hz π) u - blockClock l u • toPlane z =
      (1 - t) • toPlane x + t • toPlane y - (blockClock l u - k) • toPlane z := by
    change (1 - t) • toPlane (blockVertex hz π i) + t • toPlane (blockVertex hz π (i + 1)) -
      blockClock l u • toPlane z = _
    rw [blockVertex_on_interval hz π k i ⟨h0', h1'.le⟩,
      blockVertex_on_interval hz π k (i + 1) ⟨by omega, by omega⟩,
      R418.toPlane_add, R418.toPlane_add, R418.toPlane_zsmul]
    change (1 - t) • (toPlane x + (k : ℝ) • toPlane z) +
      t • (toPlane y + (k : ℝ) • toPlane z) - blockClock l u • toPlane z = _
    module
  have hconv : ‖frame ((1 - t) • toPlane x + t • toPlane y)‖ ≤ R := by
    rw [map_add, map_smul, map_smul]
    calc
      _ ≤ ‖(1 - t) • frame (toPlane x)‖ + ‖t • frame (toPlane y)‖ := norm_add_le _ _
      _ = (1 - t) * ‖frame (toPlane x)‖ + t * ‖frame (toPlane y)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht1), Real.norm_of_nonneg ht0]
      _ ≤ (1 - t) * R + t * R := add_le_add
        (mul_le_mul_of_nonneg_left hx (sub_nonneg.2 ht1)) (mul_le_mul_of_nonneg_left hy ht0)
      _ = R := by ring
  have hrem : ‖frame ((blockClock l u - k) • toPlane z)‖ ≤ ‖frame (toPlane z)‖ := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hc0)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith only [hc1])
  change ‖frame (walkPoint (concatenatedWalk hz π) u - blockClock l u • toPlane z)‖ ≤ _
  rw [hw, map_sub]
  exact (norm_sub_le _ _).trans (add_le_add hconv hrem)

theorem scaledConcatenatedWalk_tracking {z : ℤ × ℤ} (hz : z ≠ 0)
    (π : ℤ → grid.Walk 0 z) (n m : ℕ+) (frame : Plane ≃L[ℝ] (Fin 2 → ℝ))
    (d : Plane) (hzPlane : toPlane z = ((n : ℝ) / m) • d) {ρ : ℝ}
    (hπ : ∀ k x, x ∈ (π k).support → ‖frame (toPlane x)‖ ≤ ρ * n) (u : ℝ) :
    ‖frame ((1 / (n : ℝ)) • walkPoint (scaleClock (concatenatedWalk hz π) m) u -
      (scaleClock (concatenatedWalk hz π) m).1.2 u • d)‖ ≤ ρ + ‖frame d‖ / m := by
  have hn : (n : ℝ) ≠ 0 := by positivity
  have hm : (m : ℝ) ≠ 0 := by positivity
  let c := blockClock (patchLengths hz π) u
  have hs : (1 / (n : ℝ)) * c * ((n : ℝ) / m) = c / m := by field_simp
  have he : (1 / (n : ℝ)) • walkPoint (concatenatedWalk hz π) u - (c / m) • d =
      (1 / (n : ℝ)) • (walkPoint (concatenatedWalk hz π) u - c • toPlane z) := by
    rw [hzPlane, smul_sub, smul_smul, smul_smul, hs]
  have hnorm : ‖frame (toPlane z)‖ = ((n : ℝ) / m) * ‖frame d‖ := by
    rw [hzPlane, map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hb := concatenatedWalk_tracking hz π frame hπ u
  rw [hnorm] at hb
  change ‖frame ((1 / (n : ℝ)) • walkPoint (concatenatedWalk hz π) u - (c / m) • d)‖ ≤ _
  rw [he, map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (1 / (n : ℝ)) * (ρ * n + ((n : ℝ) / m) * ‖frame d‖) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by field_simp

end AhlbergHoffman.Strict.Roads
