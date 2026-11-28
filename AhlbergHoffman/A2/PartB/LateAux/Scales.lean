/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.Diamond
public import AhlbergHoffman.A2.PartC.WedgeAux.Cone

/-!
# Visits to target squares at unbounded integer scales

The scale selection in the diamond case of the late-witness lemma. An accumulation direction along the
positive first coordinate supplies visits to the target square at arbitrarily
large integer scales. Rounding the radius down changes the first coordinate
by less than one; the direction error is chosen smaller than the square's
relative width. The visit can also be required to follow any finite prefix.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB.Late

theorem exists_late_visit_diamondTarget {g : ℕ → ℤ × ℤ}
    (hg : Planar.IsRay Planar.squareLattice g) (A : Plane ≃ₗᵢ[ℝ] Plane)
    {u : Plane} (hu : u ∈ dir g) (hu0 : (A u) 0 = 1) (hu1 : (A u) 1 = 0)
    {ε : ℝ} (hε : 0 < ε) (N M : ℕ) :
    ∃ n ≥ N, ∃ k ≥ M, g k ∈ diamondTarget A ε n := by
  have hnorm := PartC.ray_norm_tendsto_atTop hg
  have hfreq := hu.2.frequently (Metric.ball_mem_nhds u (by positivity : 0 < ε / 4))
  have hlarge := hnorm.eventually
    (eventually_ge_atTop (max 2 (max (4 / ε) ((N : ℝ) + 1))))
  obtain ⟨k, ⟨hkU, hklarge⟩, hkM⟩ :=
    ((hfreq.and_eventually hlarge).and_eventually (eventually_ge_atTop M)).exists
  let t := ‖toPlane (g k)‖
  have ht2 : 2 ≤ t := (le_max_left _ _).trans hklarge
  have htε : 4 / ε ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans hklarge)
  have htN : (N : ℝ) + 1 ≤ t :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hklarge)
  have ht : 0 < t := lt_of_lt_of_le (by norm_num) ht2
  have hdist : ‖unitDir (g k) - u‖ < ε / 4 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hkU
  have hAdist : ‖A (unitDir (g k)) - A u‖ < ε / 4 := by
    rw [← map_sub, A.norm_map]
    exact hdist
  have hdir0 : |(A (unitDir (g k))) 0 - 1| ≤ ε / 4 := by
    have h := Convex.abs_apply_le_norm (A (unitDir (g k)) - A u) 0
    simp only [PiLp.sub_apply, hu0] at h
    exact h.trans hAdist.le
  have hdir1 : |(A (unitDir (g k))) 1| ≤ ε / 4 := by
    have h := Convex.abs_apply_le_norm (A (unitDir (g k)) - A u) 1
    simp only [PiLp.sub_apply, hu1, sub_zero] at h
    exact h.trans hAdist.le
  have hscale : t • unitDir (g k) = toPlane (g k) := by
    rw [unitDir, smul_smul]
    change (t * t⁻¹) • toPlane (g k) = toPlane (g k)
    rw [mul_inv_cancel₀ ht.ne', one_smul]
  have hcoord (i : Fin 2) : (A (toPlane (g k))) i = t * (A (unitDir (g k))) i := by
    conv_lhs => rw [← hscale]
    rw [map_smul, PiLp.smul_apply, smul_eq_mul]
  have h0 : |(A (toPlane (g k))) 0 - t| ≤ t * (ε / 4) := by
    rw [hcoord, show t * (A (unitDir (g k))) 0 - t =
      t * ((A (unitDir (g k))) 0 - 1) by ring, abs_mul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left hdir0 ht.le
  have h1 : |(A (toPlane (g k))) 1| ≤ t * (ε / 4) := by
    rw [hcoord, abs_mul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left hdir1 ht.le
  let n := ⌊t⌋₊
  have hnle : (n : ℝ) ≤ t := Nat.floor_le ht.le
  have hnlt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
  have hnN : N ≤ n := Nat.le_floor (by linarith only [htN])
  have hhalf : t / 2 ≤ (n : ℝ) := by linarith only [hnlt, ht2]
  have hεt : 4 ≤ ε * t := (div_le_iff₀' hε).mp htε
  have hεhalf := mul_le_mul_of_nonneg_left hhalf hε.le
  have htriangle := abs_sub_le ((A (toPlane (g k))) 0) t (n : ℝ)
  rw [abs_of_nonneg (sub_nonneg.mpr hnle)] at htriangle
  refine ⟨n, hnN, k, hkM, ?_, ?_⟩
  · nlinarith only [h0, htriangle, hnlt, hεhalf, hεt]
  · nlinarith only [h1, hεhalf, mul_nonneg ht.le hε.le]

end AhlbergHoffman.A2.PartB.Late
