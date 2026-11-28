/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Staircase
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Directions
public import AhlbergHoffman.A2.PartA.CompareAuxCone

/-!
# Test rays with a prescribed single limiting direction
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartA

open R418
open Staircase

theorem dir_eq_singleton_of_tendsto_unitDir {e : ℕ → ℤ × ℤ}
    (he : Planar.IsRay Planar.squareLattice e) {u : Plane}
    (hlim : Tendsto (fun n => unitDir (e n)) atTop (𝓝 u)) : dir e = {u} := by
  have heq : ∀ v ∈ dir e, v = u := by
    intro v hv
    obtain ⟨φ, hφ, hlimv⟩ := hv.2.tendsto_subseq
    exact (tendsto_nhds_unique (hlim.comp hφ.tendsto_atTop) hlimv).symm
  obtain ⟨v, hv⟩ := Sector.dir_nonempty he.tendsto_cofinite
  have hu : u ∈ dir e := heq v hv ▸ hv
  exact subset_antisymm (fun v hv => heq v hv) (singleton_subset_iff.mpr hu)

theorem exists_ray_dir_singleton {u : Plane} (hu : ‖u‖ = 1) :
    ∃ e : ℕ → ℤ × ℤ, Planar.IsRay Planar.squareLattice e ∧ e 0 = 0 ∧ dir e = {u} := by
  have hu0 : u ≠ 0 := by intro he; rw [he, norm_zero] at hu; norm_num at hu
  have hD := directionLength_pos_of_ne_zero u hu0
  obtain ⟨e, he, he0, herr⟩ := exists_staircase_ray hu0 0
  have hupper : Tendsto (fun n : ℕ => 4 * directionLength u / n) atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    simpa only [Pi.inv_apply, div_eq_mul_inv, mul_zero] using
      hn.inv_tendsto_atTop.const_mul (4 * directionLength u)
  have hbound : ∀ᶠ n : ℕ in atTop, dist (unitDir (e n)) u ≤ 4 * directionLength u / n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have ht : 0 < (n : ℝ) / directionLength u := div_pos (Nat.cast_pos.mpr hn) hD
    let b := ((n : ℝ) / directionLength u) • u
    have hbn : ‖b‖ = (n : ℝ) / directionLength u := by
      dsimp only [b]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, hu, mul_one]
    have hb0 : b ≠ 0 := norm_pos_iff.mp (hbn ▸ ht)
    have hbdir : ‖b‖⁻¹ • b = u := by
      rw [hbn]
      dsimp only [b]
      rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    have heerr : ‖toPlane (e n) - b‖ ≤ 2 := by
      simpa only [R418.toPlane_zero', zero_add] using herr n
    have h := Trap.norm_unitDir_sub_le (a := toPlane (e n)) hb0
    rw [hbdir, hbn] at h
    change dist (unitDir (e n)) u ≤ _ at h
    calc
      _ ≤ 2 * ‖toPlane (e n) - b‖ / ((n : ℝ) / directionLength u) := h
      _ ≤ 4 / ((n : ℝ) / directionLength u) :=
        div_le_div_of_nonneg_right (by linarith) ht.le
      _ = _ := div_div_eq_mul_div _ _ _
  have hlim : Tendsto (fun n => unitDir (e n)) atTop (𝓝 u) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hbound hupper)
  exact ⟨e, he, he0, dir_eq_singleton_of_tendsto_unitDir he hlim⟩

theorem fst_tendsto_of_singleton_dir {e : ℕ → ℤ × ℤ}
    (he : Planar.IsRay Planar.squareLattice e) {u : Plane}
    (hdir : dir e = {u}) (hu : 0 < u 0) :
    Tendsto (fun n => (e n).1) atTop atTop := by
  have hd := Deductions.isDirectedIn_of_dir_subset he.tendsto_cofinite hdir.subset
  have h := tendsto_linear_atTop_of_directed isCompact_singleton (singleton_nonempty u) hd
    (linearOfPair 1 0) (by
      intro v hv
      obtain rfl := mem_singleton_iff.mp hv
      simpa only [linearOfPair_apply, one_mul, zero_mul, add_zero] using hu)
  apply (tendsto_intCast_atTop_iff (R := ℝ)).mp
  simpa only [linearOfPair_toPlane, one_mul, zero_mul, add_zero] using h

theorem finite_range_inter_of_singleton_dir {a b : ℕ → ℤ × ℤ}
    (hb : Planar.IsRay Planar.squareLattice b)
    {u : Plane} (hdir : dir b = {u}) (hu : u ∉ dir a) :
    (range a ∩ range b).Finite := by
  classical
  have huba : ‖u‖ = 1 := by
    obtain ⟨v, hv⟩ := Sector.dir_nonempty hb.tendsto_cofinite
    have he : v = u := mem_singleton_iff.mp (hdir ▸ hv)
    simpa only [he] using hv.1
  have hncluster : ¬ MapClusterPt u atTop (fun n => unitDir (a n)) :=
    fun h => hu ⟨huba, h⟩
  rw [mapClusterPt_iff_frequently] at hncluster
  push Not at hncluster
  obtain ⟨V, hV, havoid⟩ := hncluster
  have hDb := Deductions.isDirectedIn_of_dir_subset hb.tendsto_cofinite hdir.subset
  have hbV : ∀ᶠ n in atTop, unitDir (b n) ∈ V := by
    apply hDb.2
    simpa only [nhdsSet_singleton] using hV
  obtain ⟨N, hN⟩ := eventually_atTop.mp havoid
  obtain ⟨M, hM⟩ := eventually_atTop.mp hbV
  apply (((finite_Iio N).image a).union ((finite_Iio M).image b)).subset
  rintro z ⟨⟨i, rfl⟩, ⟨j, hji⟩⟩
  by_cases hi : i < N
  · exact Or.inl (mem_image_of_mem a hi)
  · by_cases hj : j < M
    · exact Or.inr ⟨j, hj, hji⟩
    · exact False.elim (hN i (by omega) (hji ▸ hM j (by omega)))

end AhlbergHoffman.A2.PartA
