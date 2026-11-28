/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.West.FarPoints
public import AhlbergHoffman.Infra.Planar.TreeOrder
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Positivity

/-! # Uniform angular bounds on the vertices of a line -/

public section

open Set Filter

namespace AhlbergHoffman.A2.Faces

/-- An injective lattice path has only boundedly many vertices outside any fixed angular
neighborhood of its limiting directions. -/
theorem coneFarField_ray_bound {g : ℕ → ℤ × ℤ} (hg : Function.Injective g)
    {S : Set Plane} (hdir : dir g ⊆ S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ k, R ≤ ‖toPlane (g k)‖ → Metric.infDist (unitDir (g k)) S < δ := by
  have hopen : IsOpen {u : Plane | Metric.infDist u S < δ} :=
    isOpen_lt (Metric.continuous_infDist_pt S) continuous_const
  have hev := PartB.Late.eventually_unitDir_mem_of_dir_subset hg hopen (fun u hu => by
    change Metric.infDist u S < δ
    rw [Metric.infDist_zero_of_mem (hdir hu)]
    exact hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  obtain ⟨B, hB⟩ := ((Set.finite_lt_nat N).image (fun k => toPlane (g k))).isBounded.exists_norm_le
  refine ⟨B + 1, fun k hk => ?_⟩
  by_cases hkN : N ≤ k
  · exact hN k hkN
  · have hb := hB (toPlane (g k)) ⟨k, Nat.lt_of_not_ge hkN, rfl⟩
    linarith

/-- A common radius excludes the joined line from directions at distance at least `δ`. -/
theorem coneFarField_line_bound {a b : ℕ → ℤ × ℤ}
    (ha : Function.Injective a) (hb : Function.Injective b) {S : Set Plane}
    (hda : dir a ⊆ S) (hdb : dir b ⊆ S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ z : ℤ × ℤ, R ≤ ‖toPlane z‖ →
      δ ≤ Metric.infDist (unitDir z) S → z ∉ range (Planar.lineOfRays a b) := by
  obtain ⟨Ra, hRa⟩ := coneFarField_ray_bound ha hda hδ
  obtain ⟨Rb, hRb⟩ := coneFarField_ray_bound hb hdb hδ
  refine ⟨max Ra Rb, fun z hz hd hzline => ?_⟩
  rcases Planar.range_lineOfRays_subset a b hzline with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact (not_lt_of_ge hd) (hRa k ((le_max_left _ _).trans hz))
  · exact (not_lt_of_ge hd) (hRb k ((le_max_right _ _).trans hz))

/-- Euclidean norm is proper on the integer lattice. -/
theorem coneFarField_norm_proper :
    Tendsto (fun z : ℤ × ℤ => ‖toPlane z‖) cofinite atTop := by
  refine tendsto_atTop.2 fun b => ?_
  rw [eventually_cofinite]
  refine (Set.finite_Icc ((-⌈b⌉, -⌈b⌉) : ℤ × ℤ) (⌈b⌉, ⌈b⌉)).subset fun z hz => ?_
  simp only [Set.mem_ofPred_eq, not_le] at hz
  have h0 : |(z.1 : ℝ)| ≤ ‖toPlane z‖ := by
    simpa [toPlane] using PiLp.norm_apply_le (toPlane z) 0
  have h1 : |(z.2 : ℝ)| ≤ ‖toPlane z‖ := by
    simpa [toPlane] using PiLp.norm_apply_le (toPlane z) 1
  have hb : b ≤ (⌈b⌉ : ℝ) := Int.le_ceil b
  have a0 : |(z.1 : ℝ)| ≤ (⌈b⌉ : ℝ) := by linarith
  have a1 : |(z.2 : ℝ)| ≤ (⌈b⌉ : ℝ) := by linarith
  rw [abs_le] at a0 a1
  exact ⟨⟨by exact_mod_cast a0.1, by exact_mod_cast a1.1⟩,
    ⟨by exact_mod_cast a0.2, by exact_mod_cast a1.2⟩⟩

/-- Undo normalization, including at the origin. -/
theorem coneFarField_norm_smul_unitDir (z : ℤ × ℤ) :
    ‖toPlane z‖ • unitDir z = toPlane z := by
  by_cases hz : toPlane z = 0
  · simp [unitDir, hz]
  · simp [unitDir, smul_smul, norm_ne_zero_iff.mpr hz]

/-- A linear form strictly positive on a compact set of limiting directions diverges
along every injective path with those directions. -/
theorem coneFarField_linear_tendsto {g : ℕ → ℤ × ℤ} (hg : Function.Injective g)
    {S : Set Plane} (hS : IsCompact S) (hSne : S.Nonempty) (hdir : dir g ⊆ S)
    (f : Plane →L[ℝ] ℝ) (hf : ∀ u ∈ S, 0 < f u) :
    Tendsto (fun k => f (toPlane (g k))) atTop atTop := by
  obtain ⟨u, hu, hmin⟩ := hS.exists_isMinOn hSne f.continuous.continuousOn
  have hm : 0 < f u / 2 := half_pos (hf u hu)
  have hev := PartB.Late.eventually_unitDir_mem_of_dir_subset hg
    (isOpen_lt continuous_const f.continuous) (fun v hv => by
      change f u / 2 < f v
      exact (half_lt_self (hf u hu)).trans_le (hmin (hdir hv)))
  have hnorm : Tendsto (fun k => ‖toPlane (g k)‖) atTop atTop :=
    coneFarField_norm_proper.comp (by simpa only [Nat.cofinite_eq_atTop] using hg.tendsto_cofinite)
  refine tendsto_atTop.2 fun r => ?_
  filter_upwards [hev, hnorm.eventually_ge_atTop (r / (f u / 2))] with k hk hn
  have hmul : r ≤ ‖toPlane (g k)‖ * (f u / 2) := (div_le_iff₀ hm).mp hn
  have hid : f (toPlane (g k)) = ‖toPlane (g k)‖ * f (unitDir (g k)) := by
    conv_lhs => rw [← coneFarField_norm_smul_unitDir (g k)]
    rw [map_smul, smul_eq_mul]
  rw [hid]
  exact hmul.trans (mul_le_mul_of_nonneg_left hk.le (norm_nonneg _))

/-- Divergence supplies a strict global lower bound, also for the finite initial segment. -/
theorem coneFarField_lower_bound {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    ∃ B : ℝ, ∀ k, B < f k := by
  obtain ⟨N, hN⟩ := (hf.eventually_ge_atTop 0).exists_forall_of_atTop
  obtain ⟨B, hB⟩ := ((Set.finite_lt_nat N).image f).bddBelow
  refine ⟨min B 0 - 1, fun k => ?_⟩
  by_cases hk : N ≤ k
  · have := hN k hk
    have := min_le_right B 0
    linarith
  · have := hB ⟨k, Nat.lt_of_not_ge hk, rfl⟩
    have := min_le_left B 0
    linarith

end AhlbergHoffman.A2.Faces
