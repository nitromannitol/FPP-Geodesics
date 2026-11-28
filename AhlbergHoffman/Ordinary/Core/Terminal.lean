/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.R418.Exist.MeanLimit
public import AhlbergHoffman.R418.Trap.Shift

/-!
# Terminals tending to a set of directions, and ordinary limits of passage-time differences

Source: Part I, Section 7 ("For compact nonempty `K ⊂ S¹` write `z → K` when
`|z| → ∞` and `dist(ẑ, K) → 0`"), Part I, Section 8 (subsequential limits `P_s` of `Δ_z(x, y) = T(x, z) − T(y, z)`
along `z → K_s`), Part I, (8.4), Part I, Section 9 (the tails `U_j(K)`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace AhlbergHoffman.Ordinary

/-- **Terminals tending to `K`** (Part I, Section 7): the filter of `z → K`, i.e. `|z| → ∞` (cofinitely many lattice
sites) and `ẑ` eventually in every neighbourhood of `K`. For compact `K` the second condition is
`dist(ẑ, K) → 0`; the paper's tails `U_j(K) = {|z| ≥ j, dist(ẑ, K) < 1/j}` form a basis of it. -/
noncomputable def toContact (K : Set Plane) : Filter (ℤ × ℤ) :=
  cofinite ⊓ comap unitDir (𝓝ˢ K)

/-- **Ordinary limit of differences at `K`** (Part I, Sections 7 and 8): `P` is the pointwise limit, at every pair of
sites, of the passage-time differences `Δ_z(x, y) = T(x, z) − T(y, z)` along some sequence of terminals `z_n → K`. -/
def IsContactLimit (ω : Config) (K : Set Plane) (P : ℤ × ℤ → ℤ × ℤ → ℝ) : Prop :=
  ∃ z : ℕ → ℤ × ℤ, Tendsto z atTop (toContact K) ∧
    ∀ x y, Tendsto (fun n => (passageTime ω x (z n) : ℝ) - passageTime ω y (z n)) atTop (𝓝 (P x y))

/-- The filter `toContact` is monotone in the target set. -/
theorem toContact_mono {K K' : Set Plane} (h : K ⊆ K') : toContact K ≤ toContact K' :=
  inf_le_inf_left _ (comap_mono (nhdsSet_mono h))

/-- `z → K` is a non-trivial filter as soon as `K` contains a unit vector. -/
theorem toContact_neBot {K : Set Plane} {u : Plane} (hu : u ∈ K) (hu1 : ‖u‖ = 1) :
    (toContact K).NeBot := by
  choose g hg using fun n : ℕ => R418.Exist.exists_round_point ((n : ℝ) • u)
  have hnorm : ∀ n : ℕ, (n : ℝ) - 1 ≤ ‖toPlane (g n)‖ := fun n => by
    have h := norm_sub_norm_le ((n : ℝ) • u) ((n : ℝ) • u - toPlane (g n))
    rw [norm_smul, hu1, Real.norm_eq_abs, abs_of_nonneg n.cast_nonneg, mul_one, sub_sub_cancel,
      norm_sub_rev] at h
    linarith [hg n]
  have hesc : Tendsto (fun n => ‖toPlane (g n)‖) atTop atTop :=
    tendsto_atTop_mono hnorm (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hcof : Tendsto g atTop cofinite := by
    refine le_cofinite_iff_compl_singleton_mem.2 fun x => ?_
    rw [mem_map]
    filter_upwards [hesc.eventually_gt_atTop ‖toPlane x‖] with n hn
    rintro (h : g n = x)
    rw [h] at hn
    exact lt_irrefl _ hn
  have hdir : Tendsto (fun n => unitDir (g n)) atTop (𝓝 u) := by
    have hb : ∀ᶠ n : ℕ in atTop, dist (unitDir (g n)) u ≤ 2 * (n : ℝ)⁻¹ := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hne : (n : ℝ) • u ≠ 0 := smul_ne_zero hn'.ne' (by rintro rfl; simp at hu1)
      have h := R418.Trap.norm_unitDir_sub_le (a := toPlane (g n)) hne
      have hnu : ‖(n : ℝ) • u‖ = n := by
        rw [norm_smul, hu1, Real.norm_eq_abs, abs_of_pos hn', mul_one]
      rw [hnu, smul_smul, inv_mul_cancel₀ hn'.ne', one_smul] at h
      rw [dist_eq_norm, unitDir]
      refine h.trans ?_
      rw [div_eq_mul_inv]
      have := hg n
      exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hn'.le)
    have ht : Tendsto (fun n : ℕ => 2 * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 : ℝ)
    exact tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hb ht)
  have h : Tendsto g atTop (toContact K) :=
    tendsto_inf.2 ⟨hcof, tendsto_comap_iff.2 (hdir.mono_right (nhds_le_nhdsSet hu))⟩
  exact h.neBot

/-- For a compact nonempty `K`, `z → K` means `|z| → ∞` and `dist(ẑ, K) → 0` (Part I, Section 7). -/
theorem tendsto_toContact_iff {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty) {ι : Type*} {l : Filter ι}
    {z : ι → ℤ × ℤ} :
    Tendsto z l (toContact K) ↔
      Tendsto z l cofinite ∧ Tendsto (fun n => Metric.infDist (unitDir (z n)) K) l (𝓝 0) := by
  unfold toContact
  rw [tendsto_inf, tendsto_comap_iff]
  refine and_congr Iff.rfl ?_
  rw [Function.comp_def, Metric.tendsto_nhdsSet hK hne, Metric.tendsto_nhds]
  refine forall₂_congr fun ε hε => ?_
  simp only [Real.dist_eq, sub_zero]
  refine eventually_congr (Eventually.of_forall fun n => ?_)
  rw [abs_of_nonneg Metric.infDist_nonneg]

namespace IsContactLimit

/-- The ordinary limits `P` are additive: `P x y + P y w = P x w` (the differences telescope). -/
theorem add {ω : Config} {K : Set Plane} {P : ℤ × ℤ → ℤ × ℤ → ℝ} (h : IsContactLimit ω K P) (x y w : ℤ × ℤ) :
    P x y + P y w = P x w := by
  obtain ⟨z, -, hz⟩ := h
  refine tendsto_nhds_unique ((hz x y).add (hz y w)) ?_
  convert hz x w using 2 with n
  ring

/-- The ordinary limits vanish on the diagonal: `P x x = 0`. -/
theorem self {ω : Config} {K : Set Plane} {P : ℤ × ℤ → ℤ × ℤ → ℝ} (h : IsContactLimit ω K P) (x : ℤ × ℤ) :
    P x x = 0 := by
  obtain ⟨z, -, hz⟩ := h
  refine tendsto_nhds_unique (hz x x) ?_
  simp only [sub_self]
  exact tendsto_const_nhds

/-- The ordinary limits are bounded by the passage time: `|P x y| ≤ T(x, y)` (triangle inequality). -/
theorem abs_le {ω : Config} {K : Set Plane} {P : ℤ × ℤ → ℤ × ℤ → ℝ} (h : IsContactLimit ω K P) (x y : ℤ × ℤ) :
    |P x y| ≤ passageTime ω x y := by
  obtain ⟨z, -, hz⟩ := h
  refine le_of_tendsto (hz x y).abs (Eventually.of_forall fun n => ?_)
  have h1 : (passageTime ω x (z n) : ℝ) ≤ passageTime ω x y + passageTime ω y (z n) := by
    exact_mod_cast Shape.passageTime_triangle ω x y (z n)
  have h2 : (passageTime ω y (z n) : ℝ) ≤ passageTime ω x y + passageTime ω x (z n) := by
    have := Shape.passageTime_triangle ω y x (z n)
    rw [Shape.passageTime_symm ω y x] at this
    exact_mod_cast this
  rw [_root_.abs_le]
  constructor <;> linarith

end IsContactLimit

end AhlbergHoffman.Ordinary
