/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartA.NonAlternationAux
public import AhlbergHoffman.A2.PartB.TransferAux.Limits
public import AhlbergHoffman.Infra.Convex.Basic

/-!
# Visits of geodesics to a vertex set: deterministic estimates

For a ray `g` with Busemann function `B`, every geodesic from `x` to `g_k` (`k` large) passes only through
vertices `y` with `T(x, y) ≤ B(0, y) - B(0, x) + 1`; a quantitative lower bound for `T(x, x + z)` from the shape
theorem; and `o(|y|)` bounds from cofinite limits.
-/

@[expose] public section

open Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartD

theorem defl2_busemann_sub {ω : Config} {g : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hB : IsBusemann ω g B) (x y z : ℤ × ℤ) : B x z - B y z = B x y := by
  have h1 := (hB x z).sub (hB y z)
  have h2 : Tendsto (fun k => ((passageTime ω x (g k) : ℝ) - passageTime ω z (g k)) -
      ((passageTime ω y (g k) : ℝ) - passageTime ω z (g k))) atTop (𝓝 (B x y)) :=
    (hB x y).congr fun k => by ring
  exact tendsto_nhds_unique h1 h2

theorem defl2_busemann_zero_sub {ω : Config} {g : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hB : IsBusemann ω g B) (x y : ℤ × ℤ) : B 0 y - B 0 x = B x y := by
  have h1 := (hB 0 y).sub (hB 0 x)
  have h2 : Tendsto (fun k => ((passageTime ω 0 (g k) : ℝ) - passageTime ω y (g k)) -
      ((passageTime ω 0 (g k) : ℝ) - passageTime ω x (g k))) atTop (𝓝 (B x y)) :=
    (hB x y).congr fun k => by ring
  exact tendsto_nhds_unique h1 h2

theorem defl2_ray_excess_antitone {ω : Config} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω (g 0)) (v : ℤ × ℤ) :
    Antitone fun k => (passageTime ω v (g k) : ℝ) - passageTime ω (g 0) (g k) := by
  refine antitone_nat_of_succ_le fun k => ?_
  have h1 := PartB.Transfer.passageTime_ray_add hg (Nat.le_succ k)
  have h2 : (passageTime ω v (g (k + 1)) : ℝ) ≤ passageTime ω v (g k) + passageTime ω (g k) (g (k + 1)) := by
    exact_mod_cast Shape.passageTime_triangle ω v (g k) (g (k + 1))
  linarith

/-- Every geodesic from `x` to a far point of the ray passes only through vertices `y` with
`T(x, y) ≤ B(0, y) - B(0, x) + 1`. -/
theorem defl2_visit_bound {ω : Config} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω (g 0))
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω g B) (x : ℤ × ℤ) :
    ∀ᶠ k in atTop, ∀ w : grid.Walk x (g k), IsGeodesic ω w → ∀ y ∈ w.support,
      (passageTime ω x y : ℝ) ≤ B 0 y - B 0 x + 1 := by
  have hx := hB x (g 0)
  filter_upwards [hx.eventually (gt_mem_nhds (lt_add_one (B x (g 0))))] with k hk w hw y hy
  have hid := A2.PartA.passageTime_add_of_mem_support w hw hy
  have hanti := defl2_ray_excess_antitone hg y
  have hy' : B y (g 0) ≤ (passageTime ω y (g k) : ℝ) - passageTime ω (g 0) (g k) :=
    hanti.le_of_tendsto (hB y (g 0)) k
  have e1 := defl2_busemann_sub hB x y (g 0)
  have e2 := defl2_busemann_zero_sub hB x y
  linarith

theorem defl2_norm_toPlane_eq_zero {x : ℤ × ℤ} (h : ‖toPlane x‖ = 0) : x = 0 := by
  have h0 : toPlane x = 0 := norm_eq_zero.1 h
  have a := congrArg (fun v : Plane => v 0) h0
  have b := congrArg (fun v : Plane => v 1) h0
  simp [toPlane] at a b
  exact Prod.ext a b

/-- A cofinite `o(|y|)` bound becomes `δ |y| + C`. -/
theorem defl2_cofinite_bound {F : ℤ × ℤ → ℝ}
    (h : Tendsto (fun y : ℤ × ℤ => |F y| / ‖toPlane y‖) cofinite (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |F y| ≤ δ * ‖toPlane y‖ + C := by
  have hev : ∀ᶠ y in cofinite, |F y| / ‖toPlane y‖ < δ := h.eventually (gt_mem_nhds hδ)
  rw [Filter.eventually_cofinite] at hev
  classical
  set S : Finset (ℤ × ℤ) := hev.toFinset ∪ {0} with hS
  refine ⟨∑ y ∈ S, |F y|, Finset.sum_nonneg fun y _ => abs_nonneg _, fun y => ?_⟩
  by_cases hy : y ∈ S
  · have : |F y| ≤ ∑ y ∈ S, |F y| := Finset.single_le_sum (f := fun y => |F y|)
      (fun y _ => abs_nonneg _) hy
    nlinarith [norm_nonneg (toPlane y)]
  · have h0 : ‖toPlane y‖ ≠ 0 := fun h0 => hy (by
      have := defl2_norm_toPlane_eq_zero h0
      simp [hS, this])
    have hpos : 0 < ‖toPlane y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hlt : |F y| / ‖toPlane y‖ < δ := by
      by_contra hc
      exact hy (Finset.mem_union_left _ (hev.mem_toFinset.2 hc))
    rw [div_lt_iff₀ hpos] at hlt
    have hnn : 0 ≤ ∑ y ∈ S, |F y| := Finset.sum_nonneg fun y _ => abs_nonneg _
    linarith

theorem defl2_toPlane_add (x y : ℤ × ℤ) : toPlane (x + y) = toPlane x + toPlane y := by
  ext i; fin_cases i <;> simp [toPlane]

/-- Quantitative lower bound for `T(x, x + z)` from the shape theorem and its remote-root form. -/
theorem defl2_lower_shape {ω : Config} {μ : PlaneNorm}
    (hrem : ∀ η : ℝ, 0 < η → ∃ N₀ : ℝ, ∀ x : ℤ × ℤ, N₀ ≤ ‖toPlane x‖ → ∀ z : ℤ × ℤ,
      |(passageTime ω x (x + z) : ℝ) - μ.1 (toPlane z)| ≤ η * max ‖toPlane x‖ ‖toPlane z‖)
    (hsh : Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖)
      cofinite (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∃ D : ℝ, ∀ x z : ℤ × ℤ,
      μ.1 (toPlane z) ≤ passageTime ω x (x + z) + η * (‖toPlane x‖ + ‖toPlane z‖) + D := by
  obtain ⟨N₀, hN₀⟩ := hrem η hη
  obtain ⟨C1, hC1, hC1b⟩ := defl2_cofinite_bound hsh hη
  obtain ⟨M, hM0, hM⟩ := Convex.exists_le_mul_norm μ.1
  refine ⟨2 * M * |N₀| + 2 * η * |N₀| + 2 * C1, fun x z => ?_⟩
  by_cases hx : N₀ ≤ ‖toPlane x‖
  · have h := hN₀ x hx z
    rw [abs_le] at h
    have hmax : max ‖toPlane x‖ ‖toPlane z‖ ≤ ‖toPlane x‖ + ‖toPlane z‖ :=
      max_le (by linarith [norm_nonneg (toPlane z)]) (by linarith [norm_nonneg (toPlane x)])
    have hmax' : η * max ‖toPlane x‖ ‖toPlane z‖ ≤ η * (‖toPlane x‖ + ‖toPlane z‖) :=
      mul_le_mul_of_nonneg_left hmax hη.le
    have : 0 ≤ 2 * M * |N₀| + 2 * η * |N₀| + 2 * C1 := by positivity
    linarith [h.1]
  · push Not at hx
    have hxn := norm_nonneg (toPlane x)
    have hxN : ‖toPlane x‖ ≤ |N₀| := hx.le.trans (le_abs_self N₀)
    have hxz : toPlane (x + z) = toPlane x + toPlane z := defl2_toPlane_add x z
    have t1 : μ.1 (toPlane z) ≤ μ.1 (toPlane (x + z)) + μ.1 (toPlane x) := by
      have : toPlane z = toPlane (x + z) - toPlane x := by rw [hxz]; abel
      rw [this]
      exact map_sub_le_add _ _ _
    have t2 := hC1b (x + z)
    have t3 := hC1b x
    rw [abs_le] at t2 t3
    have t4 : (passageTime ω 0 (x + z) : ℝ) ≤ passageTime ω 0 x + passageTime ω x (x + z) := by
      exact_mod_cast Shape.passageTime_triangle ω 0 x (x + z)
    have t5 : ‖toPlane (x + z)‖ ≤ ‖toPlane x‖ + ‖toPlane z‖ := by
      rw [hxz]; exact norm_add_le _ _
    have t6 : μ.1 (toPlane x) ≤ M * ‖toPlane x‖ := hM _
    have t7 : η * ‖toPlane (x + z)‖ ≤ η * (‖toPlane x‖ + ‖toPlane z‖) :=
      mul_le_mul_of_nonneg_left t5 hη.le
    have t8 : M * ‖toPlane x‖ ≤ M * |N₀| := mul_le_mul_of_nonneg_left hxN hM0
    have t9 : η * ‖toPlane x‖ ≤ η * |N₀| := mul_le_mul_of_nonneg_left hxN hη.le
    nlinarith [t2.1, t2.2, t3.1, t3.2]

end AhlbergHoffman.A2.PartD
