/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Determinants
public import AhlbergHoffman.A2.PartA.EndOrderAux
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Infra.Planar.Lattice

/-!
# Helpers for `endsCCW_of_dir_argCCW`

Rays with a single accumulation direction have normalized last visits to the boxes `K_n` that
converge to that direction. Strict positivity of two cyclically consecutive determinants is an
open condition that implies `ArgCCW` for unit vectors, so the order of the directions is the order
of the ends.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- The normalization of a nonzero lattice point has norm one. -/
theorem ccwDirections_norm_unitDir {z : ℤ × ℤ} (hz : z ≠ 0) : ‖unitDir z‖ = 1 := by
  have h : ‖toPlane z‖ ≠ 0 := by
    intro h0
    have h3 := norm_eq_zero.mp h0
    apply hz
    have h1 := congrArg (fun p : Plane => p 0) h3
    have h2 := congrArg (fun p : Plane => p 1) h3
    simp [toPlane] at h1 h2
    exact Prod.ext (by simpa using h1) (by simpa using h2)
  unfold unitDir
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]

/-- The norm of a nonzero lattice point is positive. -/
theorem ccwDirections_norm_toPlane_pos {z : ℤ × ℤ} (hz : z ≠ 0) : 0 < ‖toPlane z‖ := by
  refine norm_pos_iff.mpr ?_
  intro h3
  apply hz
  have h1 := congrArg (fun p : Plane => p 0) h3
  have h2 := congrArg (fun p : Plane => p 1) h3
  simp [toPlane] at h1 h2
  exact Prod.ext (by simpa using h1) (by simpa using h2)

/-- A ray with the single accumulation direction `u` has normalized points converging to `u`. -/
theorem ccwDirections_tendsto_unitDir {g : ℕ → ℤ × ℤ}
    (hg : Planar.IsRay Planar.squareLattice g) {u : Plane} (hd : dir g = {u}) :
    Tendsto (fun k => unitDir (g k)) atTop (𝓝 u) := by
  have hev : ∀ᶠ k in atTop, unitDir (g k) ∈ Metric.sphere (0 : Plane) 1 := by
    have h0 : ∀ᶠ k in atTop, g k ∉ ({0} : Set (ℤ × ℤ)) :=
      hg.tendsto_cofinite.eventually (Set.finite_singleton 0).compl_mem_cofinite
    filter_upwards [h0] with k hk
    rw [mem_sphere_zero_iff_norm]
    exact ccwDirections_norm_unitDir hk
  refine (isCompact_sphere (0 : Plane) 1).tendsto_nhds_of_unique_mapClusterPt hev ?_
  intro x hx hc
  have hxd : x ∈ dir g := ⟨by simpa using hx, hc⟩
  rw [hd] at hxd
  exact hxd

/-- Last-visit indices of an injective lattice ray to the boxes `K_n` tend to infinity. -/
theorem ccwDirections_tendsto_lastVisit {g : ℕ → ℤ × ℤ}
    (hg : Planar.IsRay Planar.squareLattice g) {k : ℕ → ℕ}
    (hk : ∀ᶠ n in atTop, IsLastVisit g n (k n)) : Tendsto k atTop atTop := by
  rw [tendsto_atTop]
  intro M
  obtain ⟨B, hB⟩ := PartA.exists_box_bound_of_finite ((Set.finite_Iic M).image g)
  filter_upwards [hk, eventually_ge_atTop B] with n hkn hnB
  by_contra hlt
  have hle : k n ≤ M := by omega
  have h1 := hkn.max_abs_eq hg.adj
  have h2 := hB (g (k n)) (mem_image_of_mem g (mem_Iic.2 hle))
  omega

/-- A lattice ray with the single accumulation direction `u` has last visits to the boxes whose
normalized points converge to `u`. -/
theorem ccwDirections_ray_data {g : ℕ → ℤ × ℤ} (hg : Planar.IsRay Planar.squareLattice g)
    {u : Plane} (hd : dir g = {u}) :
    ∃ k : ℕ → ℕ, (∀ᶠ n in atTop, IsLastVisit g n (k n) ∧ g (k n) ≠ 0) ∧
      Tendsto (fun n => unitDir (g (k n))) atTop (𝓝 u) := by
  classical
  let k : ℕ → ℕ := fun n => Classical.epsilon (fun j => IsLastVisit g n j)
  have hk : ∀ᶠ n in atTop, IsLastVisit g n (k n) :=
    (PartA.eventually_exists_isLastVisit_of_injective hg.injective).mono fun n hn =>
      Classical.epsilon_spec hn
  refine ⟨k, ?_, ?_⟩
  · filter_upwards [hk, eventually_gt_atTop 0] with n hn hpos
    exact ⟨hn, hn.ne_zero hg.adj hpos⟩
  · exact (ccwDirections_tendsto_unitDir hg hd).comp (ccwDirections_tendsto_lastVisit hg hk)

/-- Positive scalings do not change the counterclockwise cyclic order. -/
theorem ccwDirections_argCCW_of_smul {a b c : ℂ} {r s t : ℝ} (hr : 0 < r) (hs : 0 < s)
    (ht : 0 < t) (h : ArgCCW ((r : ℂ) * a) ((s : ℂ) * b) ((t : ℂ) * c)) : ArgCCW a b c := by
  obtain ⟨ha, hb, hc, h⟩ := h
  rw [Complex.arg_real_mul a hr, Complex.arg_real_mul b hs, Complex.arg_real_mul c ht] at h
  exact ⟨(mul_ne_zero_iff.mp ha).2, (mul_ne_zero_iff.mp hb).2, (mul_ne_zero_iff.mp hc).2, h⟩

/-- Two cyclically consecutive positive determinants give the counterclockwise order of unit
vectors. -/
theorem ccwDirections_argCCW_of_two_pos_dets {a b c : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (h : (0 < PartA.complexDet a b ∧ 0 < PartA.complexDet b c) ∨
      (0 < PartA.complexDet b c ∧ 0 < PartA.complexDet c a) ∨
      (0 < PartA.complexDet c a ∧ 0 < PartA.complexDet a b)) : ArgCCW a b c := by
  have hself : ∀ x : ℂ, PartA.complexDet x x = 0 := fun x => by
    simp only [PartA.complexDet]; ring
  have key : ∀ {a b c : ℂ}, ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 →
      0 < PartA.complexDet a b → 0 < PartA.complexDet b c → ArgCCW a b c := by
    intro a b c ha hb hc hab hbc
    have hne1 : a ≠ b := by
      rintro rfl
      rw [hself] at hab
      exact lt_irrefl _ hab
    have hne2 : b ≠ c := by
      rintro rfl
      rw [hself] at hbc
      exact lt_irrefl _ hbc
    have hne3 : a ≠ c := by
      rintro rfl
      rw [PartA.complexDet_swap] at hbc
      linarith
    exact PartA.argCCW_of_two_nonneg_dets ha hb hc hne1 hne2 hne3 hab.le hbc.le
  rcases h with h | h | h
  · exact key ha hb hc h.1 h.2
  · exact (key hb hc ha h.1 h.2).rotate.rotate
  · exact (key hc ha hb h.1 h.2).rotate

/-- The determinant of two convergent sequences of points converges. -/
theorem ccwDirections_tendsto_det {a b : ℕ → Plane} {x y : Plane}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y)) :
    Tendsto (fun n => PartA.complexDet (PartA.planeToComplex (a n)) (PartA.planeToComplex (b n)))
      atTop (𝓝 (PartA.complexDet (PartA.planeToComplex x) (PartA.planeToComplex y))) := by
  have hc : Continuous (fun p : ℂ × ℂ => PartA.complexDet p.1 p.2) := by
    unfold PartA.complexDet
    fun_prop
  have h1 : Tendsto (fun n => PartA.planeToComplex (a n)) atTop (𝓝 (PartA.planeToComplex x)) :=
    (PartA.continuous_planeToComplex.tendsto x).comp ha
  have h2 : Tendsto (fun n => PartA.planeToComplex (b n)) atTop (𝓝 (PartA.planeToComplex y)) :=
    (PartA.continuous_planeToComplex.tendsto y).comp hb
  exact (hc.tendsto (PartA.planeToComplex x, PartA.planeToComplex y)).comp (h1.prodMk_nhds h2)

/-- Convergent unit vectors with limits in counterclockwise order are eventually in
counterclockwise order. -/
theorem ccwDirections_eventually_argCCW {w₁ w₂ w₃ : ℕ → Plane} {u₁ u₂ u₃ : Plane}
    (h₁ : Tendsto w₁ atTop (𝓝 u₁)) (h₂ : Tendsto w₂ atTop (𝓝 u₂))
    (h₃ : Tendsto w₃ atTop (𝓝 u₃)) (hn : ∀ᶠ n in atTop, ‖w₁ n‖ = 1 ∧ ‖w₂ n‖ = 1 ∧ ‖w₃ n‖ = 1)
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₃ : ‖u₃‖ = 1)
    (hccw : ArgCCW (PartA.planeToComplex u₁) (PartA.planeToComplex u₂)
      (PartA.planeToComplex u₃)) :
    ∀ᶠ n in atTop, ArgCCW (PartA.planeToComplex (w₁ n)) (PartA.planeToComplex (w₂ n))
      (PartA.planeToComplex (w₃ n)) := by
  have hpos := PartA.argCCW_two_pos_dets ((PartA.norm_planeToComplex u₁).trans hu₁)
    ((PartA.norm_planeToComplex u₂).trans hu₂) ((PartA.norm_planeToComplex u₃).trans hu₃) hccw
  have e12 := ccwDirections_tendsto_det h₁ h₂
  have e23 := ccwDirections_tendsto_det h₂ h₃
  have e31 := ccwDirections_tendsto_det h₃ h₁
  rcases hpos with h | h | h
  · filter_upwards [hn, e12.eventually (lt_mem_nhds h.1), e23.eventually (lt_mem_nhds h.2)]
      with n hn' a b
    exact ccwDirections_argCCW_of_two_pos_dets ((PartA.norm_planeToComplex _).trans hn'.1)
      ((PartA.norm_planeToComplex _).trans hn'.2.1) ((PartA.norm_planeToComplex _).trans hn'.2.2)
      (Or.inl ⟨a, b⟩)
  · filter_upwards [hn, e23.eventually (lt_mem_nhds h.1), e31.eventually (lt_mem_nhds h.2)]
      with n hn' a b
    exact ccwDirections_argCCW_of_two_pos_dets ((PartA.norm_planeToComplex _).trans hn'.1)
      ((PartA.norm_planeToComplex _).trans hn'.2.1) ((PartA.norm_planeToComplex _).trans hn'.2.2)
      (Or.inr (Or.inl ⟨a, b⟩))
  · filter_upwards [hn, e31.eventually (lt_mem_nhds h.1), e12.eventually (lt_mem_nhds h.2)]
      with n hn' a b
    exact ccwDirections_argCCW_of_two_pos_dets ((PartA.norm_planeToComplex _).trans hn'.1)
      ((PartA.norm_planeToComplex _).trans hn'.2.1) ((PartA.norm_planeToComplex _).trans hn'.2.2)
      (Or.inr (Or.inr ⟨a, b⟩))

/-- The planar point of a normalized lattice point is a positive multiple of the lattice point. -/
theorem ccwDirections_planeToComplex_unitDir (z : ℤ × ℤ) :
    PartA.planeToComplex (unitDir z) =
      (((‖toPlane z‖)⁻¹ : ℝ) : ℂ) * (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ) := by
  apply Complex.ext <;> simp [PartA.planeToComplex, unitDir, toPlane]

/-- **Rays with distinct single directions have ends ordered like their directions.** -/
theorem ccwDirections_endsCCW {g₁ g₂ g₃ : ℕ → ℤ × ℤ}
    (r₁ : Planar.IsRay Planar.squareLattice g₁) (r₂ : Planar.IsRay Planar.squareLattice g₂)
    (r₃ : Planar.IsRay Planar.squareLattice g₃) {u₁ u₂ u₃ : Plane}
    (hd₁ : dir g₁ = {u₁}) (hd₂ : dir g₂ = {u₂}) (hd₃ : dir g₃ = {u₃})
    (hccw : ArgCCW ⟨u₁ 0, u₁ 1⟩ ⟨u₂ 0, u₂ 1⟩ ⟨u₃ 0, u₃ 1⟩) : EndsCCW g₁ g₂ g₃ := by
  obtain ⟨k₁, hk₁, ht₁⟩ := ccwDirections_ray_data r₁ hd₁
  obtain ⟨k₂, hk₂, ht₂⟩ := ccwDirections_ray_data r₂ hd₂
  obtain ⟨k₃, hk₃, ht₃⟩ := ccwDirections_ray_data r₃ hd₃
  have hu₁ : ‖u₁‖ = 1 := (show u₁ ∈ dir g₁ by rw [hd₁]; exact mem_singleton u₁).1
  have hu₂ : ‖u₂‖ = 1 := (show u₂ ∈ dir g₂ by rw [hd₂]; exact mem_singleton u₂).1
  have hu₃ : ‖u₃‖ = 1 := (show u₃ ∈ dir g₃ by rw [hd₃]; exact mem_singleton u₃).1
  have hunit : ∀ᶠ n in atTop, ‖unitDir (g₁ (k₁ n))‖ = 1 ∧ ‖unitDir (g₂ (k₂ n))‖ = 1 ∧
      ‖unitDir (g₃ (k₃ n))‖ = 1 := by
    filter_upwards [hk₁, hk₂, hk₃] with n a b c
    exact ⟨ccwDirections_norm_unitDir a.2, ccwDirections_norm_unitDir b.2,
      ccwDirections_norm_unitDir c.2⟩
  have hev := ccwDirections_eventually_argCCW ht₁ ht₂ ht₃ hunit hu₁ hu₂ hu₃ hccw
  filter_upwards [hk₁, hk₂, hk₃, hev] with n a b c h
  refine ⟨k₁ n, k₂ n, k₃ n, a.1, b.1, c.1, ?_⟩
  rw [ccwDirections_planeToComplex_unitDir, ccwDirections_planeToComplex_unitDir,
    ccwDirections_planeToComplex_unitDir] at h
  exact ccwDirections_argCCW_of_smul (inv_pos.mpr (ccwDirections_norm_toPlane_pos a.2))
    (inv_pos.mpr (ccwDirections_norm_toPlane_pos b.2))
    (inv_pos.mpr (ccwDirections_norm_toPlane_pos c.2)) h

end AhlbergHoffman.A2.EndBoundary
