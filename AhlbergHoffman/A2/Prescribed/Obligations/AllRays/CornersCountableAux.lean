/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.Infra.Convex.Basic
public import Mathlib.Topology.Bases
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Helpers for the countability of corners

Part III, Section 5.1. For a corner `p` the supporting set `I_p` contains two distinct
forms `s₁ ≠ s₂`, and the open sector `{a s₁ + b s₂ : a, b > 0}` of the dual plane is the cone over the
relative interior of the segment `[s₁, s₂]`. Sectors of distinct corners are disjoint (a common form
`σ = a s₁ + b s₂ = a' t₁ + b' t₂` forces `s₁, s₂` to take the value `1` at both corners, and two
distinct forms with value `1` at two points have these points equal), and every sector is open and
nonempty in the second countable space `ℝ²*`, so there are countably many corners.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.Prescribed

/-- A linear functional on the plane in coordinates. -/
theorem cornersCountable_apply (s : Plane →L[ℝ] ℝ) (x : Plane) :
    s x = x 0 * s Convex.e0 + x 1 * s Convex.e1 := by
  conv_lhs => rw [Convex.decomp x]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The real-number core of `cornersCountable_eq_of_eq_one`. -/
theorem cornersCountable_alg {α₁ β₁ α₂ β₂ p₀ p₁ q₀ q₁ : ℝ}
    (F1 : α₁ * p₀ + β₁ * p₁ = 1) (F2 : α₂ * p₀ + β₂ * p₁ = 1)
    (F3 : α₁ * q₀ + β₁ * q₁ = 1) (F4 : α₂ * q₀ + β₂ * q₁ = 1)
    (hv : ¬ (p₀ - q₀ = 0 ∧ p₁ - q₁ = 0)) : α₁ = α₂ ∧ β₁ = β₂ := by
  have G1 : α₁ * (p₀ - q₀) + β₁ * (p₁ - q₁) = 0 := by linear_combination F1 - F3
  have G2 : α₂ * (p₀ - q₀) + β₂ * (p₁ - q₁) = 0 := by linear_combination F2 - F4
  have hdet : (p₀ - q₀) * p₁ - (p₁ - q₁) * p₀ ≠ 0 := by
    intro hd
    apply hv
    constructor
    · linear_combination (-(p₀ - q₀)) * F1 + β₁ * hd + p₀ * G1
    · linear_combination (-(p₁ - q₁)) * F1 - α₁ * hd + p₁ * G1
  have H1 : (α₁ - α₂) * p₀ + (β₁ - β₂) * p₁ = 0 := by linear_combination F1 - F2
  have H2 : (α₁ - α₂) * (p₀ - q₀) + (β₁ - β₂) * (p₁ - q₁) = 0 := by
    linear_combination G1 - G2
  have hA : (α₁ - α₂) * ((p₀ - q₀) * p₁ - (p₁ - q₁) * p₀) = 0 := by
    linear_combination p₁ * H2 - (p₁ - q₁) * H1
  have hB : (β₁ - β₂) * ((p₀ - q₀) * p₁ - (p₁ - q₁) * p₀) = 0 := by
    linear_combination (p₀ - q₀) * H1 - p₀ * H2
  exact ⟨sub_eq_zero.1 ((mul_eq_zero.1 hA).resolve_right hdet),
    sub_eq_zero.1 ((mul_eq_zero.1 hB).resolve_right hdet)⟩

/-- Two distinct linear functionals both taking the value `1` at two points: the points coincide
(two distinct level lines meet in at most one point). -/
theorem cornersCountable_eq_of_eq_one {s₁ s₂ : Plane →L[ℝ] ℝ} (hne : s₁ ≠ s₂) {p q : Plane}
    (h1p : s₁ p = 1) (h2p : s₂ p = 1) (h1q : s₁ q = 1) (h2q : s₂ q = 1) : p = q := by
  by_contra hpq
  apply hne
  have hv : ¬ (p 0 - q 0 = 0 ∧ p 1 - q 1 = 0) := by
    rintro ⟨h0, h1⟩
    exact hpq ((Convex.eq_iff p q).2 ⟨by linarith, by linarith⟩)
  have F : ∀ (s : Plane →L[ℝ] ℝ) (x : Plane), s x = 1 →
      s Convex.e0 * x 0 + s Convex.e1 * x 1 = 1 := fun s x h => by
    have := cornersCountable_apply s x
    linarith
  have key := cornersCountable_alg (F s₁ p h1p) (F s₂ p h2p) (F s₁ q h1q) (F s₂ q h2q) hv
  refine ContinuousLinearMap.ext fun x => ?_
  rw [cornersCountable_apply s₁ x, cornersCountable_apply s₂ x, key.1, key.2]

/-- Real-number core of `cornersCountable_det_ne_zero`. -/
theorem cornersCountable_alg_det {α₁ β₁ α₂ β₂ p₀ p₁ : ℝ}
    (F1 : p₀ * α₁ + p₁ * β₁ = 1) (F2 : p₀ * α₂ + p₁ * β₂ = 1)
    (hD : α₁ * β₂ - β₁ * α₂ = 0) : α₁ = α₂ ∧ β₁ = β₂ :=
  ⟨by linear_combination α₂ * F1 - α₁ * F2 + p₁ * hD,
    by linear_combination β₂ * F1 - β₁ * F2 - p₀ * hD⟩

/-- Two distinct forms with the same value `1` at a point are linearly independent. -/
theorem cornersCountable_det_ne_zero {s₁ s₂ : Plane →L[ℝ] ℝ} {p : Plane}
    (h1 : s₁ p = 1) (h2 : s₂ p = 1) (hne : s₁ ≠ s₂) :
    s₁ Convex.e0 * s₂ Convex.e1 - s₁ Convex.e1 * s₂ Convex.e0 ≠ 0 := by
  intro hD
  apply hne
  have e1 := cornersCountable_apply s₁ p
  have e2 := cornersCountable_apply s₂ p
  have key := cornersCountable_alg_det (by linarith : p 0 * s₁ Convex.e0 + p 1 * s₁ Convex.e1 = 1)
    (by linarith : p 0 * s₂ Convex.e0 + p 1 * s₂ Convex.e1 = 1) hD
  refine ContinuousLinearMap.ext fun x => ?_
  rw [cornersCountable_apply s₁ x, cornersCountable_apply s₂ x, key.1, key.2]

/-- The open cone `{a s₁ + b s₂ : a, b > 0}` spanned by two forms with nonzero determinant is open
in the dual plane. -/
theorem cornersCountable_isOpen_cone {s₁ s₂ : Plane →L[ℝ] ℝ}
    (hD : s₁ Convex.e0 * s₂ Convex.e1 - s₁ Convex.e1 * s₂ Convex.e0 ≠ 0) :
    IsOpen {f : Plane →L[ℝ] ℝ | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ f = a • s₁ + b • s₂} := by
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = s₁ Convex.e0 * s₂ Convex.e1 - s₁ Convex.e1 * s₂ Convex.e0 :=
    ⟨_, rfl⟩
  rw [← hDdef] at hD
  have hset : {f : Plane →L[ℝ] ℝ | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ f = a • s₁ + b • s₂} =
      {f : Plane →L[ℝ] ℝ | 0 < (f Convex.e0 * s₂ Convex.e1 - f Convex.e1 * s₂ Convex.e0) / D ∧
        0 < (s₁ Convex.e0 * f Convex.e1 - s₁ Convex.e1 * f Convex.e0) / D} := by
    ext f
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      simp only [add_apply, smul_apply, smul_eq_mul]
      constructor
      · have : ((a * s₁ Convex.e0 + b * s₂ Convex.e0) * s₂ Convex.e1 -
            (a * s₁ Convex.e1 + b * s₂ Convex.e1) * s₂ Convex.e0) / D = a := by
          rw [div_eq_iff hD, hDdef]; ring
        rw [this]; exact ha
      · have : (s₁ Convex.e0 * (a * s₁ Convex.e1 + b * s₂ Convex.e1) -
            s₁ Convex.e1 * (a * s₁ Convex.e0 + b * s₂ Convex.e0)) / D = b := by
          rw [div_eq_iff hD, hDdef]; ring
        rw [this]; exact hb
    · rintro ⟨hA, hB⟩
      refine ⟨_, _, hA, hB, ContinuousLinearMap.ext fun x => ?_⟩
      rw [add_apply, smul_apply,
        smul_apply, smul_eq_mul, smul_eq_mul, cornersCountable_apply f x,
        cornersCountable_apply s₁ x, cornersCountable_apply s₂ x]
      field_simp
      rw [hDdef]
      ring
  rw [hset]
  have c : ∀ y : Plane, Continuous fun f : Plane →L[ℝ] ℝ => f y :=
    fun y => (ContinuousLinearMap.apply ℝ ℝ y).continuous
  have c0 : Continuous fun _ : Plane →L[ℝ] ℝ => (0 : ℝ) := continuous_const
  refine (isOpen_lt c0 ?_).inter (isOpen_lt c0 ?_)
  · exact (((c _).mul continuous_const).sub ((c _).mul continuous_const)).div_const D
  · exact ((continuous_const.mul (c _)).sub (continuous_const.mul (c _))).div_const D

/-- The sector of a point `p`: the union of the open cones over the open segments `(s₁, s₂)` of
pairs of distinct elements of `I_p`. -/
def cornersCountableSector (μ : PlaneNorm) (p : Plane) : Set (Plane →L[ℝ] ℝ) :=
  {f | ∃ s₁ ∈ supportSet μ p, ∃ s₂ ∈ supportSet μ p, s₁ ≠ s₂ ∧
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ f = a • s₁ + b • s₂}

/-- A supporting form at `p` is at most `1` on the unit sphere. -/
theorem cornersCountable_le_one {μ : PlaneNorm} {p q : Plane} {s : Plane →L[ℝ] ℝ}
    (hs : s ∈ supportSet μ p) (hq : μ.1 q = 1) : s q ≤ 1 := by
  obtain ⟨-, -, -, hle⟩ := hs.1
  exact hle q hq.le

theorem cornersCountable_isOpen_sector (μ : PlaneNorm) (p : Plane) :
    IsOpen (cornersCountableSector μ p) := by
  rw [isOpen_iff_forall_mem_open]
  rintro f ⟨s₁, h₁, s₂, h₂, hne, a, b, ha, hb, rfl⟩
  refine ⟨{f | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ f = a • s₁ + b • s₂}, ?_,
    cornersCountable_isOpen_cone (cornersCountable_det_ne_zero h₁.2 h₂.2 hne), ⟨a, b, ha, hb, rfl⟩⟩
  rintro g ⟨a', b', ha', hb', rfl⟩
  exact ⟨s₁, h₁, s₂, h₂, hne, a', b', ha', hb', rfl⟩

theorem cornersCountable_nonempty_sector {μ : PlaneNorm} {p : Plane} (hp : IsCorner μ p) :
    (cornersCountableSector μ p).Nonempty := by
  obtain ⟨s₁, h₁, s₂, h₂, hne⟩ := hp.2
  exact ⟨(1 : ℝ) • s₁ + (1 : ℝ) • s₂, s₁, h₁, s₂, h₂, hne, 1, 1, one_pos, one_pos, rfl⟩

/-- Sectors of distinct corners are disjoint. -/
theorem cornersCountable_disjoint_sector {μ : PlaneNorm} {p q : Plane} (hp : IsCorner μ p)
    (hq : IsCorner μ q) (hpq : p ≠ q) :
    Disjoint (cornersCountableSector μ p) (cornersCountableSector μ q) := by
  rw [Set.disjoint_left]
  rintro f ⟨s₁, h₁, s₂, h₂, hne, a, b, ha, hb, rfl⟩ ⟨t₁, k₁, t₂, k₂, -, a', b', ha', hb', heq⟩
  have hp1 := hp.1
  have hq1 := hq.1
  have e1 := congrArg (fun f : Plane →L[ℝ] ℝ => f p) heq
  have e2 := congrArg (fun f : Plane →L[ℝ] ℝ => f q) heq
  simp only [add_apply, smul_apply, smul_eq_mul, h₁.2, h₂.2, k₁.2, k₂.2] at e1 e2
  have t1p := cornersCountable_le_one k₁ hp1
  have t2p := cornersCountable_le_one k₂ hp1
  have s1q := cornersCountable_le_one h₁ hq1
  have s2q := cornersCountable_le_one h₂ hq1
  have hsum : a + b = a' + b' := by
    nlinarith [mul_le_mul_of_nonneg_left t1p ha'.le, mul_le_mul_of_nonneg_left t2p hb'.le,
      mul_le_mul_of_nonneg_left s1q ha.le, mul_le_mul_of_nonneg_left s2q hb.le]
  have ha1 : a * (1 - s₁ q) = 0 := by
    nlinarith [mul_nonneg ha.le (sub_nonneg.2 s1q), mul_nonneg hb.le (sub_nonneg.2 s2q)]
  have hb1 : b * (1 - s₂ q) = 0 := by
    nlinarith [mul_nonneg ha.le (sub_nonneg.2 s1q), mul_nonneg hb.le (sub_nonneg.2 s2q)]
  have hs1 : s₁ q = 1 := by
    have := (mul_eq_zero.1 ha1).resolve_left ha.ne'
    linarith
  have hs2 : s₂ q = 1 := by
    have := (mul_eq_zero.1 hb1).resolve_left hb.ne'
    linarith
  exact hpq (cornersCountable_eq_of_eq_one hne h₁.2 h₂.2 hs1 hs2)

/-- There are only countably many corners of the unit sphere of a norm. -/
theorem cornersCountable_isCorner (μ : PlaneNorm) : {p : Plane | IsCorner μ p}.Countable := by
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := cornersCountableSector μ) ?_
    (fun p _ => cornersCountable_isOpen_sector μ p)
    (fun p hp => cornersCountable_nonempty_sector hp)
  intro p hp q hq hpq
  exact cornersCountable_disjoint_sector hp hq hpq

/-- The normalization `u ↦ u / μ(u)` is injective on unit vectors. -/
theorem cornersCountable_injOn (μ : PlaneNorm) :
    Set.InjOn (fun u : Plane => (μ.1 u)⁻¹ • u) {u : Plane | ‖u‖ = 1} := by
  intro u hu v hv h
  simp only at h
  have hnorm : ∀ w : Plane, ‖w‖ = 1 → ‖(μ.1 w)⁻¹ • w‖ = (μ.1 w)⁻¹ := fun w hw => by
    rw [norm_smul, hw, mul_one, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (apply_nonneg μ.1 w))]
  have hne : ∀ w : Plane, ‖w‖ = 1 → μ.1 w ≠ 0 := fun w hw h0 => by
    have := μ.2 w h0
    rw [this, norm_zero] at hw
    exact zero_ne_one hw
  have hinv : (μ.1 u)⁻¹ = (μ.1 v)⁻¹ := by
    rw [← hnorm u hu, ← hnorm v hv]
    exact congrArg norm h
  have hμ : μ.1 u = μ.1 v := inv_injective hinv
  have h' : (μ.1 u)⁻¹ • u = (μ.1 u)⁻¹ • v := by
    rw [h, hμ]
  exact smul_right_injective _ (inv_ne_zero (hne u hu)) h'

end AhlbergHoffman.A2.Prescribed
