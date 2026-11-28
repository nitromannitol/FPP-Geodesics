/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Infra.Convex.Circle
public import Mathlib.Analysis.Convex.KreinMilman

/-!
# Choosing an extreme supporting functional that norms an entire contact arc

The argument includes flat faces and corners. If the arc has two distinct directions, a support at
the midpoint of their boundary points is unique. If the arc is a singleton, any extreme support at
its boundary point suffices. No regularity assumption on the norm is used.
-/

@[expose] public section

open Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

theorem isCompact_supportSet (μ : PlaneNorm) (p : Plane) : IsCompact (supportSet μ p) := by
  exact (AhlbergHoffman.Convex.isCompact_setOf_isSupporting μ.2).inter_right
    (isClosed_eq (by fun_prop) continuous_const)

theorem linearMap_eq_of_contact_pair {μ : PlaneNorm} {r s : Plane →L[ℝ] ℝ}
    {u v : Plane} (hu : u ∈ contactArc μ r) (hv : v ∈ contactArc μ r) (huv : u ≠ v)
    (hsu : s u = r u) (hsv : s v = r v) : s = r := by
  have hdet : u 0 * v 1 - u 1 * v 0 ≠ 0 := by
    intro hδ
    have hu1 := AhlbergHoffman.Convex.norm_sq_eq u
    have hv1 := AhlbergHoffman.Convex.norm_sq_eq v
    rw [hu.1] at hu1
    rw [hv.1] at hv1
    have hc : (u 0 * v 0 + u 1 * v 1) ^ 2 = 1 := by
      linear_combination (-(v 0 ^ 2 + v 1 ^ 2)) * hu1 - hv1 - (u 0 * v 1 - u 1 * v 0) * hδ
    have hc' : (u 0 * v 0 + u 1 * v 1 - 1) *
        (u 0 * v 0 + u 1 * v 1 + 1) = 0 := by linear_combination hc
    rcases mul_eq_zero.mp hc' with h | h
    · apply huv
      rw [AhlbergHoffman.Convex.eq_iff]
      have hs : (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 = 0 := by
        linear_combination (-1) * hu1 - hv1 - 2 * h
      have e0 := (pow_eq_zero_iff two_ne_zero).mp
        (le_antisymm (by linarith only [hs, sq_nonneg (u 1 - v 1)]) (sq_nonneg (u 0 - v 0)))
      have e1 := (pow_eq_zero_iff two_ne_zero).mp
        (le_antisymm (by linarith only [hs, sq_nonneg (u 0 - v 0)]) (sq_nonneg (u 1 - v 1)))
      constructor
      · linarith only [e0]
      · linarith only [e1]
    · have hvu : v = -u := by
        rw [AhlbergHoffman.Convex.eq_iff]
        simp only [PiLp.neg_apply]
        have hs : (u 0 + v 0) ^ 2 + (u 1 + v 1) ^ 2 = 0 := by
          linear_combination (-1) * hu1 - hv1 + 2 * h
        have e0 := (pow_eq_zero_iff two_ne_zero).mp
          (le_antisymm (by linarith only [hs, sq_nonneg (u 1 + v 1)]) (sq_nonneg (u 0 + v 0)))
        have e1 := (pow_eq_zero_iff two_ne_zero).mp
          (le_antisymm (by linarith only [hs, sq_nonneg (u 0 + v 0)]) (sq_nonneg (u 1 + v 1)))
        constructor
        · linarith only [e0]
        · linarith only [e1]
      have h1 := hu.2
      have h2 := hv.2
      rw [hvu, map_neg_eq_map, map_neg, h1] at h2
      have hμu : μ.1 u = 0 := by linarith only [h1, h2]
      have hn := hu.1
      rw [μ.2 u hμu, norm_zero] at hn
      exact zero_ne_one hn
  let a := s AhlbergHoffman.Convex.e0 - r AhlbergHoffman.Convex.e0
  let b := s AhlbergHoffman.Convex.e1 - r AhlbergHoffman.Convex.e1
  have hexpand (q : Plane) : s q - r q = q 0 * a + q 1 * b := by
    conv_lhs => rw [AhlbergHoffman.Convex.decomp q]
    simp only [map_add, map_smul, smul_eq_mul, a, b]
    ring
  have hu0 : u 0 * a + u 1 * b = 0 := by rw [← hexpand, hsu, sub_self]
  have hv0 : v 0 * a + v 1 * b = 0 := by rw [← hexpand, hsv, sub_self]
  have ha : (u 0 * v 1 - u 1 * v 0) * a = 0 := by
    linear_combination v 1 * hu0 - u 1 * hv0
  have hb : (u 0 * v 1 - u 1 * v 0) * b = 0 := by
    linear_combination u 0 * hv0 - v 0 * hu0
  have ha0 := (mul_eq_zero.mp ha).resolve_left hdet
  have hb0 := (mul_eq_zero.mp hb).resolve_left hdet
  ext q
  have h := hexpand q
  rw [ha0, hb0, mul_zero, mul_zero, add_zero] at h
  exact sub_eq_zero.mp h

/-- For a nontrivial contact arc, some boundary point has the original functional as its unique
support. This is the midpoint of two distinct normalized contact points. -/
theorem exists_supportSet_singleton_of_contactArc_nontrivial (μ : PlaneNorm)
    {r : Plane →L[ℝ] ℝ} (hr : IsSupporting μ r) (hnt : (contactArc μ r).Nontrivial) :
    ∃ p : Plane, μ.1 p = 1 ∧ supportSet μ p = {r} := by
  obtain ⟨u, hu, v, hv, huv⟩ := hnt
  have hupos : 0 < μ.1 u := AhlbergHoffman.Convex.pos_of_ne_zero μ.2
    (by intro h; have hn := hu.1; rw [h, norm_zero] at hn; exact zero_ne_one hn)
  have hvpos : 0 < μ.1 v := AhlbergHoffman.Convex.pos_of_ne_zero μ.2
    (by intro h; have hn := hv.1; rw [h, norm_zero] at hn; exact zero_ne_one hn)
  let U := (μ.1 u)⁻¹ • u
  let V := (μ.1 v)⁻¹ • v
  have hU : μ.1 U = 1 := by
    dsimp [U]
    rw [map_smul_eq_mul, norm_inv, Real.norm_of_nonneg hupos.le,
      inv_mul_cancel₀ hupos.ne']
  have hV : μ.1 V = 1 := by
    dsimp [V]
    rw [map_smul_eq_mul, norm_inv, Real.norm_of_nonneg hvpos.le,
      inv_mul_cancel₀ hvpos.ne']
  have hrU : r U = 1 := by
    dsimp [U]
    rw [map_smul, smul_eq_mul, ← hu.2, inv_mul_cancel₀ hupos.ne']
  have hrV : r V = 1 := by
    dsimp [V]
    rw [map_smul, smul_eq_mul, ← hv.2, inv_mul_cancel₀ hvpos.ne']
  let p : Plane := (1 / 2 : ℝ) • (U + V)
  have hrp : r p = 1 := by
    dsimp only [p]
    rw [map_smul, map_add, hrU, hrV, smul_eq_mul]
    norm_num
  have hp : μ.1 p = 1 := by
    apply le_antisymm
    · calc
        μ.1 p = (1 / 2 : ℝ) * μ.1 (U + V) := by
          change μ.1 ((1 / 2 : ℝ) • (U + V)) = _
          rw [map_smul_eq_mul]
          norm_num
        _ ≤ (1 / 2 : ℝ) * (μ.1 U + μ.1 V) :=
          mul_le_mul_of_nonneg_left (map_add_le_add _ _ _) (by norm_num)
        _ = 1 := by rw [hU, hV]; norm_num
    · rw [← hrp]
      exact AhlbergHoffman.Convex.IsSupporting.le μ.2 hr p
  refine ⟨p, hp, Set.ext fun s => ?_⟩
  constructor
  · intro hs
    have hsU : s U ≤ 1 := by
      simpa only [hU] using AhlbergHoffman.Convex.IsSupporting.le μ.2 hs.1 U
    have hsV : s V ≤ 1 := by
      simpa only [hV] using AhlbergHoffman.Convex.IsSupporting.le μ.2 hs.1 V
    have hsum : (1 / 2 : ℝ) * (s U + s V) = 1 := by
      simpa only [p, map_smul, map_add, smul_eq_mul] using hs.2
    have hsUeq : s U = 1 := by linarith only [hsU, hsV, hsum]
    have hsVeq : s V = 1 := by linarith only [hsU, hsV, hsum]
    have hsu : s u = r u := by
      have h := hsUeq.trans hrU.symm
      simp only [U, map_smul, smul_eq_mul] at h
      exact mul_left_cancel₀ (inv_ne_zero hupos.ne') h
    have hsv : s v = r v := by
      have h := hsVeq.trans hrV.symm
      simp only [V, map_smul, smul_eq_mul] at h
      exact mul_left_cancel₀ (inv_ne_zero hvpos.ne') h
    exact linearMap_eq_of_contact_pair hu hv huv hsu hsv
  · intro hs
    rcases Set.mem_singleton_iff.mp hs with rfl
    exact ⟨hr, hrp⟩

/-- An endpoint support whose contact arc contains the given contact arc. This is the exact
convex-geometric input needed to select the reference family from the existence of canonical families
at endpoint slopes. -/
theorem exists_extreme_support_contactArc_subset (μ : PlaneNorm) {r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) :
    ∃ (p : Plane) (s : Plane →L[ℝ] ℝ), μ.1 p = 1 ∧
      s ∈ (supportSet μ p).extremePoints ℝ ∧ contactArc μ r ⊆ contactArc μ s := by
  classical
  by_cases hnt : (contactArc μ r).Nontrivial
  · obtain ⟨p, hp, hset⟩ := exists_supportSet_singleton_of_contactArc_nontrivial μ hr hnt
    refine ⟨p, r, hp, ?_, Set.Subset.refl _⟩
    rw [hset, extremePoints_singleton]
    rfl
  · have hsub : (contactArc μ r).Subsingleton := by
      intro u hu v hv
      by_contra hne
      exact hnt ⟨u, hu, v, hv, hne⟩
    obtain ⟨u, hu⟩ := AhlbergHoffman.Convex.IsSupporting.contactArc_nonempty hr
    have hupos : 0 < μ.1 u := AhlbergHoffman.Convex.pos_of_ne_zero μ.2
      (by intro h; have hn := hu.1; rw [h, norm_zero] at hn; exact zero_ne_one hn)
    let p := (μ.1 u)⁻¹ • u
    have hp : μ.1 p = 1 := by
      dsimp [p]
      rw [map_smul_eq_mul, norm_inv, Real.norm_of_nonneg hupos.le,
        inv_mul_cancel₀ hupos.ne']
    have hrp : r p = 1 := by
      dsimp [p]
      rw [map_smul, smul_eq_mul, ← hu.2, inv_mul_cancel₀ hupos.ne']
    obtain ⟨s, hs⟩ := (isCompact_supportSet μ p).extremePoints_nonempty ⟨r, hr, hrp⟩
    have hsp : s p = 1 := (extremePoints_subset hs).2
    have hsu : s u = μ.1 u := by
      dsimp only [p] at hsp
      rw [map_smul, smul_eq_mul] at hsp
      apply mul_left_cancel₀ (inv_ne_zero hupos.ne')
      rwa [inv_mul_cancel₀ hupos.ne']
    refine ⟨p, s, hp, hs, fun v hv => ?_⟩
    have hvu := hsub hv hu
    subst v
    exact ⟨hu.1, hsu.symm⟩

end AhlbergHoffman.A2.PartA
