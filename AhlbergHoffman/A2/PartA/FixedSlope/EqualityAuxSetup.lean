/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.BasicAux
public import AhlbergHoffman.A2.PartA.Obligations.Families
import AhlbergHoffman.A2.PartA.CompareAuxCone

/-!
# Fixed-slope uniqueness: transverse gap and forward escape for a given normal

The geometry of `exists_fixed_halfPlane_setup`, for an arbitrary normal that is positive on the
contact arc.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

private theorem eq_fixedTau_ne_zero (n : Z2) (hn : n ∈ eightNormals) :
    fixedTau n ≠ 0 := by
  intro h
  rcases n with ⟨a, b⟩
  change (-b, a) = 0 at h
  have hb : b = 0 := by simpa using congrArg Prod.fst h
  have ha : a = 0 := by simpa using congrArg Prod.snd h
  subst a
  subst b
  simp [eightNormals] at hn

private theorem eq_fixed_positive_gap
    (μ : PlaneNorm) (r : Plane →L[ℝ] ℝ) (n : Z2)
    (hcone : ∀ u ∈ contactArc μ r,
      0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1)
    (hsupp : IsSupporting μ r) (x : Plane) (hx : x ≠ 0)
    (hLx : R418.linearOfPair (n.1 : ℝ) (n.2 : ℝ) x = 0) :
    0 < μ.1 x - r x := by
  have hle : r x ≤ μ.1 x := Convex.IsSupporting.le μ.2 hsupp x
  have hgap : 0 ≤ μ.1 x - r x := sub_nonneg.mpr hle
  by_contra hnot
  have hgap0 : μ.1 x - r x = 0 := le_antisymm (le_of_not_gt hnot) hgap
  have heq : μ.1 x = r x := by linarith
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : Plane := ‖x‖⁻¹ • x
  have huNorm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxnorm.ne']
  have huEq : μ.1 u = r u := by
    dsimp [u]
    rw [map_smul_eq_mul, map_smul, smul_eq_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr hxnorm.le), heq]
  have huL : R418.linearOfPair (n.1 : ℝ) (n.2 : ℝ) u = 0 := by
    dsimp [u]
    rw [map_smul, smul_eq_mul, hLx, mul_zero]
  have huDot : (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1 = 0 := by
    simpa only [R418.linearOfPair_apply] using huL
  have hpos := hcone u ⟨huNorm, huEq⟩
  rw [huDot] at hpos
  norm_num at hpos

/-- The transverse gap for a normal that is positive on the contact arc. -/
theorem eq_fixed_gap (μ : PlaneNorm) (r : Plane →L[ℝ] ℝ) (hsupp : IsSupporting μ r)
    (n : Z2) (hn : n ∈ eightNormals)
    (hcone : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1) :
    ∃ κ > 0, ∀ s : ℝ, κ * |s| ≤
      μ.1 (s • toPlane (fixedTau n)) - r (s • toPlane (fixedTau n)) := by
  have hτne : fixedTau n ≠ 0 := eq_fixedTau_ne_zero n hn
  have htne : toPlane (fixedTau n) ≠ 0 := by
    intro h
    have h₁ := congrArg (fun z : Plane => z 0) h
    have h₂ := congrArg (fun z : Plane => z 1) h
    have hτ : fixedTau n = 0 := by
      apply Prod.ext
      · simpa [toPlane] using h₁
      · simpa [toPlane] using h₂
    exact hτne hτ
  have hLτ : R418.linearOfPair (n.1 : ℝ) (n.2 : ℝ) (toPlane (fixedTau n)) = 0 := by
    rw [R418.linearOfPair_toPlane]
    simp only [Int.cast_neg]
    ring
  have hgapPos := eq_fixed_positive_gap μ r n hcone hsupp
    (toPlane (fixedTau n)) htne hLτ
  have hgapNeg := eq_fixed_positive_gap μ r n hcone hsupp
    (-toPlane (fixedTau n)) (neg_ne_zero.mpr htne) (by
      rw [map_neg, hLτ]
      simp)
  let κ := min (μ.1 (toPlane (fixedTau n)) - r (toPlane (fixedTau n)))
      (μ.1 (-toPlane (fixedTau n)) - r (-toPlane (fixedTau n)))
  have hκ : 0 < κ := lt_min hgapPos hgapNeg
  refine ⟨κ, hκ, ?_⟩
  intro s
  by_cases hs : 0 ≤ s
  · have hμs : μ.1 (s • toPlane (fixedTau n)) = s * μ.1 (toPlane (fixedTau n)) := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hs]
    have hrs : r (s • toPlane (fixedTau n)) = s * r (toPlane (fixedTau n)) := by
      rw [map_smul, smul_eq_mul]
    rw [hμs, hrs, abs_of_nonneg hs]
    have hκle : κ ≤ μ.1 (toPlane (fixedTau n)) - r (toPlane (fixedTau n)) :=
      min_le_left _ _
    dsimp [κ] at hκle
    nlinarith
  · have hs' : s < 0 := lt_of_not_ge hs
    have hsmul : s • toPlane (fixedTau n) = |s| • -toPlane (fixedTau n) := by
      rw [abs_of_neg hs']
      simp
    have hμs : μ.1 (|s| • -toPlane (fixedTau n)) = |s| * μ.1 (-toPlane (fixedTau n)) := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (abs_nonneg s)]
    have hrs : r (|s| • -toPlane (fixedTau n)) = |s| * r (-toPlane (fixedTau n)) := by
      rw [map_smul, smul_eq_mul]
    rw [hsmul, hμs, hrs]
    have hκle : κ ≤ μ.1 (-toPlane (fixedTau n)) - r (-toPlane (fixedTau n)) :=
      min_le_right _ _
    dsimp [κ] at hκle
    calc
      κ * |s| ≤
          (μ.1 (-toPlane (fixedTau n)) - r (-toPlane (fixedTau n))) * |s| :=
        mul_le_mul_of_nonneg_right hκle (abs_nonneg s)
      _ = |s| * μ.1 (-toPlane (fixedTau n)) - |s| * r (-toPlane (fixedTau n)) := by ring

/-- Linear rays escape forward in the normal direction. -/
theorem eq_ae_fixed_forward (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (r : Plane →L[ℝ] ℝ)
    (n : Z2)
    (hcone : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1) :
    ∀ᵐ ω ∂P, ∀ v : Z2, ∀ g ∈ rays ω v, BusemannLinearTo ω g r →
      Tendsto (fun k => normalCoord n (g k)) atTop atTop := by
  have hmetric : ∀ᵐ ω ∂P, IsMetricConfig ω := AhlbergHoffman.A2.ae_isMetricConfig P hP
  have hshapeDir := R418.rayb_supporting_direction_ae P μ hμ
  filter_upwards [hmetric, hshapeDir] with ω hω hdir v g hg hraySlope
  obtain ⟨hsupp, hdirs⟩ := hdir hω.1 g r hg.2 hraySlope
  have hDirected : R418.IsDirectedIn (contactArc μ r) g :=
    R418.Deductions.isDirectedIn_of_dir_subset
      (R418.Deductions.tendsto_cofinite_of_isRay hω.1 hg.2) hdirs
  have ht := tendsto_linear_atTop_of_directed (Convex.isCompact_contactArc r)
    (Convex.IsSupporting.contactArc_nonempty hsupp) hDirected
    (R418.linearOfPair (n.1 : ℝ) (n.2 : ℝ)) (fun u hu => by
      simpa only [R418.linearOfPair_apply] using hcone u hu)
  apply (tendsto_intCast_atTop_iff (R := ℝ)).mp
  simpa only [R418.linearOfPair_toPlane, Int.cast_add, Int.cast_mul, normalCoord] using ht

