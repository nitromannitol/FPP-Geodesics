/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.Frame.ContactSector
import Mathlib.Tactic.Linarith

/-!
# The strict-cone case for a contact set

If the extreme contact directions are separated by less than a right angle,
a bisector frame gives a uniform strict cone margin to the set and its
quarter-turn image.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman Set

theorem exists_strict_contact_frame (μ : PlaneNorm)
    {q : Plane →L[ℝ] ℝ} (hq : IsSupporting μ q)
    {K : Set Plane} (hsub : K ⊆ contactArc μ q)
    {u v : Plane} (hu : u ∈ contactArc μ q) (hv : v ∈ contactArc μ q)
    (hends : ∀ w ∈ K, contactSlope q u ≤ contactSlope q w ∧
      contactSlope q w ≤ contactSlope q v)
    (hslt : contactSlope q u < contactSlope q v)
    (hdot : 0 < planeDot u v) :
    ∃ A : Plane ≃ₗᵢ[ℝ] Plane, LinearMap.det A.toLinearMap = 1 ∧
      (∀ w ∈ K, 0 ≤ (A w) 0 ∧ (A w) 1 ≤ 0) ∧
      (∀ w ∈ planeRot '' K, 0 ≤ (A w) 0 ∧ 0 ≤ (A w) 1) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ w ∈ K ∪ planeRot '' K,
        c * |(A w) 1| < (A w) 0) := by
  have hd : 0 < planeDet u v := contactSlope_det_pos_of_lt μ hq hu hv hslt
  obtain ⟨A, hdetA, hu0, hu1, hv0, hv1, hJu0, hJu1, hJv0, hJv1,
      hcomm, hdotPres, hstrict⟩ := frame_of_nonobtuse_unit_pair hu.1 hv.1 hdot.le
  obtain ⟨hx₁, hy₁, hx₂, hy₂⟩ := hstrict hdot
  let x₁ := (A u) 0
  let y₁ := -(A u) 1
  let x₂ := (A v) 0
  let y₂ := -(A v) 1
  have hx₁pos : 0 < x₁ := by exact hx₁
  have hy₁pos : 0 < y₁ := by exact neg_pos.mpr hy₁
  have hx₂pos : 0 < x₂ := by exact hx₂
  have hy₂pos : 0 < y₂ := by exact neg_pos.mpr hy₂
  obtain ⟨c, hc, hcy₁, hcx₁, hcy₂, hcx₂⟩ :=
    exists_strict_margin_for_endpoints hx₁pos hy₁pos hx₂pos hy₂pos
  have hdecomp (w : Plane) (hw : w ∈ K) :
      ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧ w = α • u + β • v := by
    exact contact_combo_of_slope_between μ hq hu hv (hsub hw) hslt
      (hends w hw).1 (hends w hw).2
  have hmarginAt (w : Plane) (hw : w ∈ K) :
      c * |(A w) 1| < (A w) 0 ∧
      c * |(A (planeRot w)) 1| < (A (planeRot w)) 0 := by
    obtain ⟨α, β, hα, hβ, hsum, hwdecomp⟩ := hdecomp w hw
    have hmap : A w = α • A u + β • A v := by
      rw [hwdecomp, map_add, map_smul, map_smul]
    have hcoord₀ : (A w) 0 = α * x₁ + β * x₂ := by
      rw [hmap]
      change (α • A u) 0 + (β • A v) 0 = _
      simp only [PiLp.smul_apply, smul_eq_mul, x₁, x₂]
    have hcoord₁ : (A w) 1 = -(α * y₁ + β * y₂) := by
      rw [hmap]
      change (α • A u) 1 + (β • A v) 1 = _
      simp only [PiLp.smul_apply, smul_eq_mul, y₁, y₂]
      ring
    have hrotation : A (planeRot w) = planeRot (A w) := hcomm w
    have hrotcoord₀ : (A (planeRot w)) 0 = α * y₁ + β * y₂ := by
      rw [hrotation]
      change -(A w) 1 = _
      rw [hcoord₁]
      ring
    have hrotcoord₁ : (A (planeRot w)) 1 = α * x₁ + β * x₂ := by
      rw [hrotation]
      change (A w) 0 = _
      exact hcoord₀
    have hmargins := strict_margin_of_nonnegative_combinations
      hx₁pos hy₁pos hx₂pos hy₂pos hcy₁ hcx₁ hcy₂ hcx₂ hα hβ hsum
    constructor
    · rw [hcoord₀, hcoord₁]
      exact hmargins.1
    · rw [hrotcoord₀, hrotcoord₁, abs_of_nonneg (by positivity)]
      exact hmargins.2
  have hKcone : ∀ w ∈ K, 0 ≤ (A w) 0 ∧ (A w) 1 ≤ 0 := by
    intro w hw
    have hUW := contactSlope_det_nonneg_of_le μ hq hu (hsub hw) (hends w hw).1
    have hWV := contactSlope_det_nonneg_of_le μ hq (hsub hw) hv (hends w hw).2
    exact frame_quadrant_of_between A hd rfl hu0 hu1 hv0 hv1 hUW hWV
  have hJKcone : ∀ w ∈ planeRot '' K, 0 ≤ (A w) 0 ∧ 0 ≤ (A w) 1 := by
    intro z hz
    rcases hz with ⟨w, hw, rfl⟩
    have hwcone := hKcone w hw
    rw [hcomm w]
    change 0 ≤ -(A w) 1 ∧ 0 ≤ (A w) 0
    exact ⟨neg_nonneg.mpr hwcone.2, hwcone.1⟩
  refine ⟨A, hdetA, hKcone, hJKcone, ⟨c, hc, ?_⟩⟩
  intro z hz
  rcases hz with hzK | hzJ
  · exact (hmarginAt z hzK).1
  · rcases hzJ with ⟨w, hw, rfl⟩
    exact (hmarginAt w hw).2

end AhlbergHoffman.A2.PartB.Late
