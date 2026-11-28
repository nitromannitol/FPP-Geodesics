/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.Frame.Strict

/-!
# The singleton contact case

A singleton and its quarter-turn image fit strictly inside a common
quadrant frame.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman Set

theorem exists_frame_of_singleton_contact (μ : PlaneNorm)
    {q : Plane →L[ℝ] ℝ}
    {K : Set Plane}
    {u : Plane} (hu : u ∈ contactArc μ q)
    (hK : ∀ w ∈ K, w = u) :
    ∃ A : Plane ≃ₗᵢ[ℝ] Plane, LinearMap.det A.toLinearMap = 1 ∧
      (∀ w ∈ K, 0 ≤ (A w) 0 ∧ (A w) 1 ≤ 0) ∧
      (∀ w ∈ planeRot '' K, 0 ≤ (A w) 0 ∧ 0 ≤ (A w) 1) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ w ∈ K ∪ planeRot '' K,
        c * |(A w) 1| < (A w) 0) := by
  have huSq := plane_norm_sq_coords u
  rw [hu.1] at huSq
  norm_num at huSq
  have hdot : planeDot u u = 1 := by
    dsimp [planeDot]
    nlinarith only [huSq]
  obtain ⟨A, hdetA, hu0, hu1, _, _, hJu0, hJu1, _, _, hcomm, _, hstrict⟩ :=
    frame_of_nonobtuse_unit_pair hu.1 hu.1 (by rw [hdot]; norm_num)
  have hstrict' := hstrict (by rw [hdot]; norm_num)
  obtain ⟨hx, hy, _, _⟩ := hstrict'
  let x := (A u) 0
  let y := -(A u) 1
  have hxpos : 0 < x := hx
  have hypos : 0 < y := neg_pos.mpr hy
  obtain ⟨c, hc, hcy, hcx, _, _⟩ := exists_strict_margin_for_endpoints
    hxpos hypos hxpos hypos
  have hKcone : ∀ w ∈ K, 0 ≤ (A w) 0 ∧ (A w) 1 ≤ 0 := by
    intro w hw
    rw [hK w hw]
    exact ⟨hu0, hu1⟩
  have hJKcone : ∀ w ∈ planeRot '' K, 0 ≤ (A w) 0 ∧ 0 ≤ (A w) 1 := by
    intro z hz
    rcases hz with ⟨w, hw, rfl⟩
    rw [hK w hw, hcomm]
    change 0 ≤ -(A u) 1 ∧ 0 ≤ (A u) 0
    exact ⟨neg_nonneg.mpr hu1, hu0⟩
  refine ⟨A, hdetA, hKcone, hJKcone, ⟨c, hc, ?_⟩⟩
  intro z hz
  rcases hz with hzK | hzJ
  · rw [hK z hzK]
    rw [abs_of_nonpos hu1]
    simpa [x, y] using hcy
  · rcases hzJ with ⟨w, hw, rfl⟩
    rw [hK w hw, hcomm]
    change c * |(A u) 0| < -(A u) 1
    rw [abs_of_nonneg hu0]
    simpa [x, y] using hcx

end AhlbergHoffman.A2.PartB.Late
