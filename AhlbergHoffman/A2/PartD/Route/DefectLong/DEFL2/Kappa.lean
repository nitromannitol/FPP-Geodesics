/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL2.Visits

/-!
# The boundary direction is strictly separated from the slope

If a ray is linear to `r` then `r ≤ μ`; and when the normal `n` is positive on the contact arc, `μ(sτ) - r(sτ) ≥ κ|s|`
for the tangent `τ = (-n₂, n₁)` of the boundary line.
-/

@[expose] public section

open Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartD

theorem defl2_toPlane_smul (k : ℤ) (w : ℤ × ℤ) : toPlane (k • w) = (k : ℝ) • toPlane w := by
  ext i; fin_cases i <;> simp [toPlane]

theorem defl2_toPlane_neg (w : ℤ × ℤ) : toPlane (-w) = -toPlane w := by
  ext i; fin_cases i <;> simp [toPlane]

theorem defl2_r_le_mu {ω : Config} {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ} {g : ℕ → ℤ × ℤ}
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω g B)
    (hlin : Tendsto (fun y : ℤ × ℤ => |B 0 y - r (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    (hsh : Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖)
      cofinite (𝓝 0)) (w : ℤ × ℤ) : r (toPlane w) ≤ μ.1 (toPlane w) := by
  by_contra hcon
  push Not at hcon
  set θ : ℝ := r (toPlane w) - μ.1 (toPlane w) with hθ
  have hθ0 : 0 < θ := by linarith
  set m : ℝ := ‖toPlane w‖ with hm
  have hm0 : 0 ≤ m := norm_nonneg _
  set δ : ℝ := θ / (4 * (m + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδm : δ * m ≤ θ / 4 := by
    rw [hδ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨C1, -, hC1⟩ := defl2_cofinite_bound hlin hδ0
  obtain ⟨C2, -, hC2⟩ := defl2_cofinite_bound hsh hδ0
  set k : ℕ := ⌈(4 * (C1 + C2)) / θ⌉₊ + 1 with hk
  have hkθ : 4 * (C1 + C2) / θ < k := by
    have := Nat.le_ceil (4 * (C1 + C2) / θ)
    rw [hk]; push_cast; linarith
  set y : ℤ × ℤ := (k : ℤ) • w with hy
  have hty : toPlane y = (k : ℝ) • toPlane w := by
    rw [hy, defl2_toPlane_smul]; simp
  have hny : ‖toPlane y‖ = k * m := by
    rw [hty, norm_smul]; simp [hm]
  have h1 := hC1 y
  have h2 := hC2 y
  rw [abs_le] at h1 h2
  have h3 : B 0 y ≤ passageTime ω 0 y := by
    refine le_of_tendsto (hB 0 y) (Eventually.of_forall fun j => ?_)
    have := Shape.passageTime_triangle ω 0 y (g j)
    have : (passageTime ω 0 (g j) : ℝ) ≤ passageTime ω 0 y + passageTime ω y (g j) := by
      exact_mod_cast this
    linarith
  have hry : r (toPlane y) = k * r (toPlane w) := by rw [hty, map_smul]; simp
  have hmy : μ.1 (toPlane y) = k * μ.1 (toPlane w) := by
    rw [hty, map_smul_eq_mul]; simp
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hδk : δ * (k * m) ≤ k * (θ / 4) := by nlinarith
  have : (k : ℝ) * θ ≤ 2 * (C1 + C2) + (k * θ) / 2 := by
    rw [hny] at h1 h2
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hkpos : 4 * (C1 + C2) < k * θ := by
    rwa [div_lt_iff₀ hθ0] at hkθ
  linarith

theorem defl2_strict_lt_of_orth {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ} {n : ℤ × ℤ}
    (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1)
    {v : Plane} (hv : v ≠ 0) (hdot : (n.1 : ℝ) * v 0 + (n.2 : ℝ) * v 1 = 0)
    (hle : r v ≤ μ.1 v) : r v < μ.1 v := by
  refine lt_of_le_of_ne hle fun heq => ?_
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hmem : ‖v‖⁻¹ • v ∈ contactArc μ r := by
    refine ⟨?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    · rw [map_smul_eq_mul, map_smul, heq]; simp
  have := hpos _ hmem
  simp only [PiLp.smul_apply, smul_eq_mul] at this
  nlinarith [inv_pos.2 hn]

theorem defl2_kappa {ω : Config} {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ} {g : ℕ → ℤ × ℤ}
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω g B)
    (hlin : Tendsto (fun y : ℤ × ℤ => |B 0 y - r (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    (hsh : Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖)
      cofinite (𝓝 0)) {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n)
    (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ s : ℤ, κ * |(s : ℝ)| ≤
      μ.1 (toPlane (s • tangent n)) - r (toPlane (s • tangent n)) := by
  set u : Plane := toPlane (tangent n) with hu
  have hu0 : u ≠ 0 := by
    intro h0
    have a := congrArg (fun v : Plane => v 0) h0
    have b := congrArg (fun v : Plane => v 1) h0
    simp [hu, toPlane, tangent] at a b
    exact hn.1 (Prod.ext b a)
  have hdot : (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1 = 0 := by simp [hu, toPlane, tangent]; ring
  have h1 : r u < μ.1 u :=
    defl2_strict_lt_of_orth hpos hu0 hdot (defl2_r_le_mu hB hlin hsh _)
  have h2 : r (-u) < μ.1 (-u) := by
    refine defl2_strict_lt_of_orth hpos (neg_ne_zero.2 hu0)
      (by simp only [PiLp.neg_apply, mul_neg]; linarith) ?_
    have := defl2_r_le_mu hB hlin hsh (-tangent n)
    rwa [defl2_toPlane_neg] at this
  rw [map_neg, map_neg_eq_map μ.1] at h2
  refine ⟨min (μ.1 u - r u) (μ.1 u + r u), lt_min (by linarith) (by linarith), fun s => ?_⟩
  rw [defl2_toPlane_smul, map_smul_eq_mul, map_smul]
  simp only [smul_eq_mul, Real.norm_eq_abs, ← hu]
  rcases le_total 0 (s : ℝ) with hs | hs
  · rw [abs_of_nonneg hs]
    nlinarith [min_le_left (μ.1 u - r u) (μ.1 u + r u)]
  · rw [abs_of_nonpos hs]
    nlinarith [min_le_right (μ.1 u - r u) (μ.1 u + r u)]

end AhlbergHoffman.A2.PartD
