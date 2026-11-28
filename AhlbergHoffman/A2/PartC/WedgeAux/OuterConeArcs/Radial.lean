/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.OuterConeArcs.Geometry

/-! # Radial segments avoiding the boundary rays -/

@[expose] public section

open Set Filter AhlbergHoffman.Planar
open scoped Topology

namespace AhlbergHoffman.A2.PartC.OuterConeArcs

def raySegments (g : ℕ → ℤ × ℤ) : Set Plane :=
  ⋃ k, segment ℝ (toPlane (g k)) (toPlane (g (k + 1)))

/-- An angular gap for the vertices also excludes distant points of the embedded edges. -/
theorem exists_avoid_raySegments {g : ℕ → ℤ × ℤ}
    (hadj : ∀ k, grid.Adj (g k) (g (k + 1))) {c : Plane} {ε : ℝ} (hε : 0 < ε)
    (hgap : ∀ᶠ k in atTop, unitDir (g k) ∉ Metric.ball c ε) :
    ∃ B : ℝ, ∀ p ∈ raySegments g, B < ‖p‖ → ε / 2 ≤ dist (normalize p) c := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp hgap
  let S := ⋃ k : Fin K, segment ℝ (toPlane (g k)) (toPlane (g (k + 1)))
  have hS : Bornology.IsBounded S := by
    rw [Bornology.isBounded_iUnion]
    intro k
    exact (show IsCompact (segment ℝ (toPlane (g k)) (toPlane (g (k + 1)))) from by
      rw [segment_eq_image']
      exact isCompact_Icc.image (by fun_prop)).isBounded
  obtain ⟨B, hB⟩ := hS.exists_norm_le
  refine ⟨max B (4 / ε + 1), ?_⟩
  intro p hp hfar
  obtain ⟨k, hk⟩ := mem_iUnion.mp hp
  by_cases hkle : k < K
  · have hmem : p ∈ S := mem_iUnion.mpr ⟨⟨k, hkle⟩, hk⟩
    exact False.elim (not_lt_of_ge (hB p hmem) ((le_max_left _ _).trans_lt hfar))
  · have hpn : 0 < ‖p‖ := lt_trans (by positivity : 0 < 4 / ε + 1)
        ((le_max_right _ _).trans_lt hfar)
    have hclose : dist (unitDir (g k)) (normalize p) < ε / 2 := by
      have hh := R418.Trap.norm_unitDir_sub_le (norm_pos_iff.mp hpn)
        (a := toPlane (g k))
      change ‖normalize (toPlane (g k)) - normalize p‖ ≤ _ at hh
      rw [dist_eq_norm]
      apply hh.trans_lt
      have hd : ‖toPlane (g k) - p‖ ≤ 1 := by
        rw [← dist_eq_norm, dist_comm]
        exact dist_le_one_of_mem_adj_segment (hadj k) hk
      have he : 4 / ε < ‖p‖ := by
        have ht := (le_max_right B (4 / ε + 1)).trans_lt hfar
        linarith only [ht]
      have hem : 4 < ‖p‖ * ε := (div_lt_iff₀ hε).mp he
      apply (div_lt_iff₀ hpn).mpr
      nlinarith only [hd, hem]
    by_contra hnot
    have hlt : dist (normalize p) c < ε / 2 := lt_of_not_ge hnot
    have hdist : dist (unitDir (g k)) c < ε :=
      (dist_triangle _ _ _).trans_lt (by linarith only [hclose, hlt])
    exact hK k (Nat.le_of_not_gt hkle) hdist

/-- A segment between bounded perturbations of two points on the same outward radial line
stays distant and has almost the same normalized direction. -/
theorem segment_radial_estimates {v p q : Plane} {m : ℝ}
    (hv : 0 < ‖v‖) (hm : 1 ≤ m) (hp : ‖p - v‖ ≤ 1) (hq : ‖q - m • v‖ ≤ 1)
    {w : Plane} (hw : w ∈ segment ℝ p q) :
    ‖v‖ - 1 ≤ ‖w‖ ∧ dist (normalize w) (normalize v) ≤ 2 / ‖v‖ := by
  rw [segment_eq_image'] at hw
  obtain ⟨t, ht, rfl⟩ := hw
  let s : ℝ := 1 + t * (m - 1)
  have hs : 1 ≤ s := by dsimp [s]; nlinarith only [ht.1, hm]
  have hspos : 0 < s := zero_lt_one.trans_le hs
  have he : p + t • (q - p) - s • v =
      (1 - t) • (p - v) + t • (q - m • v) := by dsimp [s]; module
  have herr : ‖p + t • (q - p) - s • v‖ ≤ 1 := by
    rw [he]
    calc
      ‖(1 - t) • (p - v) + t • (q - m • v)‖ ≤
          ‖(1 - t) • (p - v)‖ + ‖t • (q - m • v)‖ := norm_add_le _ _
      _ = (1 - t) * ‖p - v‖ + t * ‖q - m • v‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
      _ ≤ (1 - t) * 1 + t * 1 := add_le_add
          (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left hq ht.1)
      _ = 1 := by ring
  have hn : ‖s • v‖ = s * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hspos]
  constructor
  · have hh := norm_sub_norm_le (s • v) (p + t • (q - p))
    rw [norm_sub_rev, hn] at hh
    nlinarith only [hh, herr, hs, hv]
  · have hh := R418.Trap.norm_unitDir_sub_le (smul_ne_zero hspos.ne' (norm_pos_iff.mp hv))
      (a := p + t • (q - p))
    change dist (normalize (p + t • (q - p))) (normalize v) ≤ _
    rw [← normalize_pos_smul (p := v) hspos, dist_eq_norm]
    dsimp only [normalize]
    apply hh.trans
    rw [hn]
    apply (div_le_div_iff₀ (mul_pos hspos hv) hv).mpr
    nlinarith only [herr, hs, hv]

end AhlbergHoffman.A2.PartC.OuterConeArcs
