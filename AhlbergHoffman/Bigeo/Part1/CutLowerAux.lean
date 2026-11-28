/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.CutCompareAux
public import AhlbergHoffman.Bigeo.Part1.ChartOrderAux
public import AhlbergHoffman.R418.Metric.Box
public import AhlbergHoffman.R418.Sector.Bigeodesic

/-!
# Geometry and deterministic comparison below a horizontal cut
-/

@[expose] public section

open Filter Set
open scoped Topology RealInnerProductSpace

namespace AhlbergHoffman.Bigeo.Part1

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀)

/-- Strict norm deficit on upward unit vectors for a lower chart label. -/
theorem cutLower_unit_gap {ρ : Plane →L[ℝ] ℝ} (hρ : ρ ∈ J.arc) :
    ∃ γ > 0, ∀ v : Plane, 0 ≤ ⟪J.F.e₂, v⟫ →
      γ * ‖v‖ ≤ μ.1 v + ρ v := by
  let S : Set Plane := Metric.sphere 0 1 ∩ {v | 0 ≤ ⟪J.F.e₂, v⟫}
  have hc : IsCompact S := (isCompact_sphere (0 : Plane) 1).inter_right
    (isClosed_le continuous_const (by fun_prop))
  have hne : S.Nonempty := ⟨J.F.e₂, by
    simp only [S, mem_inter_iff, mem_sphere_zero_iff_norm, mem_ofPred_eq]
    exact ⟨J.F.norm_e₂, by rw [real_inner_self_eq_norm_sq]; positivity⟩⟩
  have hcont : Continuous (fun v : Plane => μ.1 v + ρ v) := (Convex.continuous_seminorm μ.1).add ρ.continuous
  obtain ⟨d, hd, hmin⟩ := hc.exists_isMinOn hne hcont.continuousOn
  have hd1 : ‖d‖ = 1 := mem_sphere_zero_iff_norm.1 hd.1
  have hd2 : 0 ≤ ⟪J.F.e₂, d⟫ := hd.2
  have hdom : -ρ d ≤ μ.1 d := by
    have := le_planeNorm_of_unit μ ρ (J.isSupporting_of_mem_arc hρ).choose_spec.2.2 (-d)
    simpa using this
  have hpos : 0 < μ.1 d + ρ d := by
    by_contra hn
    have he : μ.1 (-d) = ρ (-d) := by simp only [map_neg_eq_map, map_neg]; linarith
    have hs := (J.sector_mem hρ ⟨by simpa using hd1, he⟩).1
    rw [inner_neg_right] at hs
    linarith [J.c_pos]
  refine ⟨μ.1 d + ρ d, hpos, fun v hv => ?_⟩
  by_cases hz : v = 0
  · simp [hz]
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hz
  have hunit : ‖‖v‖⁻¹ • v‖ = 1 := by simp [norm_smul, hn.ne']
  have hu : ‖v‖⁻¹ • v ∈ S := by
    refine ⟨mem_sphere_zero_iff_norm.2 hunit, ?_⟩
    change 0 ≤ ⟪J.F.e₂, ‖v‖⁻¹ • v⟫
    rw [inner_smul_right]
    positivity
  have hh := mul_le_mul_of_nonneg_right (hmin hu) hn.le
  simp only [map_smul_eq_mul, map_smul, smul_eq_mul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hn)] at hh
  have he : (‖v‖⁻¹ * μ.1 v + ‖v‖⁻¹ * ρ v) * ‖v‖ = μ.1 v + ρ v := by
    field_simp
  rwa [he] at hh

/-- Lattice adjacency changes the chart height by at most one. -/
theorem cutLower_height_step (u v : ℤ × ℤ) (h : grid.Adj u v) :
    J.x2 u ≤ J.x2 v + 1 := by
  have hh' : Planar.squareLattice.Adj (J.F.R u) (J.F.R v) :=
    (J.F.adj_iff u v).2 (Glue.grid_eq_squareLattice ▸ h)
  rw [Planar.squareLattice_adj_iff] at hh'
  change (J.F.R u).2 ≤ (J.F.R v).2 + 1
  rcases hh' with h | h | h | h <;> omega

/-- A lower endpoint makes its incident edge unchanged by the cut. -/
theorem cutLower_edge_eq (n : ℕ) (U : Config) (Ξ : AuxConfig)
    (u v : ℤ × ℤ) (h : grid.Adj u v) (hv : J.x2 v < -(n : ℤ)) :
    cutW J n U Ξ ⟨s(u, v), h⟩ = U ⟨s(u, v), h⟩ := by
  apply cutW_of_not_mem
  intro he
  have := he v (by simp)
  omega

/-- The last-cut comparison transfers a tail once its starting vertex dominates the cut. -/
theorem cutLower_ray_of_row_bound (n : ℕ) (U : Config) (Ξ : AuxConfig)
    {q : ℕ → ℤ × ℤ} (hq : IsRay U q) {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hB : IsBusemann U q B) (L : ℕ)
    (hlow : ∀ k, L ≤ k → J.x2 (q k) < -(n : ℤ))
    (hrow : ∀ z, J.x2 z = -(n : ℤ) →
      B (q L) z ≤ (passageTime (cutW J n U Ξ) (q L) z : ℝ)) :
    IsRay (cutW J n U Ξ) (fun k => q (L + k)) := by
  obtain ⟨hadj, hgeo⟩ := hq
  have hadj' : ∀ k, grid.Adj (q (L + k)) (q (L + (k + 1))) :=
    fun k => by simpa [Nat.add_assoc] using hadj (L + k)
  apply R418.Trap.isRay_of_sums hadj'
  intro m
  have hcost : (walkCost (cutW J n U Ξ) (raySegment q hadj L m) : ℝ) =
      (walkCost U (raySegment q hadj L m) : ℝ) := by
    rw [R418.Exist.walkCost_raySegment, R418.Exist.walkCost_raySegment]
    apply Finset.sum_congr rfl
    intro k hk
    rw [cutLower_edge_eq J n U Ξ _ _ _ (hlow _ (by omega))]
  have hcal := R418.isBusemann_calibration hB ⟨hadj, hgeo⟩ (show L ≤ L + m by omega)
  have hc : (walkCost (cutW J n U Ξ) (raySegment q hadj L m) : ℝ) = B (q L) (q (L + m)) := by
    rw [hcost, hgeo L m, hcal]
  have hlb : B (q L) (q (L + m)) ≤ (passageTime (cutW J n U Ξ) (q L) (q (L + m)) : ℝ) := by
    have : Nonempty (grid.Walk (q L) (q (L + m))) := ⟨raySegment q hadj L m⟩
    rw [hcal]
    apply NNReal.coe_le_coe.mpr
    apply le_ciInf
    intro p
    apply NNReal.coe_le_coe.mp
    rw [← hcal]
    exact (last_cut_walk_lower U (cutW J n U Ξ) J.x2 (-(n : ℤ))
      (cutLower_height_step J) (cutLower_edge_eq J n U Ξ) B
      (R418.isBusemann_add hB)
      (fun a b => (le_abs_self _).trans (R418.isBusemann_abs_le hB a b)) p hrow
      (hlow _ (by omega)).le)
  have heq : (passageTime (cutW J n U Ξ) (q L) (q (L + m)) : ℝ) =
      (walkCost (cutW J n U Ξ) (raySegment q hadj L m) : ℝ) :=
    le_antisymm (NNReal.coe_le_coe.mpr (Glue.passageTime_le _ _)) (hc.symm ▸ hlb)
  simp only [Nat.add_zero]
  rw [heq, R418.Exist.walkCost_raySegment]
  apply Finset.sum_congr rfl
  intro k hk
  simp [R418.Exist.wt, hadj', Nat.add_assoc]

/-- A deep point in a lower cone is uniformly separated from every cut point. -/
theorem cutLower_separation (n : ℕ) {c : ℝ} (hc : 0 < c) {y z : ℤ × ℤ}
    (hy : ⟪J.F.e₂, toPlane y⟫ ≤ -c * ‖toPlane y‖)
    (hdeep : 2 * (n : ℝ) ≤ c * ‖toPlane y‖) (hz : J.x2 z = -(n : ℤ)) :
    0 ≤ ⟪J.F.e₂, toPlane z - toPlane y⟫ ∧
      ‖toPlane y‖ + ‖toPlane z‖ ≤ (1 + 4 / c) * ‖toPlane z - toPlane y‖ := by
  have hz' : ⟪J.F.e₂, toPlane z⟫ = -(n : ℝ) := by
    rw [← J.F.snd_eq]
    change (J.x2 z : ℝ) = _
    rw [hz]; simp
  have hi : ⟪J.F.e₂, toPlane z - toPlane y⟫ ≤ ‖toPlane z - toPlane y‖ := by
    simpa [J.F.norm_e₂] using real_inner_le_norm J.F.e₂ (toPlane z - toPlane y)
  rw [inner_sub_right, hz'] at hi ⊢
  have hd : c * ‖toPlane y‖ ≤ 2 * ‖toPlane z - toPlane y‖ := by linarith
  have hnorm : ‖toPlane z‖ ≤ ‖toPlane z - toPlane y‖ + ‖toPlane y‖ := by
    simpa [add_comm] using norm_le_insert' (toPlane z) (toPlane y)
  refine ⟨by linarith, ?_⟩
  have hdiv : ‖toPlane y‖ ≤ 2 / c * ‖toPlane z - toPlane y‖ := by
    have hh : ‖toPlane y‖ ≤ (2 * ‖toPlane z - toPlane y‖) / c :=
      (le_div_iff₀ hc).2 (by nlinarith only [hd])
    convert hh using 1
    ring
  have hfour : 4 / c = 2 * (2 / c) := by ring
  rw [hfour]
  nlinarith only [hnorm, hdiv]

/-- Uniform shape and linearity errors give domination on the entire cut. -/
theorem cutLower_row_bound (n : ℕ) {ρ : Plane →L[ℝ] ℝ} {γ c K : ℝ}
    (hc : 0 < c) (hγ : 0 < γ)
    (hgap : ∀ v : Plane, 0 ≤ ⟪J.F.e₂, v⟫ → γ * ‖v‖ ≤ μ.1 v + ρ v)
    (U W : Config) {q : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hB : IsBusemann U q B)
    (hs : ∀ a b : ℤ × ℤ, |(passageTime W a b : ℝ) - μ.1 (toPlane b - toPlane a)| ≤
      (γ / (4 * (1 + 4 / c))) * (‖toPlane a‖ + ‖toPlane b‖) + K)
    (hb : ∀ a, |B 0 a + ρ (toPlane a)| ≤
      (γ / (4 * (1 + 4 / c))) * ‖toPlane a‖ + K)
    {y : ℤ × ℤ} (hy : ⟪J.F.e₂, toPlane y⟫ ≤ -c * ‖toPlane y‖)
    (hdeep : 2 * (n : ℝ) ≤ c * ‖toPlane y‖)
    (hlarge : 6 * K * (1 + 4 / c) ≤ γ * ‖toPlane y‖) :
    ∀ z, J.x2 z = -(n : ℤ) → B y z ≤ (passageTime W y z : ℝ) := by
  intro z hz
  obtain ⟨hu, hdist⟩ := cutLower_separation J n hc hy hdeep hz
  have hg := hgap (toPlane z - toPlane y) hu
  have hs' := (abs_le.1 (hs y z)).1
  have hb1 := (abs_le.1 (hb y)).1
  have hb2 := (abs_le.1 (hb z)).2
  have ha := R418.isBusemann_add hB 0 y z
  rw [map_sub ρ] at hg
  have hC : 0 < 1 + 4 / c := by positivity
  have he : γ / (4 * (1 + 4 / c)) * (4 * (1 + 4 / c)) = γ :=
    div_mul_cancel₀ _ (by positivity)
  have hn := mul_le_mul_of_nonneg_left hdist (show 0 ≤ γ / (1 + 4 / c) by positivity)
  have hcancel : γ / (1 + 4 / c) * ((1 + 4 / c) * ‖toPlane z - toPlane y‖) =
      γ * ‖toPlane z - toPlane y‖ := by field_simp
  rw [hcancel] at hn
  have hbig : 3 * K ≤ γ / (2 * (1 + 4 / c)) * (‖toPlane y‖ + ‖toPlane z‖) := by
    have hlarge' : 3 * K * (2 * (1 + 4 / c)) ≤ γ * ‖toPlane y‖ := by
      nlinarith only [hlarge]
    have hh := (le_div_iff₀ (show 0 < 2 * (1 + 4 / c) by positivity)).2 hlarge'
    have he' : γ * ‖toPlane y‖ / (2 * (1 + 4 / c)) =
        γ / (2 * (1 + 4 / c)) * ‖toPlane y‖ := by ring
    rw [he'] at hh
    have hm := mul_nonneg (show 0 ≤ γ / (2 * (1 + 4 / c)) by positivity) (norm_nonneg (toPlane z))
    linarith only [hh, hm]
  have hratio : γ / (1 + 4 / c) = 4 * (γ / (4 * (1 + 4 / c))) := by
    field_simp
  have hratio' : γ / (2 * (1 + 4 / c)) = 2 * (γ / (4 * (1 + 4 / c))) := by
    field_simp
    ring
  rw [hratio] at hn
  rw [hratio'] at hbig
  linarith only [hg, hs', hb1, hb2, ha, hn, hbig]

/-- A path directed in a lower chart sector eventually lies in a fixed lower cone. -/
theorem cutLower_eventually_sector {ρ : Plane →L[ℝ] ℝ} (hρ : ρ ∈ J.arc)
    {q : ℕ → ℤ × ℤ} (hq : R418.IsDirectedIn (contactArc μ (-ρ)) q) :
    ∀ᶠ k in atTop, ⟪J.F.e₂, toPlane (q k)⟫ ≤ -(J.c / 2) * ‖toPlane (q k)‖ := by
  have hsub : contactArc μ (-ρ) ⊆ {d | ⟪J.F.e₂, d⟫ < -(J.c / 2)} := by
    intro d hd
    have hd' : -d ∈ contactArc μ ρ := by
      refine ⟨by simpa using hd.1, ?_⟩
      simpa only [map_neg_eq_map, map_neg, neg_apply] using hd.2
    have hh := (J.sector_mem hρ hd').1
    simp only [inner_neg_right] at hh
    change ⟪J.F.e₂, d⟫ < -(J.c / 2)
    linarith [J.c_pos]
  have he := hq.2 ((isOpen_lt (by fun_prop) continuous_const).mem_nhdsSet.2 hsub)
  have hn := Shape.tendsto_norm_toPlane_cofinite.comp hq.1
  filter_upwards [he, hn.eventually_gt_atTop 0] with k hk hnorm
  change 0 < ‖toPlane (q k)‖ at hnorm
  change ⟪J.F.e₂, unitDir (q k)⟫ < -(J.c / 2) at hk
  have heq : toPlane (q k) = ‖toPlane (q k)‖ • unitDir (q k) := by
    unfold unitDir
    rw [smul_inv_smul₀ hnorm.ne']
  have hi : ⟪J.F.e₂, toPlane (q k)⟫ =
      ‖toPlane (q k)‖ * ⟪J.F.e₂, unitDir (q k)⟫ := by
    rw [← inner_smul_right, ← heq]
  rw [hi]
  have hh := mul_le_mul_of_nonneg_left (le_of_lt hk) hnorm.le
  nlinarith only [hh]

/-- Deterministic lower transfer using uniform shape estimates in the new environment. -/
theorem cutLower_exists_tail (n : ℕ) (U : Config) (Ξ : AuxConfig)
    {q : ℕ → ℤ × ℤ} (hq : IsRay U q) {ρ : Plane →L[ℝ] ℝ} (hρ : ρ ∈ J.arc)
    (hlin : BusemannLinearTo U q (-ρ))
    (hdir : R418.IsDirectedIn (contactArc μ (-ρ)) q)
    (hshape : ∀ ε > 0, ∃ K, 0 ≤ K ∧ ∀ a b : ℤ × ℤ,
      |(passageTime (cutW J n U Ξ) a b : ℝ) - μ.1 (toPlane b - toPlane a)| ≤
        ε * (‖toPlane a‖ + ‖toPlane b‖) + K) :
    ∃ L : ℕ, IsRay (cutW J n U Ξ) (fun k => q (L + k)) := by
  obtain ⟨γ, hγ, hgap⟩ := cutLower_unit_gap J hρ
  let c := J.c / 2
  have hc : 0 < c := half_pos J.c_pos
  let ε := γ / (4 * (1 + 4 / c))
  have hε : 0 < ε := by positivity
  obtain ⟨Ks, hKs, hs⟩ := hshape ε hε
  obtain ⟨B, hB, hlim⟩ := hlin
  obtain ⟨Kb, hKb, hb⟩ := R418.exists_bound_of_tendsto hlim hε
  let K := Ks + Kb
  have hs' : ∀ a b : ℤ × ℤ,
      |(passageTime (cutW J n U Ξ) a b : ℝ) - μ.1 (toPlane b - toPlane a)| ≤
        ε * (‖toPlane a‖ + ‖toPlane b‖) + K := by
    intro a b
    have := hs a b
    dsimp [K]; linarith only [this, hKb]
  have hb' : ∀ a, |B 0 a + ρ (toPlane a)| ≤ ε * ‖toPlane a‖ + K := by
    intro a
    have hh := hb a
    simp only [neg_apply, sub_neg_eq_add] at hh
    dsimp [K]; linarith only [hh, hKs]
  have hn := Shape.tendsto_norm_toPlane_cofinite.comp hdir.1
  have hev : ∀ᶠ k in atTop,
      ⟪J.F.e₂, toPlane (q k)⟫ ≤ -c * ‖toPlane (q k)‖ ∧
      2 * (n : ℝ) + 1 ≤ c * ‖toPlane (q k)‖ ∧
      6 * K * (1 + 4 / c) ≤ γ * ‖toPlane (q k)‖ := by
    filter_upwards [cutLower_eventually_sector J hρ hdir,
      hn.eventually_ge_atTop ((2 * (n : ℝ) + 1) / c),
      hn.eventually_ge_atTop (6 * K * (1 + 4 / c) / γ)] with k hk h1 h2
    exact ⟨hk, (div_le_iff₀ hc).1 h1 |>.trans_eq (mul_comm _ _),
      (div_le_iff₀ hγ).1 h2 |>.trans_eq (mul_comm _ _)⟩
  obtain ⟨L, hL⟩ := eventually_atTop.1 hev
  refine ⟨L, cutLower_ray_of_row_bound J n U Ξ hq hB L ?_ ?_⟩
  · intro k hk
    obtain ⟨h1, h2, -⟩ := hL k hk
    have he : (J.x2 (q k) : ℝ) = ⟪J.F.e₂, toPlane (q k)⟫ := J.F.snd_eq _
    have hh : (J.x2 (q k) : ℝ) < -(n : ℝ) := by
      rw [he]; linarith [Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast hh
  · obtain ⟨h1, h2, h3⟩ := hL L le_rfl
    exact cutLower_row_bound J n hc hγ hgap U (cutW J n U Ξ) hB hs' hb'
      h1 (by linarith only [h2]) h3

end AhlbergHoffman.Bigeo.Part1
