/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.Grid
public import AhlbergHoffman.Infra.RayGlue
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.Infra.Shape.Theorem
public import AhlbergHoffman.Infra.Shape.Unique
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess

/-!
# Confinement (8.0): the pathwise argument

Source: Part I, Section 8.

On a fixed sample on which the directions of nearly minimizing paths (7.5) hold, a violation of (8.0) would give
vertices `w_n` of geodesics from `a_n` to terminals `z_n → U` with `|w_n - a_n| > ε R_n → ∞`, `|a_n| = O(R_n)`,
`|a_n| = o(|z_n|)`, zero excess (the vertices lie on geodesics) and `(w_n - a_n)_2 ≤ 0`.  A subsequence of terminal
directions tends to one `u ∈ U`; (7.5) with `K = {u}` puts every limiting direction of `w_n - a_n` in the contact of
`Dμ(u)`, which lies in `U`, so has positive second coordinate; this contradicts `(w_n - a_n)_2 ≤ 0`.

* `passExcess_eq_zero_of_mem_support`: the excess of passage through a vertex of a geodesic vanishes;
* `exists_violating`: the failure of (8.0) yields, for each `n`, data of a violation at scale `n`;
* `confinement_of_pathwise`: the pathwise statement of (8.0), given (7.5) on the sample.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal

namespace AhlbergHoffman.Ordinary.ConfinementAux

/-- Passage times add along a geodesic through one of its vertices: the excess of passage there is zero. -/
theorem passExcess_eq_zero_of_mem_support {ω : Config} {a z w : ℤ × ℤ} {p : grid.Walk a z}
    (hp : IsGeodesic ω p) (hw : w ∈ p.support) : passExcess ω w a z = 0 := by
  have h1 : (passageTime ω a w : ℝ) ≤ walkCost ω (p.takeUntil w hw) := by
    exact_mod_cast Glue.passageTime_le ω (p.takeUntil w hw)
  have h2 : (passageTime ω w z : ℝ) ≤ walkCost ω (p.dropUntil w hw) := by
    exact_mod_cast Glue.passageTime_le ω (p.dropUntil w hw)
  have h3 : walkCost ω p = walkCost ω (p.takeUntil w hw) + walkCost ω (p.dropUntil w hw) := by
    conv_lhs => rw [← p.take_spec hw]
    rw [Glue.walkCost_append]
  have h5 : (walkCost ω p : ℝ) = walkCost ω (p.takeUntil w hw) + walkCost ω (p.dropUntil w hw) := by
    exact_mod_cast h3
  have h4 : (passageTime ω a z : ℝ) = walkCost ω p := by exact_mod_cast hp.symm
  have h0 := passExcess_nonneg ω w a z
  unfold passExcess at h0 ⊢
  linarith

/-- The normalized point of a nonzero lattice point is a unit vector. -/
theorem norm_unitDir_eq_one {z : ℤ × ℤ} (hz : z ≠ 0) : ‖unitDir z‖ = 1 := by
  have h := norm_ne_zero_iff.2 (Shape.toPlane_ne_zero hz)
  rw [unitDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]

/-- The second coordinate of the normalized point of a lattice point of nonpositive height is nonpositive. -/
theorem unitDir_apply_one_nonpos {y : ℤ × ℤ} (hy : y.2 ≤ 0) : unitDir y 1 ≤ 0 := by
  have h : unitDir y 1 = ‖toPlane y‖⁻¹ * (y.2 : ℝ) := by
    rw [unitDir, PiLp.smul_apply, smul_eq_mul, Shape.toPlane_apply_one]
  rw [h]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (norm_nonneg _)) (Int.cast_nonpos.2 hy)

/-- An escaping sequence whose normalized points converge to a point `u` of `K` tends to `K`. -/
theorem tendsto_toContact_of_tendsto_unitDir {K : Set Plane} {u : Plane} (hu : u ∈ K) {z : ℕ → ℤ × ℤ}
    (hesc : Tendsto (fun k => ‖toPlane (z k)‖) atTop atTop)
    (hdir : Tendsto (fun k => unitDir (z k)) atTop (𝓝 u)) : Tendsto z atTop (toContact K) := by
  have hcof : Tendsto z atTop cofinite := by
    refine le_cofinite_iff_compl_singleton_mem.2 fun x => ?_
    rw [mem_map]
    filter_upwards [hesc.eventually_gt_atTop ‖toPlane x‖] with n hn
    rintro (h : z n = x)
    rw [h] at hn
    exact lt_irrefl _ hn
  exact tendsto_inf.2 ⟨hcof, tendsto_comap_iff.2 (hdir.mono_right (nhds_le_nhdsSet hu))⟩

/-- Terminals tending to `U` are eventually of norm at least `c`. -/
theorem eventually_le_norm (U : Set Plane) (c : ℝ) :
    ∀ᶠ z in toContact U, c ≤ ‖toPlane z‖ :=
  mem_inf_of_left (Shape.tendsto_norm_toPlane_cofinite.eventually (eventually_ge_atTop c))

/-- Terminals tending to `U` are eventually within `δ` of `U` in direction. -/
theorem eventually_infDist_lt (U : Set Plane) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ z in toContact U, Metric.infDist (unitDir z) U < δ := by
  have hopen : IsOpen {v : Plane | Metric.infDist v U < δ} :=
    isOpen_lt (Metric.continuous_infDist_pt U) continuous_const
  have hsub : U ⊆ {v : Plane | Metric.infDist v U < δ} := fun v hv => by
    simpa [Metric.infDist_zero_of_mem hv] using hδ
  exact mem_inf_of_right (preimage_mem_comap (hopen.mem_nhdsSet.2 hsub))

/-- The failure of (8.0) yields, at every scale `n`, a site `a` with `|a| ≤ A R`, a terminal `z` far beyond `a`
and almost in the direction of `U`, and a vertex `w` of a geodesic from `a` to `z` on or below the row of `a` and
farther than `ε R` from `a`. -/
theorem exists_violating {ω : Config} {U : Set Plane} {A ε : ℝ}
    (hbad : ¬ ∀ᶠ R : ℝ in atTop, ∀ a : ℤ × ℤ, ‖toPlane a‖ ≤ A * R →
      ∀ᶠ z in toContact U, ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω p →
        ∀ w ∈ p.support, w.2 ≤ a.2 → ‖toPlane (w - a)‖ ≤ ε * R) (n : ℕ) :
    ∃ (R : ℝ) (a z w : ℤ × ℤ) (p : grid.Walk a z), (n : ℝ) + 1 ≤ R ∧ ‖toPlane a‖ ≤ A * R ∧
      ((n : ℝ) + 1) * ‖toPlane a‖ ≤ ‖toPlane z‖ ∧ (n : ℝ) + 1 ≤ ‖toPlane z‖ ∧
      Metric.infDist (unitDir z) U < 1 / ((n : ℝ) + 1) ∧ IsGeodesic ω p ∧ w ∈ p.support ∧
      w.2 ≤ a.2 ∧ ε * R < ‖toPlane (w - a)‖ := by
  rw [Filter.not_eventually] at hbad
  obtain ⟨R, hR, hRn⟩ := (hbad.and_eventually (eventually_ge_atTop ((n : ℝ) + 1))).exists
  obtain ⟨a, ha⟩ := not_forall.1 hR
  obtain ⟨ha1, ha2⟩ := Classical.not_imp.1 ha
  rw [Filter.not_eventually] at ha2
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hev : ∀ᶠ z in toContact U, ((n : ℝ) + 1) * ‖toPlane a‖ ≤ ‖toPlane z‖ ∧
      (n : ℝ) + 1 ≤ ‖toPlane z‖ ∧ Metric.infDist (unitDir z) U < 1 / ((n : ℝ) + 1) :=
    (eventually_le_norm U _).and ((eventually_le_norm U _).and (eventually_infDist_lt U (by positivity)))
  obtain ⟨z, hz1, hz2⟩ := (ha2.and_eventually hev).exists
  push Not at hz1
  obtain ⟨p, -, hpg, w, hw, hw2, hlt⟩ := hz1
  exact ⟨R, a, z, w, p, hRn, ha1, hz2.1, hz2.2.1, hz2.2.2, hpg, hw, hw2, hlt⟩

/-- **Confinement (8.0), pathwise.**  On a sample satisfying the directions of nearly minimizing paths (7.5), with
`μ` differentiable away from the origin, the confinement of simple minimizers holds for every compact `U` of unit
vectors in the open upper half-plane that contains the contact of the derivative at each of its points. -/
theorem confinement_of_pathwise (μ : PlaneNorm) (ω : Config)
    (hdiff : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ μ.1 x)
    (h75 : ∀ (K : Set Plane) (f : Plane →L[ℝ] ℝ), IsCompact K →
      (∀ u ∈ K, ‖u‖ = 1 ∧ HasFDerivAt (⇑μ.1) f u) →
      ∀ x w z : ℕ → ℤ × ℤ,
        Tendsto (fun n => ‖toPlane (w n - x n)‖) atTop atTop →
        (∃ C : ℝ, ∀ n, ‖toPlane (x n)‖ ≤ C * ‖toPlane (w n - x n)‖) →
        Tendsto (fun n => ‖toPlane (x n)‖ / ‖toPlane (z n)‖) atTop (𝓝 0) →
        Tendsto z atTop (toContact K) →
        Tendsto (fun n => passExcess ω (w n) (x n) (z n) / ‖toPlane (w n - x n)‖) atTop (𝓝 0) →
        ∀ v : Plane, MapClusterPt v atTop (fun n => unitDir (w n - x n)) → v ∈ contactArc μ f)
    (U : Set Plane) (hUc : IsCompact U) (hU1 : ∀ u ∈ U, ‖u‖ = 1 ∧ 0 < u 1)
    (hUcl : ∀ u ∈ U, ∀ f : Plane →L[ℝ] ℝ, HasFDerivAt (⇑μ.1) f u → contactArc μ f ⊆ U)
    (A ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ a : ℤ × ℤ, ‖toPlane a‖ ≤ A * R →
      ∀ᶠ z in toContact U, ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω p →
        ∀ w ∈ p.support, w.2 ≤ a.2 → ‖toPlane (w - a)‖ ≤ ε * R := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · refine Eventually.of_forall fun R a _ => ?_
    have h : toContact (∅ : Set Plane) = ⊥ := by simp [toContact]
    rw [h]
    exact eventually_bot
  by_contra hbad
  choose R a z w p hRn haR hza hzn hzd hpg hw hw2 hlt using exists_violating hbad
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hR1 : ∀ n, 1 ≤ R n := fun n => by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith [hRn n]
  -- the nearest points of `U` to the normalized terminals
  have hex : ∀ n : ℕ, ∃ y ∈ U, dist (unitDir (z n)) y < 1 / ((n : ℝ) + 1) := fun n =>
    (Metric.infDist_lt_iff hne).1 (hzd n)
  choose y hyU hyd using hex
  obtain ⟨u, huU, φ, hφ, hlim⟩ := hUc.tendsto_subseq hyU
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hdir : Tendsto (fun k => unitDir (z (φ k))) atTop (𝓝 u) := by
    refine hlim.congr_dist ?_
    refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφt)
    simp only [Function.comp_apply]
    rw [dist_comm]
    exact (hyd (φ k)).le
  have hesc : Tendsto (fun k => ‖toPlane (z (φ k))‖) atTop atTop :=
    tendsto_atTop_mono (fun k => hzn (φ k)) (hnat.comp hφt)
  have hu1 : ‖u‖ = 1 := (hU1 u huU).1
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu1
  have hfu : HasFDerivAt (⇑μ.1) (fderiv ℝ μ.1 u) u := (hdiff u hu0).hasFDerivAt
  -- the displacement is large
  have hdpos : ∀ n, 0 < ‖toPlane (w n - a n)‖ := fun n =>
    lt_of_le_of_lt (mul_nonneg hε.le (by linarith [hR1 n])) (hlt n)
  have hlarge : Tendsto (fun k => ‖toPlane (w (φ k) - a (φ k))‖) atTop atTop := by
    have h1 : Tendsto (fun k => ε * ((φ k : ℝ) + 1)) atTop atTop :=
      Tendsto.const_mul_atTop hε (hnat.comp hφt)
    refine tendsto_atTop_mono (fun k => ?_) h1
    have := hRn (φ k)
    nlinarith [hlt (φ k)]
  have hC : ∃ C : ℝ, ∀ k, ‖toPlane (a (φ k))‖ ≤ C * ‖toPlane (w (φ k) - a (φ k))‖ := by
    refine ⟨|A| / ε, fun k => ?_⟩
    have h1 : ‖toPlane (a (φ k))‖ ≤ |A| * R (φ k) :=
      (haR (φ k)).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith [hR1 (φ k)]))
    have h2 : R (φ k) ≤ ‖toPlane (w (φ k) - a (φ k))‖ / ε := by
      rw [le_div_iff₀ hε]
      linarith [hlt (φ k)]
    calc ‖toPlane (a (φ k))‖ ≤ |A| * R (φ k) := h1
      _ ≤ |A| * (‖toPlane (w (φ k) - a (φ k))‖ / ε) := mul_le_mul_of_nonneg_left h2 (abs_nonneg A)
      _ = |A| / ε * ‖toPlane (w (φ k) - a (φ k))‖ := by ring
  have hratio : Tendsto (fun k => ‖toPlane (a (φ k))‖ / ‖toPlane (z (φ k))‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => div_nonneg (norm_nonneg _) (norm_nonneg _)) (fun k => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφt)
    have hzpos : 0 < ‖toPlane (z (φ k))‖ := by
      have : (0 : ℝ) ≤ φ k := (φ k).cast_nonneg
      linarith [hzn (φ k)]
    have hm : (0 : ℝ) < (φ k : ℝ) + 1 := by positivity
    simp only [Function.comp_apply]
    rw [div_le_div_iff₀ hzpos hm]
    linarith [hza (φ k)]
  have hexc : Tendsto (fun k => passExcess ω (w (φ k)) (a (φ k)) (z (φ k)) /
      ‖toPlane (w (φ k) - a (φ k))‖) atTop (𝓝 0) := by
    have h : (fun k => passExcess ω (w (φ k)) (a (φ k)) (z (φ k)) / ‖toPlane (w (φ k) - a (φ k))‖) =
        fun _ => 0 := funext fun k => by
      rw [passExcess_eq_zero_of_mem_support (hpg (φ k)) (hw (φ k)), zero_div]
    rw [h]
    exact tendsto_const_nhds
  -- a limiting direction of the displacements
  have hunit : ∀ k, unitDir (w (φ k) - a (φ k)) ∈ Metric.sphere (0 : Plane) 1 := fun k => by
    rw [mem_sphere_zero_iff_norm]
    refine norm_unitDir_eq_one fun h0 => ?_
    have := hdpos (φ k)
    rw [h0, Shape.toPlane_zero, norm_zero] at this
    exact lt_irrefl _ this
  obtain ⟨v, -, hv⟩ := (isCompact_sphere (0 : Plane) 1).exists_mapClusterPt
    (f := atTop) (u := fun k => unitDir (w (φ k) - a (φ k)))
    (tendsto_principal.2 (Eventually.of_forall hunit))
  have hvarc := h75 {u} (fderiv ℝ μ.1 u) isCompact_singleton
    (fun u' hu' => by rw [mem_singleton_iff.1 hu']; exact ⟨hu1, hfu⟩)
    (fun k => a (φ k)) (fun k => w (φ k)) (fun k => z (φ k)) hlarge hC hratio
    (tendsto_toContact_of_tendsto_unitDir (mem_singleton u) hesc hdir) hexc v hv
  have hvU : v ∈ U := hUcl u huU _ hfu hvarc
  have hpos := (hU1 v hvU).2
  have hclosed : IsClosed {y : Plane | y 1 ≤ 0} :=
    isClosed_le (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const
  have hnonpos : v 1 ≤ 0 :=
    hclosed.mem_of_mapClusterPt hv (Eventually.of_forall fun k =>
      unitDir_apply_one_nonpos (by rw [Prod.snd_sub]; exact sub_nonpos.2 (hw2 (φ k))))
  exact absurd hpos (not_lt.2 hnonpos)

end AhlbergHoffman.Ordinary.ConfinementAux
