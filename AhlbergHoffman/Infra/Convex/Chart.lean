/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Convex.Smooth

/-!
# Contact arcs in a half-plane chart

Fix an orthonormal frame `e₁, e₂` of the plane and the open half-plane `H = {⟪e₁, u⟫ > 0}`. A
direction `u ∈ H` has the slope `⟪e₂, u⟫ / ⟪e₁, u⟫`. Supporting functionals touching `H` are
ordered by their value on `e₂`.

* `le_and_eq_of_chartSlope_lt`, `lt_of_chartSlope_lt`: the order of contact points in `H` is the order of
  the supporting functionals (the cyclic order of the geometry lemma of `R418`, read in a chart).
* `chartSlope_lt_iff`: if `μ` is differentiable off `0`, the two orders agree exactly.
* `eventually_dist_lt_of_tendsto_from_above`: if supporting functionals `ρn → ρ` approach `ρ`
  from above (`ρ e₂ < ρn n e₂`) and the contact arc of `ρ` lies in `H`, their contact arcs
  converge uniformly to the upper endpoint of the contact arc of `ρ`.
* `exists_seq_from_above`, `exists_seq_from_below`: if `μ` is differentiable off `0`, such
  sequences exist on either side, with contact arcs in `H` strictly beyond the corresponding
  endpoint.
-/

public section

open Set Filter Topology Metric

namespace AhlbergHoffman.Convex

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {μ : Seminorm ℝ ℝ²} {ρ σ : ℝ² →L[ℝ] ℝ} {e₁ e₂ : ℝ²}

/-! ### Frames -/

theorem frame_norm_fst (he : Orthonormal ℝ ![e₁, e₂]) : ‖e₁‖ = 1 := by
  simpa using he.1 0

theorem frame_norm_snd (he : Orthonormal ℝ ![e₁, e₂]) : ‖e₂‖ = 1 := by
  simpa using he.1 1

theorem frame_inner (he : Orthonormal ℝ ![e₁, e₂]) : inner ℝ e₁ e₂ = 0 := by
  simpa using he.2 (show (0 : Fin 2) ≠ 1 by decide)

theorem frame_expand (he : Orthonormal ℝ ![e₁, e₂]) (x : ℝ²) :
    x = inner ℝ e₁ x • e₁ + inner ℝ e₂ x • e₂ := by
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range ![e₁, e₂]) := by
    rw [top_le_iff]
    exact he.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)
  have h := (OrthonormalBasis.mk he hsp).sum_repr' x
  simp only [OrthonormalBasis.coe_mk, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  exact h.symm

theorem frame_apply (he : Orthonormal ℝ ![e₁, e₂]) (τ : ℝ² →L[ℝ] ℝ) (x : ℝ²) :
    τ x = inner ℝ e₁ x * τ e₁ + inner ℝ e₂ x * τ e₂ := by
  conv_lhs => rw [frame_expand he x]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem frame_neg (he : Orthonormal ℝ ![e₁, e₂]) : Orthonormal ℝ ![e₁, -e₂] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [frame_norm_fst he, frame_norm_snd he, frame_inner he, real_inner_comm e₁ e₂]

/-- The slope of a direction in the chart of the frame `e₁, e₂`. -/
noncomputable def chartSlope (e₁ e₂ u : ℝ²) : ℝ := inner ℝ e₂ u / inner ℝ e₁ u

theorem chartSlope_neg (e₁ e₂ u : ℝ²) : chartSlope e₁ (-e₂) u = -chartSlope e₁ e₂ u := by
  simp [chartSlope, inner_neg_left, neg_div]

/-- Unit vectors of `H` with the same slope are equal. -/
theorem eq_of_chartSlope_eq (he : Orthonormal ℝ ![e₁, e₂]) {u v : ℝ²} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (hu₁ : 0 < inner ℝ e₁ u) (hv₁ : 0 < inner ℝ e₁ v)
    (h : chartSlope e₁ e₂ u = chartSlope e₁ e₂ v) : u = v := by
  set m := chartSlope e₁ e₂ u with hm
  have hu' : u = inner ℝ e₁ u • (e₁ + m • e₂) := by
    conv_lhs => rw [frame_expand he u]
    rw [hm, chartSlope, smul_add, smul_smul, mul_div_cancel₀ _ hu₁.ne']
  have hv' : v = inner ℝ e₁ v • (e₁ + m • e₂) := by
    conv_lhs => rw [frame_expand he v]
    rw [h, chartSlope, smul_add, smul_smul, mul_div_cancel₀ _ hv₁.ne']
  have hn : inner ℝ e₁ u = inner ℝ e₁ v := by
    have h1 := congrArg norm hu'
    have h2 := congrArg norm hv'
    rw [norm_smul, Real.norm_of_nonneg hu₁.le, hu] at h1
    rw [norm_smul, Real.norm_of_nonneg hv₁.le, hv] at h2
    have hw : 0 < ‖e₁ + m • e₂‖ := by
      by_contra hw
      push Not at hw
      have := norm_nonneg (e₁ + m • e₂)
      nlinarith
    have : inner ℝ e₁ u * ‖e₁ + m • e₂‖ = inner ℝ e₁ v * ‖e₁ + m • e₂‖ := by linarith
    exact mul_right_cancel₀ hw.ne' this
  rw [hu', hv', hn]

/-! ### The order of contact points -/

/-- **Monotonicity.** If `ρ, σ ≤ μ` touch `μ` at `u, v ∈ H` and the slope of `u` is less than
the slope of `v`, then `ρ e₂ ≤ σ e₂`; equality forces `ρ = σ`. -/
theorem le_and_eq_of_chartSlope_lt (he : Orthonormal ℝ ![e₁, e₂]) (hρ : ∀ q, ρ q ≤ μ q)
    (hσ : ∀ q, σ q ≤ μ q) {u v : ℝ²} (hu : μ u = ρ u) (hv : μ v = σ v)
    (hu₁ : 0 < inner ℝ e₁ u) (hv₁ : 0 < inner ℝ e₁ v)
    (hlt : chartSlope e₁ e₂ u < chartSlope e₁ e₂ v) :
    ρ e₂ ≤ σ e₂ ∧ (ρ e₂ = σ e₂ → ρ = σ) := by
  have h1 : σ u ≤ ρ u := hu ▸ hσ u
  have h2 : ρ v ≤ σ v := hv ▸ hρ v
  rw [frame_apply he σ u, frame_apply he ρ u] at h1
  rw [frame_apply he ρ v, frame_apply he σ v] at h2
  rw [chartSlope, chartSlope, div_lt_div_iff₀ hu₁ hv₁] at hlt
  set A := inner ℝ e₁ u
  set B := inner ℝ e₂ u
  set C := inner ℝ e₁ v
  set D := inner ℝ e₂ v
  have key : 0 ≤ (A * D - B * C) * (σ e₂ - ρ e₂) := by nlinarith
  have hpos : 0 < A * D - B * C := by linarith
  have hle : ρ e₂ ≤ σ e₂ := by
    have := nonneg_of_mul_nonneg_right key hpos
    linarith
  refine ⟨hle, fun heq ↦ ?_⟩
  have he1 : ρ e₁ = σ e₁ := by
    rw [heq] at h1 h2
    have h3 : A * σ e₁ ≤ A * ρ e₁ := by linarith
    have h4 : C * ρ e₁ ≤ C * σ e₁ := by linarith
    exact le_antisymm (le_of_mul_le_mul_left h4 hv₁) (le_of_mul_le_mul_left h3 hu₁)
  ext x
  rw [frame_apply he ρ x, frame_apply he σ x, he1, heq]

/-- Strict monotonicity for distinct functionals. -/
theorem lt_of_chartSlope_lt (he : Orthonormal ℝ ![e₁, e₂]) (hρ : ∀ q, ρ q ≤ μ q)
    (hσ : ∀ q, σ q ≤ μ q) (hne : ρ ≠ σ) {u v : ℝ²} (hu : μ u = ρ u) (hv : μ v = σ v)
    (hu₁ : 0 < inner ℝ e₁ u) (hv₁ : 0 < inner ℝ e₁ v)
    (hlt : chartSlope e₁ e₂ u < chartSlope e₁ e₂ v) : ρ e₂ < σ e₂ := by
  obtain ⟨hle, heq⟩ := le_and_eq_of_chartSlope_lt he hρ hσ hu hv hu₁ hv₁ hlt
  exact lt_of_le_of_ne hle fun h ↦ hne (heq h)

/-- **The order of contact arcs in a chart.** If `μ` is differentiable off `0`, contact points in
`H` of distinct supporting functionals are ordered exactly as the functionals' values on `e₂`. -/
theorem chartSlope_lt_iff (hμ : ∀ x, μ x = 0 → x = 0)
    (hd : ∀ x, x ≠ 0 → DifferentiableAt ℝ μ x) (he : Orthonormal ℝ ![e₁, e₂])
    (hρ : IsSupporting μ ρ) (hσ : IsSupporting μ σ) (hne : ρ ≠ σ) {u v : ℝ²}
    (hu : u ∈ contactArc μ ρ) (hv : v ∈ contactArc μ σ) (hu₁ : 0 < inner ℝ e₁ u)
    (hv₁ : 0 < inner ℝ e₁ v) :
    chartSlope e₁ e₂ u < chartSlope e₁ e₂ v ↔ ρ e₂ < σ e₂ := by
  constructor
  · exact lt_of_chartSlope_lt he (hρ.le hμ) (hσ.le hμ) hne hu.2 hv.2 hu₁ hv₁
  · intro h
    rcases lt_trichotomy (chartSlope e₁ e₂ u) (chartSlope e₁ e₂ v) with hlt | heq | hgt
    · exact hlt
    · have huv := eq_of_chartSlope_eq he hu.1 hv.1 hu₁ hv₁ heq
      rw [huv] at hu
      exact absurd hv (Set.disjoint_left.1 (disjoint_contactArc hμ hd hρ hσ hne) hu)
    · have := lt_of_chartSlope_lt he (hσ.le hμ) (hρ.le hμ) (Ne.symm hne) hv.2 hu.2 hv₁ hu₁ hgt
      linarith

/-! ### Approach from one side -/

theorem continuousOn_chartSlope (e₁ e₂ : ℝ²) :
    ContinuousOn (chartSlope e₁ e₂) {u | 0 < inner ℝ e₁ u} :=
  ((continuous_const.inner continuous_id).continuousOn).div
    ((continuous_const.inner continuous_id).continuousOn) fun _ hu ↦ (ne_of_gt hu)

/-- **Contact arcs approaching from above converge to the upper endpoint.** -/
theorem eventually_dist_lt_of_tendsto_from_above (hμ : ∀ x, μ x = 0 → x = 0)
    (he : Orthonormal ℝ ![e₁, e₂]) (hρ : IsSupporting μ ρ)
    (hH : ∀ u ∈ contactArc μ ρ, 0 < inner ℝ e₁ u) {up : ℝ²} (hup : up ∈ contactArc μ ρ)
    (hmax : ∀ u ∈ contactArc μ ρ, chartSlope e₁ e₂ u ≤ chartSlope e₁ e₂ up)
    {ρn : ℕ → ℝ² →L[ℝ] ℝ} (hρn : ∀ n, IsSupporting μ (ρn n)) (hlim : Tendsto ρn atTop (𝓝 ρ))
    (habove : ∀ n, ρ e₂ < ρn n e₂) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w ∈ contactArc μ (ρn n), dist w up < ε := by
  by_contra h
  rw [not_eventually] at h
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop h
  have hP' : ∀ k, ∃ w ∈ contactArc μ (ρn (φ k)), ε ≤ dist w up := by
    intro k
    have := hP k
    push Not at this
    exact this
  choose w hw hwd using hP'
  have hws : ∀ k, w k ∈ sphere (0 : ℝ²) 1 := fun k ↦ by simpa using (hw k).1
  obtain ⟨w', hw's, ψ, hψ, hconv⟩ := (isCompact_sphere (0 : ℝ²) 1).tendsto_subseq hws
  have hw'mem : w' ∈ contactArc μ ρ := by
    refine ⟨by simpa using hw's, ?_⟩
    have h1 : Tendsto (fun k ↦ μ (w (ψ k))) atTop (𝓝 (μ w')) :=
      ((continuous_seminorm μ).tendsto w').comp hconv
    have h2 : Tendsto (fun k ↦ ρn (φ (ψ k)) (w (ψ k))) atTop (𝓝 (ρ w')) :=
      tendsto_apply_apply (hlim.comp (hφ.comp hψ).tendsto_atTop) hconv
    exact tendsto_nhds_unique h1 (h2.congr fun k ↦ ((hw (ψ k)).2).symm)
  have hw'1 := hH w' hw'mem
  have hev : ∀ᶠ k in atTop, 0 < inner ℝ e₁ (w (ψ k)) :=
    ((continuous_const.inner continuous_id).tendsto w' |>.comp hconv).eventually
      (lt_mem_nhds hw'1)
  have hslope : ∀ᶠ k in atTop, chartSlope e₁ e₂ up ≤ chartSlope e₁ e₂ (w (ψ k)) := by
    filter_upwards [hev] with k hk
    by_contra hlt
    push Not at hlt
    have := (le_and_eq_of_chartSlope_lt he ((hρn _).le hμ) (hρ.le hμ) (hw (ψ k)).2 hup.2 hk
      (hH up hup) hlt).1
    exact absurd (habove (φ (ψ k))) (not_lt.2 this)
  have hlimslope : Tendsto (fun k ↦ chartSlope e₁ e₂ (w (ψ k))) atTop
      (𝓝 (chartSlope e₁ e₂ w')) :=
    ((continuousOn_chartSlope e₁ e₂).continuousAt
      (isOpen_lt continuous_const (continuous_const.inner continuous_id) |>.mem_nhds hw'1)
      |>.tendsto).comp hconv
  have hge : chartSlope e₁ e₂ up ≤ chartSlope e₁ e₂ w' := ge_of_tendsto hlimslope hslope
  have hw'up : w' = up :=
    eq_of_chartSlope_eq he hw'mem.1 hup.1 hw'1 (hH up hup) (le_antisymm (hmax w' hw'mem) hge)
  have hd : Tendsto (fun k ↦ dist (w (ψ k)) up) atTop (𝓝 0) := by
    rw [← hw'up]
    exact tendsto_iff_dist_tendsto_zero.1 hconv
  obtain ⟨k, hk⟩ := ((tendsto_order.1 hd).2 ε hε).exists
  exact absurd (hwd (ψ k)) (not_le.2 hk)

/-- **Contact arcs approaching from below converge to the lower endpoint.** -/
theorem eventually_dist_lt_of_tendsto_from_below (hμ : ∀ x, μ x = 0 → x = 0)
    (he : Orthonormal ℝ ![e₁, e₂]) (hρ : IsSupporting μ ρ)
    (hH : ∀ u ∈ contactArc μ ρ, 0 < inner ℝ e₁ u) {lo : ℝ²} (hlo : lo ∈ contactArc μ ρ)
    (hmin : ∀ u ∈ contactArc μ ρ, chartSlope e₁ e₂ lo ≤ chartSlope e₁ e₂ u)
    {ρn : ℕ → ℝ² →L[ℝ] ℝ} (hρn : ∀ n, IsSupporting μ (ρn n)) (hlim : Tendsto ρn atTop (𝓝 ρ))
    (hbelow : ∀ n, ρn n e₂ < ρ e₂) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w ∈ contactArc μ (ρn n), dist w lo < ε := by
  refine eventually_dist_lt_of_tendsto_from_above hμ (frame_neg he) hρ hH hlo (fun u hu ↦ ?_)
    hρn hlim (fun n ↦ ?_) hε
  · rw [chartSlope_neg, chartSlope_neg]
    linarith [hmin u hu]
  · rw [map_neg, map_neg]
    linarith [hbelow n]

/-! ### Existence of approaching supports -/

theorem exists_upperEndpoint (hρ : IsSupporting μ ρ)
    (hH : ∀ u ∈ contactArc μ ρ, 0 < inner ℝ e₁ u) :
    ∃ up ∈ contactArc μ ρ, ∀ u ∈ contactArc μ ρ, chartSlope e₁ e₂ u ≤ chartSlope e₁ e₂ up := by
  obtain ⟨up, hup, hmax⟩ := (isCompact_contactArc ρ).exists_isMaxOn hρ.contactArc_nonempty
    ((continuousOn_chartSlope e₁ e₂).mono hH)
  exact ⟨up, hup, fun u hu ↦ hmax hu⟩

/-- Eventually the contact arcs of `ρn → ρ` lie in an open half-plane containing that of `ρ`. -/
theorem eventually_contactArc_subset (hH : ∀ u ∈ contactArc μ ρ, 0 < inner ℝ e₁ u)
    (he1 : ‖e₁‖ = 1) (hne : (contactArc μ ρ).Nonempty) {ρn : ℕ → ℝ² →L[ℝ] ℝ}
    (hlim : Tendsto ρn atTop (𝓝 ρ)) :
    ∀ᶠ n in atTop, ∀ w ∈ contactArc μ (ρn n), 0 < inner ℝ e₁ w := by
  obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_contactArc ρ).exists_isMinOn hne
    (innerSL ℝ e₁).continuous.continuousOn
  have hc : 0 < inner ℝ e₁ u₀ := hH u₀ hu₀
  filter_upwards [eventually_forall_mem_contactArc_exists_dist_lt hlim hc] with n hn w hw
  obtain ⟨u, hu, hd⟩ := hn w hw
  have h1 : inner ℝ e₁ u₀ ≤ inner ℝ e₁ u := by
    have := hmin hu
    simpa [innerSL_apply_apply] using this
  have h2 : |inner ℝ e₁ w - inner ℝ e₁ u| ≤ dist w u := by
    rw [← inner_sub_right, dist_eq_norm]
    exact (abs_real_inner_le_norm _ _).trans (by rw [he1, one_mul])
  linarith [(abs_le.1 h2).1]

/-- The unit vector of slope `t` in the chart. -/
noncomputable def chartPoint (e₁ e₂ : ℝ²) (t : ℝ) : ℝ² :=
  ‖e₁ + t • e₂‖⁻¹ • (e₁ + t • e₂)

theorem inner_fst_line (he : Orthonormal ℝ ![e₁, e₂]) (t : ℝ) :
    inner ℝ e₁ (e₁ + t • e₂) = 1 := by
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, frame_norm_fst he,
    frame_inner he]
  ring

theorem inner_snd_line (he : Orthonormal ℝ ![e₁, e₂]) (t : ℝ) :
    inner ℝ e₂ (e₁ + t • e₂) = t := by
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, frame_norm_snd he,
    real_inner_comm, frame_inner he]
  ring

theorem norm_line_pos (he : Orthonormal ℝ ![e₁, e₂]) (t : ℝ) : 0 < ‖e₁ + t • e₂‖ := by
  refine norm_pos_iff.2 fun h ↦ ?_
  have := inner_fst_line he t
  rw [h, inner_zero_right] at this
  exact zero_ne_one this

theorem norm_chartPoint (he : Orthonormal ℝ ![e₁, e₂]) (t : ℝ) : ‖chartPoint e₁ e₂ t‖ = 1 := by
  rw [chartPoint, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_line_pos he t).ne']

theorem inner_fst_chartPoint (he : Orthonormal ℝ ![e₁, e₂]) (t : ℝ) :
    0 < inner ℝ e₁ (chartPoint e₁ e₂ t) := by
  rw [chartPoint, inner_smul_right, inner_fst_line he, mul_one]
  exact inv_pos.2 (norm_line_pos he t)

theorem chartSlope_chartPoint (he : Orthonormal ℝ ![e₁, e₂]) (t : ℝ) :
    chartSlope e₁ e₂ (chartPoint e₁ e₂ t) = t := by
  rw [chartSlope, chartPoint, inner_smul_right, inner_smul_right, inner_fst_line he,
    inner_snd_line he, mul_one, mul_div_cancel_left₀ _ (inv_pos.2 (norm_line_pos he t)).ne']

theorem continuous_chartPoint (he : Orthonormal ℝ ![e₁, e₂]) :
    Continuous (chartPoint e₁ e₂) := by
  have hw : Continuous fun t : ℝ ↦ e₁ + t • e₂ := continuous_const.add (continuous_id.smul
    continuous_const)
  exact ((continuous_norm.comp hw).inv₀ fun t ↦ (norm_line_pos he t).ne').smul hw

/-- **Supports approaching from above.** If `μ` is differentiable off `0` and the contact arc of
`ρ` lies in the open half-plane `H`, there are supporting functionals `ρn → ρ` with
`ρ e₂ < ρn n e₂`, whose contact arcs lie in `H`, strictly above the upper endpoint `up` of the
contact arc of `ρ`, and converge uniformly to `up`. -/
theorem exists_seq_from_above (hμ : ∀ x, μ x = 0 → x = 0)
    (hd : ∀ x, x ≠ 0 → DifferentiableAt ℝ μ x) (he : Orthonormal ℝ ![e₁, e₂])
    (hρ : IsSupporting μ ρ) (hH : ∀ u ∈ contactArc μ ρ, 0 < inner ℝ e₁ u) :
    ∃ up ∈ contactArc μ ρ, (∀ u ∈ contactArc μ ρ, chartSlope e₁ e₂ u ≤ chartSlope e₁ e₂ up) ∧
      ∃ ρn : ℕ → ℝ² →L[ℝ] ℝ, (∀ n, IsSupporting μ (ρn n)) ∧ Tendsto ρn atTop (𝓝 ρ) ∧
        (∀ n, ρ e₂ < ρn n e₂) ∧
        (∀ n, ∀ w ∈ contactArc μ (ρn n),
          0 < inner ℝ e₁ w ∧ chartSlope e₁ e₂ up < chartSlope e₁ e₂ w) ∧
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ w ∈ contactArc μ (ρn n), dist w up < ε := by
  obtain ⟨up, hup, hmax⟩ := exists_upperEndpoint (e₂ := e₂) hρ hH
  refine ⟨up, hup, hmax, ?_⟩
  have hup1 := hH up hup
  have hupeq : up = chartPoint e₁ e₂ (chartSlope e₁ e₂ up) :=
    eq_of_chartSlope_eq he hup.1 (norm_chartPoint he _) hup1 (inner_fst_chartPoint he _)
      (chartSlope_chartPoint he _).symm
  set m := chartSlope e₁ e₂ up with hm
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦ by positivity
  set un : ℕ → ℝ² := fun n ↦ chartPoint e₁ e₂ (m + 1 / ((n : ℝ) + 1)) with hun
  have hun0 : ∀ n, un n ≠ 0 := fun n h ↦ by
    have h1 : ‖un n‖ = 1 := norm_chartPoint he (m + 1 / ((n : ℝ) + 1))
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  have hunlim : Tendsto un atTop (𝓝 up) := by
    rw [hupeq]
    refine ((continuous_chartPoint he).tendsto m).comp ?_
    have := (tendsto_const_nhds (x := m)).add tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [add_zero] at this
  have hd_up : DifferentiableAt ℝ μ up := hd up fun h ↦ by simp [h] at hup1
  set σ : ℕ → ℝ² →L[ℝ] ℝ := fun n ↦ fderiv ℝ μ (un n) with hσdef
  have hσs : ∀ n, IsSupportAt μ (σ n) (un n) := fun n ↦
    isSupportAt_fderiv hμ (hun0 n) (hd _ (hun0 n))
  have hσlim : Tendsto σ atTop (𝓝 ρ) := by
    have := tendsto_of_isSupportAt hμ hd_up hunlim hσs
    rwa [← (isSupportAt_of_mem_contactArc hρ hup).eq_fderiv hμ hd_up] at this
  have hσsupp : ∀ n, IsSupporting μ (σ n) := fun n ↦ (hσs n).isSupporting hμ (hun0 n)
  have hunmem : ∀ n, un n ∈ contactArc μ (σ n) := fun n ↦
    mem_contactArc_of_isSupportAt (norm_chartPoint he _) (hσs n)
  have hunslope : ∀ n, chartSlope e₁ e₂ (un n) = m + 1 / ((n : ℝ) + 1) := fun n ↦
    chartSlope_chartPoint he _
  have hσne : ∀ n, σ n ≠ ρ := by
    intro n h
    have := hmax (un n) (h ▸ hunmem n)
    rw [hunslope] at this
    linarith [hpos n]
  have hσgt : ∀ n, ρ e₂ < σ n e₂ := fun n ↦
    lt_of_chartSlope_lt he (hρ.le hμ) ((hσsupp n).le hμ) (hσne n).symm hup.2 (hunmem n).2 hup1
      (inner_fst_chartPoint he _) (by rw [hunslope]; linarith [hpos n])
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (eventually_contactArc_subset hH (frame_norm_fst he) hρ.contactArc_nonempty hσlim)
  refine ⟨fun n ↦ σ (n + N), fun n ↦ hσsupp _, (tendsto_add_atTop_iff_nat N).2 hσlim,
    fun n ↦ hσgt _, fun n w hw ↦ ?_, fun ε hε ↦ ?_⟩
  · have hwH := hN (n + N) (by omega) w hw
    exact ⟨hwH, (chartSlope_lt_iff hμ hd he hρ (hσsupp _) (hσne _).symm hup hw hup1 hwH).2
      (hσgt _)⟩
  · exact eventually_dist_lt_of_tendsto_from_above hμ he hρ hH hup hmax (fun n ↦ hσsupp _)
      ((tendsto_add_atTop_iff_nat N).2 hσlim) (fun n ↦ hσgt _) hε

/-- **Supports approaching from below.** The mirror image of `exists_seq_from_above`. -/
theorem exists_seq_from_below (hμ : ∀ x, μ x = 0 → x = 0)
    (hd : ∀ x, x ≠ 0 → DifferentiableAt ℝ μ x) (he : Orthonormal ℝ ![e₁, e₂])
    (hρ : IsSupporting μ ρ) (hH : ∀ u ∈ contactArc μ ρ, 0 < inner ℝ e₁ u) :
    ∃ lo ∈ contactArc μ ρ, (∀ u ∈ contactArc μ ρ, chartSlope e₁ e₂ lo ≤ chartSlope e₁ e₂ u) ∧
      ∃ ρn : ℕ → ℝ² →L[ℝ] ℝ, (∀ n, IsSupporting μ (ρn n)) ∧ Tendsto ρn atTop (𝓝 ρ) ∧
        (∀ n, ρn n e₂ < ρ e₂) ∧
        (∀ n, ∀ w ∈ contactArc μ (ρn n),
          0 < inner ℝ e₁ w ∧ chartSlope e₁ e₂ w < chartSlope e₁ e₂ lo) ∧
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ w ∈ contactArc μ (ρn n), dist w lo < ε := by
  obtain ⟨lo, hlo, hmax, ρn, h1, h2, h3, h4, h5⟩ :=
    exists_seq_from_above hμ hd (frame_neg he) hρ hH
  refine ⟨lo, hlo, fun u hu ↦ ?_, ρn, h1, h2, fun n ↦ ?_, fun n w hw ↦ ?_, h5⟩
  · have := hmax u hu
    rw [chartSlope_neg, chartSlope_neg] at this
    linarith
  · have := h3 n
    rw [map_neg, map_neg] at this
    linarith
  · obtain ⟨hw1, hw2⟩ := h4 n w hw
    rw [chartSlope_neg, chartSlope_neg] at hw2
    exact ⟨hw1, by linarith⟩

end AhlbergHoffman.Convex
