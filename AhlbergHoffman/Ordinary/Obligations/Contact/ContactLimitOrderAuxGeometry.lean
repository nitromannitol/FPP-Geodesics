/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.Grid
public import AhlbergHoffman.Infra.Convex.Smooth
public import AhlbergHoffman.Ordinary.Core.Terminal

/-!
# Ordering of ordinary limits at separated contacts (8.2): geometry of the two rays

Source: Part I, Section 8.

Elementary facts used to feed the two calibrated rays into the meeting lemma:

* `eventually_unitDir_mem`: an escaping path with all accumulation directions in `S` has normalized points
  eventually in every neighbourhood of `S`;
* `tendsto_linear_atTop`: a linear functional positive on a compact set `K ⊇ dir g` tends to infinity along `g`;
* `exists_slope_gap`: two compact sets of directions with `u₀ v₁ < v₀ u₁` are separated by two slopes;
* `isCompact_contactArc_of_subset`, `hasFDerivAt_of_mem_contactArc`: a contact arc inside a compact set is compact,
  and `μ` has the supporting form as derivative at each of its points;
* `retained_bound`: the bound on a retained prefix of a ray from the bound on the late simple geodesics.
-/

@[expose] public section

open Filter Set Topology

namespace AhlbergHoffman.Ordinary.ContactLimitOrderAux

/-- The normalized point of a nonzero lattice point is a unit vector. -/
theorem norm_unitDir_eq_one {z : ℤ × ℤ} (hz : z ≠ 0) : ‖unitDir z‖ = 1 := by
  have h := norm_ne_zero_iff.2 (Shape.toPlane_ne_zero hz)
  rw [unitDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]

/-- An escaping path has an accumulation direction. -/
theorem dir_nonempty {g : ℕ → ℤ × ℤ} (hg : Tendsto g atTop cofinite) : (dir g).Nonempty := by
  have hev : ∀ᶠ k in atTop, unitDir (g k) ∈ Metric.sphere (0 : Plane) 1 := by
    filter_upwards [hg.eventually (Filter.eventually_cofinite_ne 0)] with k hk
    rw [mem_sphere_zero_iff_norm]
    exact norm_unitDir_eq_one hk
  obtain ⟨u, hu, hc⟩ := (isCompact_sphere (0 : Plane) 1).exists_mapClusterPt (f := atTop)
    (u := fun k => unitDir (g k)) (tendsto_principal.2 hev)
  exact ⟨u, mem_sphere_zero_iff_norm.1 hu, hc⟩

/-- An escaping path whose accumulation directions lie in `S` has normalized points eventually in every
neighbourhood of `S`. -/
theorem eventually_unitDir_mem {g : ℕ → ℤ × ℤ} (hg : Tendsto g atTop cofinite) {S : Set Plane}
    (hS : dir g ⊆ S) {O : Set Plane} (hO : O ∈ 𝓝ˢ S) : ∀ᶠ k in atTop, unitDir (g k) ∈ O := by
  by_contra hne
  have hfreq : ∃ᶠ k in atTop, unitDir (g k) ∉ O := Filter.not_eventually.1 hne
  have : (atTop ⊓ 𝓟 {k | unitDir (g k) ∉ O}).NeBot := frequently_iff_neBot.1 hfreq
  have hsph : Tendsto (fun k => unitDir (g k)) (atTop ⊓ 𝓟 {k | unitDir (g k) ∉ O})
      (𝓟 (Metric.sphere (0 : Plane) 1)) := by
    rw [tendsto_principal]
    have : ∀ᶠ k in atTop, unitDir (g k) ∈ Metric.sphere (0 : Plane) 1 := by
      filter_upwards [hg.eventually (Filter.eventually_cofinite_ne 0)] with k hk
      rw [mem_sphere_zero_iff_norm]
      exact norm_unitDir_eq_one hk
    exact this.filter_mono inf_le_left
  obtain ⟨u, hu, hc⟩ := (isCompact_sphere (0 : Plane) 1).exists_mapClusterPt hsph
  have hud : u ∈ dir g := ⟨mem_sphere_zero_iff_norm.1 hu, hc.mono inf_le_left⟩
  have hOu : O ∈ 𝓝 u := mem_nhdsSet_iff_forall.1 hO u (hS hud)
  have h2 : ∀ᶠ k in atTop ⊓ 𝓟 {k | unitDir (g k) ∉ O}, unitDir (g k) ∉ O :=
    mem_inf_of_right (mem_principal_self _)
  obtain ⟨k, hk1, hk2⟩ := ((mapClusterPt_iff_frequently.1 hc O hOu).and_eventually h2).exists
  exact hk2 hk1

/-- A continuous linear functional which is positive on a compact set `K ⊇ dir g` tends to infinity along an
escaping path `g`. -/
theorem tendsto_linear_atTop {K : Set Plane} (hK : IsCompact K) {g : ℕ → ℤ × ℤ}
    (hg : Tendsto g atTop cofinite) (hdir : dir g ⊆ K) (ℓ : Plane →L[ℝ] ℝ) (hℓ : ∀ u ∈ K, 0 < ℓ u) :
    Tendsto (fun n => ℓ (toPlane (g n))) atTop atTop := by
  obtain ⟨u₀, hu₀⟩ := dir_nonempty hg
  obtain ⟨u, huK, hmin⟩ := hK.exists_isMinOn ⟨u₀, hdir hu₀⟩ ℓ.continuous.continuousOn
  have hδ : 0 < ℓ u := hℓ u huK
  have hO : {v | ℓ u / 2 < ℓ v} ∈ 𝓝ˢ K :=
    (isOpen_lt continuous_const ℓ.continuous).mem_nhdsSet.2 fun v hv => by
      have := hmin hv
      simp only [Set.mem_ofPred_eq] at this ⊢
      linarith
  have hev := eventually_unitDir_mem hg hdir hO
  have hn : Tendsto (fun n => ‖toPlane (g n)‖) atTop atTop := Shape.tendsto_norm_toPlane_cofinite.comp hg
  refine tendsto_atTop_mono' _ ?_ (hn.const_mul_atTop (half_pos hδ))
  filter_upwards [hev, hn.eventually_gt_atTop 0] with n h1 h2
  have h3 : ℓ (toPlane (g n)) = ‖toPlane (g n)‖ * ℓ (unitDir (g n)) := by
    rw [unitDir, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ h2.ne', one_mul]
  rw [h3]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (le_of_lt h1) h2.le

/-- A path directed into a compact set of upward directions tends upward. -/
theorem tendsto_snd_atTop {K : Set Plane} (hK : IsCompact K) {g : ℕ → ℤ × ℤ}
    (hg : Tendsto g atTop cofinite) (hdir : dir g ⊆ K) (h1 : ∀ u ∈ K, 0 < u 1) :
    Tendsto (fun n => (g n).2) atTop atTop := by
  have h := tendsto_linear_atTop hK hg hdir (EuclideanSpace.proj (1 : Fin 2)) h1
  have e : ∀ n, (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ) (toPlane (g n)) = ((g n).2 : ℝ) :=
    fun n => Shape.toPlane_apply_one _
  simp only [e] at h
  exact tendsto_intCast_atTop_iff.1 h

/-- A path directed into a compact set of directions with `u₀ < c u₁` is eventually in the cone `x₁ ≤ c x₂`. -/
theorem eventually_fst_le {K : Set Plane} (hK : IsCompact K) {g : ℕ → ℤ × ℤ}
    (hg : Tendsto g atTop cofinite) (hdir : dir g ⊆ K) {c : ℝ} (hc : ∀ u ∈ K, u 0 < c * u 1) :
    ∀ᶠ n in atTop, ((g n).1 : ℝ) ≤ c * (g n).2 := by
  have e : ∀ v : Plane, (c • (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ) -
      (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)) v = c * v 1 - v 0 := fun v => rfl
  have h := tendsto_linear_atTop hK hg hdir
    (c • (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ) - (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)) fun u hu => by
      rw [e]
      linarith [hc u hu]
  filter_upwards [h.eventually_gt_atTop 0] with n hn
  rw [e, Shape.toPlane_apply_zero, Shape.toPlane_apply_one] at hn
  linarith

/-- A path directed into a compact set of directions with `c v₁ < v₀` is eventually in the cone `c x₂ ≤ x₁`. -/
theorem eventually_le_fst {K : Set Plane} (hK : IsCompact K) {g : ℕ → ℤ × ℤ}
    (hg : Tendsto g atTop cofinite) (hdir : dir g ⊆ K) {c : ℝ} (hc : ∀ u ∈ K, c * u 1 < u 0) :
    ∀ᶠ n in atTop, c * (g n).2 ≤ ((g n).1 : ℝ) := by
  have e : ∀ v : Plane, ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) -
      c • (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ)) v = v 0 - c * v 1 := fun v => rfl
  have h := tendsto_linear_atTop hK hg hdir
    ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) - c • (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ))
    fun u hu => by
      rw [e]
      linarith [hc u hu]
  filter_upwards [h.eventually_gt_atTop 0] with n hn
  rw [e, Shape.toPlane_apply_zero, Shape.toPlane_apply_one] at hn
  linarith

/-- Two nonempty compact sets of directions in the upper half-plane with `u₀ v₁ < v₀ u₁` are separated by two
slopes `c₀ < c₁`: `u₀ < c₀ u₁` on the first and `c₁ v₁ < v₀` on the second. -/
theorem exists_slope_gap {Ks Kt : Set Plane} (hs : IsCompact Ks) (ht : IsCompact Kt) (hsne : Ks.Nonempty)
    (htne : Kt.Nonempty) (hs1 : ∀ u ∈ Ks, 0 < u 1) (ht1 : ∀ v ∈ Kt, 0 < v 1)
    (hsep : ∀ u ∈ Ks, ∀ v ∈ Kt, u 0 * v 1 < v 0 * u 1) :
    ∃ c₀ c₁ : ℝ, c₀ < c₁ ∧ (∀ u ∈ Ks, u 0 < c₀ * u 1) ∧ ∀ v ∈ Kt, c₁ * v 1 < v 0 := by
  have hcont : ∀ i : Fin 2, Continuous fun u : Plane => u i := fun i =>
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous
  have hφ : ContinuousOn (fun u : Plane => u 0 / u 1) Ks :=
    (hcont 0).continuousOn.div (hcont 1).continuousOn fun u hu => (hs1 u hu).ne'
  have hψ : ContinuousOn (fun u : Plane => u 0 / u 1) Kt :=
    (hcont 0).continuousOn.div (hcont 1).continuousOn fun u hu => (ht1 u hu).ne'
  obtain ⟨u, huK, hu⟩ := hs.exists_isMaxOn hsne hφ
  obtain ⟨v, hvK, hv⟩ := ht.exists_isMinOn htne hψ
  have hlt : u 0 / u 1 < v 0 / v 1 := by
    rw [div_lt_div_iff₀ (hs1 u huK) (ht1 v hvK)]
    exact hsep u huK v hvK
  refine ⟨u 0 / u 1 + (v 0 / v 1 - u 0 / u 1) / 3, u 0 / u 1 + 2 * (v 0 / v 1 - u 0 / u 1) / 3, by linarith,
    fun w hw => ?_, fun w hw => ?_⟩
  · have h1 : w 0 / w 1 ≤ u 0 / u 1 := hu hw
    have h2 : w 0 / w 1 < u 0 / u 1 + (v 0 / v 1 - u 0 / u 1) / 3 := by linarith
    rwa [div_lt_iff₀ (hs1 w hw)] at h2
  · have h1 : v 0 / v 1 ≤ w 0 / w 1 := hv hw
    have h2 : u 0 / u 1 + 2 * (v 0 / v 1 - u 0 / u 1) / 3 < w 0 / w 1 := by linarith
    rw [lt_div_iff₀ (ht1 w hw)] at h2
    linarith

/-- Every contact arc is compact (a closed subset of the unit circle). -/
theorem isCompact_contactArc (μ : PlaneNorm) (f : Plane →L[ℝ] ℝ) : IsCompact (contactArc μ f) :=
  Convex.isCompact_contactArc (μ := μ.1) f

/-- At each point of the contact arc of a supporting form, the norm is differentiable with that form as
derivative, provided the norm is differentiable away from the origin. -/
theorem hasFDerivAt_of_mem_contactArc {μ : PlaneNorm} {f : Plane →L[ℝ] ℝ} (hf : IsSupporting μ f)
    (hdiff : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ μ.1 x) {u : Plane} (hu : u ∈ contactArc μ f) :
    HasFDerivAt (⇑μ.1) f u := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    have := hu.1
    simp at this
  have hsup : Convex.IsSupportAt μ.1 f u := Convex.isSupportAt_of_mem_contactArc hf hu
  have h := hsup.eq_fderiv μ.2 (hdiff u hu0)
  rw [h]
  exact (hdiff u hu0).hasFDerivAt

/-- The bound on a retained prefix of a ray: if every simple geodesic from `x` to a late terminal `z → U` has its
vertices on or below the row of `x` within `H` of `x`, and every initial segment of `g` begins a simple geodesic
from `x` to a terminal in every tail of `z → K ⊆ U`, then every vertex of `g` on or below the row of `x` is
within `H` of `x`. -/
theorem retained_bound {ω : Config} {x : ℤ × ℤ} {K U : Set Plane} (hKU : K ⊆ U) (H : ℕ)
    (hlate : ∀ᶠ z in toContact U, ∀ p : grid.Walk x z, p.IsPath → IsGeodesic ω p →
      ∀ w ∈ p.support, w.2 ≤ x.2 → ‖toPlane (w - x)‖ ≤ H)
    {g : ℕ → ℤ × ℤ}
    (hret : ∀ S ∈ toContact K, ∀ i : ℕ, ∃ z ∈ S, ∃ γ : grid.Walk x z, γ.IsPath ∧ IsGeodesic ω γ ∧
      ∀ j ≤ i, γ.getVert j = g j) :
    ∀ n, (g n).2 ≤ x.2 → ‖toPlane (g n - x)‖ ≤ H := by
  intro n hn
  obtain ⟨z, hz, γ, hγp, hγg, hγ⟩ := hret _ (toContact_mono hKU hlate) n
  have hvn : γ.getVert n = g n := hγ n le_rfl
  have := hz γ hγp hγg (γ.getVert n) (γ.getVert_mem_support n) (by rw [hvn]; exact hn)
  rwa [hvn] at this

end AhlbergHoffman.Ordinary.ContactLimitOrderAux
