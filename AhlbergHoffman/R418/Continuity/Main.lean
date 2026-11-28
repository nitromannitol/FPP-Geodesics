/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Sector

/-!
# Order and fixed-parameter continuity

* `Continuity.exists_slope_sep`, `Continuity.below_of_lt`: **order.** For two supports `ρ, σ`
  whose contact arcs lie in the half-plane of a frame `F` with `ρ e₂ < σ e₂`, the arcs are separated
  by a slope, and every ray directed in `S_ρ` is below every ray directed in `S_σ` in the end order
  of `F` (from any roots). In particular the families of the sector theorem are ordered at every root
  as their functionals; the order is used in this frame form only, which is how the `allrays` theorem uses it.
* `Continuity.tendsto_of_isSectorFamily`, `Continuity.continuity`: **fixed-parameter
  continuity.** For a deterministic sequence `ρₙ → ρ` of supports, almost surely, simultaneously at
  all roots, `G_{ρₙ}(x) → G_ρ(x)` locally. Vertices `wₙ` far out on
  `G_{ρₙ}(x)` are directed in `S_ρ` by the upper semicontinuity of contact arcs
  (`Convex.eventually_forall_mem_contactArc_exists_dist_lt`), and part (b) of the sector theorem at
  `ρ` makes their geodesics, which are prefixes of `G_{ρₙ}(x)`, converge to `G_ρ(x)`. A restriction
  to monotone sequences is not needed.
-/

@[expose] public section

open MeasureTheory Filter Set Metric
open scoped Topology

namespace AhlbergHoffman.R418.Continuity

open Trap Sector

variable {P : Measure Config} {μ : PlaneNorm} {ρ σ : Plane →L[ℝ] ℝ}

/-- A compact set of directions in the open half-plane of a frame has bounded slopes. -/
theorem exists_slope_bounds (F : Frame) {S : Set Plane} (hS : IsCompact S)
    (hH : ∀ u ∈ S, 0 < inner ℝ F.e₁ u) :
    ∃ lo hi : ℝ, ∀ u ∈ S, lo < F.slope u ∧ F.slope u < hi := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, 0, fun u hu => hu.elim⟩
  have hc : ContinuousOn F.slope S := F.continuousOn_slope.mono hH
  obtain ⟨a, ha, hamin⟩ := hS.exists_isMinOn hne hc
  obtain ⟨b, hb, hbmax⟩ := hS.exists_isMaxOn hne hc
  exact ⟨F.slope a - 1, F.slope b + 1, fun u hu =>
    ⟨by linarith [isMinOn_iff.1 hamin u hu], by linarith [isMaxOn_iff.1 hbmax u hu]⟩⟩

/-- **Separation of ordered contact arcs** in a frame. -/
theorem exists_slope_sep (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x) (F : Frame)
    (hρ : IsSupporting μ ρ) (hσ : IsSupporting μ σ)
    (hHρ : ∀ u ∈ contactArc μ ρ, 0 < inner ℝ F.e₁ u)
    (hHσ : ∀ u ∈ contactArc μ σ, 0 < inner ℝ F.e₁ u) (hlt : ρ F.e₂ < σ F.e₂) :
    ∃ θ₂ θ₃ : ℝ, θ₂ < θ₃ ∧ (∀ u ∈ contactArc μ ρ, F.slope u < θ₂) ∧
      ∀ v ∈ contactArc μ σ, θ₃ < F.slope v := by
  have hne : ρ ≠ σ := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  have hcρ := Convex.isCompact_contactArc (μ := μ.1) ρ
  have hcσ := Convex.isCompact_contactArc (μ := μ.1) σ
  obtain ⟨a, ha, hamax⟩ := hcρ.exists_isMaxOn (Convex.IsSupporting.contactArc_nonempty
    (μ := μ.1) hρ) (F.continuousOn_slope.mono hHρ)
  obtain ⟨b, hb, hbmin⟩ := hcσ.exists_isMinOn (Convex.IsSupporting.contactArc_nonempty
    (μ := μ.1) hσ) (F.continuousOn_slope.mono hHσ)
  have hab : F.slope a < F.slope b :=
    (geometry_order hsmooth F hρ hσ hne ha hb (hHρ a ha) (hHσ b hb)).2 hlt
  refine ⟨(2 * F.slope a + F.slope b) / 3, (F.slope a + 2 * F.slope b) / 3, by linarith,
    fun u hu => ?_, fun v hv => ?_⟩
  · have := isMaxOn_iff.1 hamax u hu; linarith
  · have := isMinOn_iff.1 hbmin v hv; linarith

/-- Cone bounds for two ordered contact arcs: rays directed in them end in disjoint slope cones,
`[θ₁, θ₂]` below `[θ₃, θ₄]`. -/
theorem exists_cones (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x) (F : Frame)
    (hρ : IsSupporting μ ρ) (hσ : IsSupporting μ σ)
    (hHρ : ∀ u ∈ contactArc μ ρ, 0 < inner ℝ F.e₁ u)
    (hHσ : ∀ u ∈ contactArc μ σ, 0 < inner ℝ F.e₁ u) (hlt : ρ F.e₂ < σ F.e₂) :
    ∃ θ₁ θ₂ θ₃ θ₄ : ℝ, θ₂ < θ₃ ∧
      (∀ u ∈ contactArc μ ρ, 0 < inner ℝ F.e₁ u ∧ θ₁ < F.slope u ∧ F.slope u < θ₂) ∧
      ∀ v ∈ contactArc μ σ, 0 < inner ℝ F.e₁ v ∧ θ₃ < F.slope v ∧ F.slope v < θ₄ := by
  obtain ⟨θ₂, θ₃, h23, h1, h2⟩ := exists_slope_sep hsmooth F hρ hσ hHρ hHσ hlt
  obtain ⟨lo, _, hlo⟩ := exists_slope_bounds F (Convex.isCompact_contactArc (μ := μ.1) ρ) hHρ
  obtain ⟨_, hi, hhi⟩ := exists_slope_bounds F (Convex.isCompact_contactArc (μ := μ.1) σ) hHσ
  exact ⟨lo, θ₂, θ₃, hi, h23, fun u hu => ⟨hHρ u hu, (hlo u hu).1, h1 u hu⟩,
    fun v hv => ⟨hHσ v hv, h2 v hv, (hhi v hv).2⟩⟩

/-- **Order.** In a frame whose half-plane contains two contact arcs with `ρ e₂ < σ e₂`, every ray
directed in `S_ρ` is below every ray directed in `S_σ` (from any roots). -/
theorem below_of_lt (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x) {F : Frame}
    (hρ : IsSupporting μ ρ) (hσ : IsSupporting μ σ)
    (hHρ : ∀ u ∈ contactArc μ ρ, 0 < inner ℝ F.e₁ u)
    (hHσ : ∀ u ∈ contactArc μ σ, 0 < inner ℝ F.e₁ u) (hlt : ρ F.e₂ < σ F.e₂) {ω : Config}
    (hpos : ∀ e : Edge, 0 < ω e) {x y : ℤ × ℤ} {a b : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x)
    (hb : b ∈ rays ω y) (had : IsDirectedIn (contactArc μ ρ) a)
    (hbd : IsDirectedIn (contactArc μ σ) b) : Below F a b := by
  obtain ⟨θ₁, θ₂, θ₃, θ₄, h23, h1, h2⟩ := exists_cones hsmooth F hρ hσ hHρ hHσ hlt
  exact eventuallyBelow_of_slopeCone (F.isRay_comp (Glue.isRay_planar hpos ha.2))
    (F.isRay_comp (Glue.isRay_planar hpos hb.2)) h23 (F.eventually_mem_slopeCone h1 had)
    (F.eventually_mem_slopeCone h2 hbd)

/-- A sequence whose norms tend to infinity escapes every finite set. -/
theorem tendsto_cofinite_of_norm {w : ℕ → ℤ × ℤ} (hw : ∀ n : ℕ, (n : ℝ) ≤ ‖toPlane (w n)‖) :
    Tendsto w atTop cofinite := by
  refine hasBasis_cofinite.tendsto_right_iff.2 fun s hs => ?_
  obtain ⟨c, hc⟩ := (hs.image fun z => ‖toPlane z‖).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt c
  filter_upwards [eventually_ge_atTop N] with n hn hmem
  have h1 := hc ⟨w n, hmem, rfl⟩
  have h2 := hw n
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- **Fixed-parameter continuity, pathwise.** -/
theorem tendsto_of_isSectorFamily {ρn : ℕ → Plane →L[ℝ] ℝ} (hlim : Tendsto ρn atTop (𝓝 ρ))
    (hρ : IsSupporting μ ρ) (hρn : ∀ n, IsSupporting μ (ρn n)) {ω : Config}
    {G : ℤ × ℤ → ℕ → ℤ × ℤ} {Gn : ℕ → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : IsSectorFamily μ ρ ω G)
    (hGn : ∀ n, IsSectorFamily μ (ρn n) ω (Gn n)) (x : ℤ × ℤ) (k : ℕ) :
    ∀ᶠ n in atTop, ∀ i ≤ k, Gn n x i = G x i := by
  classical
  -- a far vertex of `G_{ρₙ}(x)` close in direction to `S_{ρₙ}`
  have hex : ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ (n : ℝ) ≤ ‖toPlane (Gn n x m)‖ ∧
      infDist (unitDir (Gn n x m)) (contactArc μ (ρn n)) < 1 / (n + 1) := by
    intro n
    have hd := (hGn n).mem x
    have h1 := tendsto_infDist_of_tendsto_nhdsSet hd.2.2
    have h2 := Shape.tendsto_norm_toPlane_cofinite.comp hd.2.1
    obtain ⟨m, hm⟩ := ((eventually_ge_atTop n).and ((h2.eventually (eventually_ge_atTop
      (n : ℝ))).and (h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (n + 1) by positivity))))).exists
    exact ⟨m, hm.1, hm.2.1, hm.2.2⟩
  choose m hm using hex
  set w : ℕ → ℤ × ℤ := fun n => Gn n x (m n)
  have hS : IsCompact (contactArc μ ρ) := Convex.isCompact_contactArc (μ := μ.1) ρ
  have hSne : (contactArc μ ρ).Nonempty := Convex.IsSupporting.contactArc_nonempty (μ := μ.1) hρ
  have hwd : IsDirectedIn (contactArc μ ρ) w := by
    refine ⟨tendsto_cofinite_of_norm fun n => (hm n).2.1, ?_⟩
    rw [tendsto_nhdsSet_iff_infDist hS hSne, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
      (Convex.eventually_forall_mem_contactArc_exists_dist_lt (μ := μ.1) hlim (half_pos hε))
    obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have hne := Convex.IsSupporting.contactArc_nonempty (μ := μ.1) (hρn n)
    obtain ⟨v, hv, hvd⟩ := (infDist_lt_iff hne).1 (hm n).2.2
    obtain ⟨u, hu, hud⟩ := hN₁ n (le_of_max_le_left hn) v hv
    have h1 : (1 : ℝ) / (n + 1) ≤ 1 / (N₂ + 1) := by
      gcongr
      exact_mod_cast le_of_max_le_right hn
    have h3 : infDist (unitDir (Gn n x (m n))) (contactArc μ ρ) ≤
        dist (unitDir (Gn n x (m n))) u := infDist_le_dist_of_mem hu
    have h4 := dist_triangle (unitDir (Gn n x (m n))) v u
    show dist (infDist (unitDir (Gn n x (m n))) (contactArc μ ρ)) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]
    linarith
  -- the geodesics to `wₙ` are prefixes of `G_{ρₙ}(x)`
  have hwalk : ∀ n : ℕ, ∃ p : grid.Walk x (w n), IsGeodesic ω p ∧ ∀ i ≤ m n, p.getVert i = Gn n x i :=
    fun n => by
      obtain ⟨p, hp, -, hpv⟩ := exists_walk_of_ray ((hGn n).mem x).1 (m n)
      exact ⟨p, hp, hpv⟩
  choose p hp hpv using hwalk
  filter_upwards [hG.tendsto x w hwd p hp k, eventually_ge_atTop k] with n hn hnk i hi
  rw [← hpv n i (hi.trans (hnk.trans (hm n).1)), hn i hi]

/-- **Fixed-parameter continuity.** For a deterministic sequence of supports
`ρₙ → ρ` and the families of the sector theorem, almost surely, at every root, `G_{ρₙ}(x) → G_ρ(x)`
locally. -/
theorem continuity {ρn : ℕ → Plane →L[ℝ] ℝ} (hlim : Tendsto ρn atTop (𝓝 ρ))
    (hρ : IsSupporting μ ρ) (hρn : ∀ n, IsSupporting μ (ρn n))
    {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {Gn : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : ∀ᵐ ω ∂P, IsSectorFamily μ ρ ω (G ω))
    (hGn : ∀ n, ∀ᵐ ω ∂P, IsSectorFamily μ (ρn n) ω (Gn n ω)) :
    ∀ᵐ ω ∂P, ∀ x k, ∀ᶠ n in atTop, ∀ i ≤ k, Gn n ω x i = G ω x i := by
  filter_upwards [hG, ae_all_iff.2 hGn] with ω h hn x k
  exact tendsto_of_isSectorFamily hlim hρ hρn h hn x k

end AhlbergHoffman.R418.Continuity
