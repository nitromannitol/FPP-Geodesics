/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Allrays.Linear

/-!
# Theorem `allrays`: the pathwise argument at the origin

`Allrays.Data` collects the deterministic choices (the reference family `Q`, a frame for every
`q ∈ Q`, and sequences in `Q` converging to `q` from both sides); `Allrays.Env` the properties of one
configuration (positive weights, unique geodesics, the shape estimates, the sector theorem
`R418.Sector.sector` for every `q ∈ Q`, and fixed-parameter continuity along the chosen sequences).
On such a configuration:

* `Allrays.linear_of_env`: every ray from the origin has a Busemann function asymptotic to a
  support `ρ`, namely the support at any of its accumulation directions. If `ρ ∈ Q`, the prefix
  sandwich (`Allrays.false_of_sides`) with the reference ray of `-ρ` identifies the ray with
  `G_ρ(0)`; otherwise `S_ρ` is a singleton and the `squeeze` lemma applies.
* `Allrays.realized_of_env`: every support is realized at the origin: by `G_ρ(0)` if `ρ ∈ Q`;
  otherwise by a local limit of `G_{qₙ}(0)` for `qₙ → ρ` in `Q`, which is trapped between every
  reference pair around `ρ` (compactness of the rooted ray space replaces a monotone prefix
  stabilization).

No event indexed by the possibly random `ρ` is used.
-/

@[expose] public section

open Filter Set Metric
open scoped Topology

namespace AhlbergHoffman.R418.Allrays

open Trap Crossing Sector

variable {μ : PlaneNorm} {ω : Config}

/-- The deterministic data of Theorem `allrays`. -/
structure Data (μ : PlaneNorm) (Q : Set (Plane →L[ℝ] ℝ)) (Fq : (Plane →L[ℝ] ℝ) → Frame)
    (sp sm : (Plane →L[ℝ] ℝ) → ℕ → Plane →L[ℝ] ℝ) : Prop where
  supp : ∀ q ∈ Q, IsSupporting μ q
  neg : ∀ q ∈ Q, -q ∈ Q
  nontriv : ∀ ρ, IsSupporting μ ρ → (contactArc μ ρ).Nontrivial → ρ ∈ Q
  dense : ∀ ρ, IsSupporting μ ρ → ∀ ε > 0, ∃ q ∈ Q, ‖q - ρ‖ < ε
  frame : ∀ ρ, IsSupporting μ ρ → ∃ F : Frame, ∀ u ∈ contactArc μ ρ, 0 < inner ℝ F.e₁ u
  frameQ : ∀ q ∈ Q, ∀ u ∈ contactArc μ q, 0 < inner ℝ (Fq q).e₁ u
  sp_mem : ∀ q ∈ Q, ∀ n, sp q n ∈ Q
  sp_lim : ∀ q ∈ Q, Tendsto (sp q) atTop (𝓝 q)
  sp_gt : ∀ q ∈ Q, ∀ n, q (Fq q).e₂ < sp q n (Fq q).e₂
  sm_mem : ∀ q ∈ Q, ∀ n, sm q n ∈ Q
  sm_lim : ∀ q ∈ Q, Tendsto (sm q) atTop (𝓝 q)
  sm_lt : ∀ q ∈ Q, ∀ n, sm q n (Fq q).e₂ < q (Fq q).e₂

/-- The properties of one configuration used by Theorem `allrays` at the origin. -/
structure Env (μ : PlaneNorm) (Q : Set (Plane →L[ℝ] ℝ))
    (sp sm : (Plane →L[ℝ] ℝ) → ℕ → Plane →L[ℝ] ℝ)
    (Gs : (Plane →L[ℝ] ℝ) → ℤ × ℤ → ℕ → ℤ × ℤ) (ω : Config) : Prop where
  pos : ∀ e : Edge, 0 < ω e
  unique : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p
  shape : UniformShape μ ω
  shape0 : Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| /
    ‖toPlane z‖) cofinite (𝓝 0)
  sec : ∀ q ∈ Q, IsSectorFamily μ q ω (Gs q)
  contp : ∀ q ∈ Q, ∀ k, ∀ᶠ n in atTop, ∀ i ≤ k, Gs (sp q n) 0 i = Gs q 0 i
  contm : ∀ q ∈ Q, ∀ k, ∀ᶠ n in atTop, ∀ i ≤ k, Gs (sm q n) 0 i = Gs q 0 i

/-- A ray directed in a contact arc inside the half-plane of a frame goes to `s = +∞`. -/
theorem tendsto_fst_of_directed (hpos : ∀ e : Edge, 0 < ω e) {F : Frame}
    {q : Plane →L[ℝ] ℝ} (hH : ∀ u ∈ contactArc μ q, 0 < inner ℝ F.e₁ u) {x : ℤ × ℤ}
    {a : ℕ → ℤ × ℤ} (ha : a ∈ directedRays ω (contactArc μ q) x) :
    Tendsto (fun k => (F.R (a k)).1) atTop atTop := by
  obtain ⟨lo, hi, h⟩ := Continuity.exists_slope_bounds F
    (Convex.isCompact_contactArc (μ := μ.1) q) hH
  exact tendsto_fst_of_cone hpos ha.1
    (F.eventually_mem_slopeCone (fun u hu => ⟨hH u hu, (h u hu).1, (h u hu).2⟩) ha.2)

/-- Cone bounds for a single directed ray. -/
theorem exists_cone_of_directed {F : Frame} {q : Plane →L[ℝ] ℝ}
    (hH : ∀ u ∈ contactArc μ q, 0 < inner ℝ F.e₁ u) :
    ∃ lo hi : ℝ, ∀ a : ℕ → ℤ × ℤ, IsDirectedIn (contactArc μ q) a →
      ∀ᶠ k in atTop, F.R (a k) ∈ Planar.slopeCone lo hi := by
  obtain ⟨lo, hi, h⟩ := Continuity.exists_slope_bounds F
    (Convex.isCompact_contactArc (μ := μ.1) q) hH
  exact ⟨lo, hi, fun a ha =>
    F.eventually_mem_slopeCone (fun u hu => ⟨hH u hu, (h u hu).1, (h u hu).2⟩) ha⟩

/-- **Strict betweenness from the order of supports.** -/
theorem inSector_of_lt (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x)
    (hpos : ∀ e : Edge, 0 < ω e) (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    {F : Frame} {q₁ q₂ q₃ : Plane →L[ℝ] ℝ} (h₁ : IsSupporting μ q₁) (h₂ : IsSupporting μ q₂)
    (h₃ : IsSupporting μ q₃) (hH₁ : ∀ u ∈ contactArc μ q₁, 0 < inner ℝ F.e₁ u)
    (hH₂ : ∀ u ∈ contactArc μ q₂, 0 < inner ℝ F.e₁ u)
    (hH₃ : ∀ u ∈ contactArc μ q₃, 0 < inner ℝ F.e₁ u) (h12 : q₁ F.e₂ < q₂ F.e₂)
    (h23 : q₂ F.e₂ < q₃ F.e₂) {a w b : ℕ → ℤ × ℤ}
    (ha : a ∈ directedRays ω (contactArc μ q₁) 0) (hw : w ∈ directedRays ω (contactArc μ q₂) 0)
    (hb : b ∈ directedRays ω (contactArc μ q₃) 0) : ∀ᶠ k in atTop, InSector F a b (w k) := by
  have haw := Continuity.below_of_lt hsmooth h₁ h₂ hH₁ hH₂ h12 hpos ha.1 hw.1 ha.2 hw.2
  have hwb := Continuity.below_of_lt hsmooth h₂ h₃ hH₂ hH₃ h23 hpos hw.1 hb.1 hw.2 hb.2
  exact (eventually_isRightOf_iff_below hpos hu ha.1 hb.1 hw.1 (tendsto_fst_of_directed hpos hH₁ ha)
    (tendsto_fst_of_directed hpos hH₃ hb) (tendsto_fst_of_directed hpos hH₂ hw)
    (below_trans haw hwb) (ne_of_below haw).symm (ne_of_below hwb)).2 ⟨haw, hwb⟩

/-- A ray ending inside the sector of two directed rays goes to `s = +∞`. -/
theorem tendsto_fst_of_inSector (hpos : ∀ e : Edge, 0 < ω e)
    (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) {F : Frame}
    {a b g : ℕ → ℤ × ℤ} (ha : a ∈ rays ω 0) (hb : b ∈ rays ω 0) (hg : g ∈ rays ω 0)
    {θ₁ θ₂ θ₃ θ₄ : ℝ} (h23 : θ₂ < θ₃) (hac : ∀ᶠ k in atTop, F.R (a k) ∈ Planar.slopeCone θ₁ θ₂)
    (hbc : ∀ᶠ k in atTop, F.R (b k) ∈ Planar.slopeCone θ₃ θ₄)
    (hin : ∀ᶠ k in atTop, InSector F a b (g k)) :
    Tendsto (fun k => (F.R (g k)).1) atTop atTop := by
  obtain ⟨-, ⟨R₁, hR₁⟩, hJ⟩ := barrier_sides hpos hu ha hb h23 hac hbc
  have hesc := tendsto_R_cofinite (F := F) (tendsto_cofinite_of_mem_rays hpos hg)
  refine tendsto_fst_of_cone hpos hg (a := θ₁) (b := θ₄) ?_
  filter_upwards [hin, eventually_abs_add_abs_ge hesc R₁] with k hk1 hk2
  by_contra hc
  exact hJ _ ⟨hR₁ _ hk2 hc, hk1⟩

/-- The reference ray of `-ρ` ends in the opposite half-plane. -/
theorem eventually_fst_neg {F : Frame} {ρ : Plane →L[ℝ] ℝ}
    (hH : ∀ u ∈ contactArc μ ρ, 0 < inner ℝ F.e₁ u) {r : ℕ → ℤ × ℤ}
    (hr : IsDirectedIn (contactArc μ (-ρ)) r) : ∀ᶠ k in atTop, (F.R (r k)).1 < 0 := by
  set V : Set Plane := {w | inner ℝ F.e₁ w < 0}
  have hVo : IsOpen V := isOpen_lt (continuous_const.inner continuous_id) continuous_const
  have hSV : contactArc μ (-ρ) ⊆ V := fun w hw => by
    have := hH _ (neg_mem_contactArc hw)
    simp only [V, mem_ofPred_eq]
    rw [inner_neg_right] at this
    linarith
  filter_upwards [hr.2 (hVo.mem_nhdsSet.2 hSV), hr.1.eventually (eventually_cofinite_ne 0)]
    with k hk hk0
  have hk' : inner ℝ F.e₁ (unitDir (r k)) < 0 := hk
  rw [unitDir, inner_smul_right, F.inner_e₁_toPlane] at hk'
  have : 0 < ‖toPlane (r k)‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (toPlane_ne_zero' hk0))
  by_contra h
  push Not at h
  have : (0 : ℝ) ≤ ((F.R (r k)).1 : ℝ) := by exact_mod_cast h
  nlinarith

/-- **The prefix sandwich on one side.** -/
theorem false_of_line (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x)
    (hpos : ∀ e : Edge, 0 < ω e) (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    {F : Frame} {ρ σ : Plane →L[ℝ] ℝ} (hρ : IsSupporting μ ρ) (hσ : IsSupporting μ σ)
    (hHρ : ∀ u ∈ contactArc μ ρ, 0 < inner ℝ F.e₁ u)
    (hHσ : ∀ u ∈ contactArc μ σ, 0 < inner ℝ F.e₁ u) {c d g r : ℕ → ℤ × ℤ}
    (hc : c ∈ directedRays ω (contactArc μ ρ) 0) (hd : d ∈ directedRays ω (contactArc μ σ) 0)
    (hg : g ∈ rays ω 0) (hr : r ∈ rays ω 0) (hrd : IsDirectedIn (contactArc μ (-ρ)) r)
    (hgc : g ≠ c) {K : ℕ}
    (hKg : Planar.splitIndex g c + 2 ≤ K) (hKr : Planar.splitIndex r c + 2 ≤ K)
    (hdc : Agree K d c)
    (hside : (σ F.e₂ < ρ F.e₂ ∧ ∀ᶠ k in atTop, InSector F d c (g k)) ∨
      (ρ F.e₂ < σ F.e₂ ∧ ∀ᶠ k in atTop, InSector F c d (g k))) : False := by
  have hrc : r ≠ c := by
    rintro rfl
    obtain ⟨k, hk1, hk2⟩ := ((eventually_fst_neg hHρ hrd).and
      ((tendsto_fst_of_directed hpos hHρ hc).eventually (eventually_ge_atTop 0))).exists
    omega
  have hdne : d ≠ c := by
    rintro rfl
    rcases hside with ⟨h, -⟩ | ⟨h, -⟩
    · have := Continuity.below_of_lt hsmooth hσ hρ hHσ hHρ h hpos hd.1 hc.1 hd.2 hc.2
      exact below_irrefl _ this
    · have := Continuity.below_of_lt hsmooth hρ hσ hHρ hHσ h hpos hc.1 hd.1 hc.2 hd.2
      exact below_irrefl _ this
  have hd0 : d 0 = c 0 := hd.1.1.trans hc.1.1.symm
  have hsplit : K ≤ Planar.splitIndex d c := by
    obtain ⟨-, hne⟩ := Planar.splitIndex_spec hd0 hdne
    by_contra h
    exact hne (hdc _ (by omega))
  have hrange : ∀ {a b : ℕ → ℤ × ℤ}, ((a = d ∧ b = c) ∨ (a = c ∧ b = d)) →
      ∀ z ∈ range (line F a b), ∃ i, K ≤ i ∧ (z = F.R (d i) ∨ z = F.R (c i)) := by
    intro a b hab z hz
    have hspl : K ≤ Planar.splitIndex (F.R ∘ a) (F.R ∘ b) := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨-, hne⟩ := Planar.splitIndex_spec (g := F.R ∘ a) (h := F.R ∘ b)
          (by simp [hd0]) fun e => hdne (funext fun n => F.injective (congrFun e n))
        by_contra h
        exact hne (by simp [hdc _ (by omega : Planar.splitIndex (F.R ∘ a) (F.R ∘ b) + 1 ≤ K)])
      · obtain ⟨-, hne⟩ := Planar.splitIndex_spec (g := F.R ∘ a) (h := F.R ∘ b)
          (by simp [hd0]) fun e => hdne (funext fun n => F.injective (congrFun e n)).symm
        by_contra h
        exact hne (by simp [hdc _ (by omega : Planar.splitIndex (F.R ∘ a) (F.R ∘ b) + 1 ≤ K)])
    rcases Planar.mem_range_lineOfRays hz with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨i, by omega, Or.inl rfl⟩
    · exact ⟨i, by omega, Or.inr rfl⟩
    · exact ⟨i, by omega, Or.inr rfl⟩
    · exact ⟨i, by omega, Or.inl rfl⟩
  rcases hside with ⟨hlt, hin⟩ | ⟨hlt, hin⟩
  · obtain ⟨_, θ₂, θ₃, _, h23, h1, h2⟩ := Continuity.exists_cones hsmooth F hσ hρ hHσ hHρ hlt
    have hac := F.eventually_mem_slopeCone h1 hd.2
    have hbc := F.eventually_mem_slopeCone h2 hc.2
    obtain ⟨-, ⟨R₁, hR₁⟩, hJ⟩ := barrier_sides hpos hu hd.1 hc.1 h23 hac hbc
    have hrL : ∀ᶠ k in atTop, Planar.IsLeftOf (line F d c) (F.R (r k)) := by
      filter_upwards [eventually_fst_neg hHρ hrd, eventually_abs_add_abs_ge
        (tendsto_R_cofinite (F := F) (tendsto_cofinite_of_mem_rays hpos hr)) R₁] with k hk1 hk2
      exact hR₁ _ hk2 fun h => by have := h.1; omega
    exact false_of_sides hpos hu hc.1 hd.1 hg hr hgc hrc hKg hKr hdc
      (hrange (Or.inl ⟨rfl, rfl⟩)) hJ hin hrL
  · obtain ⟨_, θ₂, θ₃, _, h23, h1, h2⟩ := Continuity.exists_cones hsmooth F hρ hσ hHρ hHσ hlt
    have hac := F.eventually_mem_slopeCone h1 hc.2
    have hbc := F.eventually_mem_slopeCone h2 hd.2
    obtain ⟨-, ⟨R₁, hR₁⟩, hJ⟩ := barrier_sides hpos hu hc.1 hd.1 h23 hac hbc
    have hrL : ∀ᶠ k in atTop, Planar.IsLeftOf (line F c d) (F.R (r k)) := by
      filter_upwards [eventually_fst_neg hHρ hrd, eventually_abs_add_abs_ge
        (tendsto_R_cofinite (F := F) (tendsto_cofinite_of_mem_rays hpos hr)) R₁] with k hk1 hk2
      exact hR₁ _ hk2 fun h => by have := h.1; omega
    exact false_of_sides hpos hu hc.1 hd.1 hg hr hgc hrc hKg hKr hdc
      (hrange (Or.inr ⟨rfl, rfl⟩)) hJ hin hrL

end AhlbergHoffman.R418.Allrays
