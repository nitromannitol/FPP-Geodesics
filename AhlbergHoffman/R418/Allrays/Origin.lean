/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Allrays.Core

/-!
# Theorem `allrays` at the origin, pathwise

On a configuration satisfying `Allrays.Env` for deterministic data `Allrays.Data`:

* `Allrays.linear_of_env`: every ray from the origin has a Busemann function asymptotic to a
  supporting functional;
* `Allrays.realized_of_env`: every supporting functional is realized by a ray from the origin.
-/

@[expose] public section

open Filter Set Metric
open scoped Topology

namespace AhlbergHoffman.R418.Allrays

open Trap Crossing Sector

variable {μ : PlaneNorm} {ω : Config}

/-- A ray ending inside the sector of `a, b` is neither of them. -/
theorem ne_of_inSector {F : Frame} {a b g : ℕ → ℤ × ℤ}
    (hin : ∀ᶠ k in atTop, InSector F a b (g k)) : g ≠ a ∧ g ≠ b := by
  constructor
  · rintro rfl
    obtain ⟨k, hk1, hk2⟩ :=
      (hin.and (eventually_ge_atTop (Planar.splitIndex (F.R ∘ g) (F.R ∘ b) + 1))).exists
    apply Planar.IsRightOf.notMem_range hk1
    refine ⟨-((k - Planar.splitIndex (F.R ∘ g) (F.R ∘ b) : ℕ) : ℤ), ?_⟩
    rw [line, Planar.lineOfRays_neg _ _ (by omega)]
    simp only [Function.comp_apply]
    congr 2
    omega
  · rintro rfl
    obtain ⟨k, hk1, hk2⟩ :=
      (hin.and (eventually_ge_atTop (Planar.splitIndex (F.R ∘ a) (F.R ∘ g)))).exists
    apply Planar.IsRightOf.notMem_range hk1
    refine ⟨((k - Planar.splitIndex (F.R ∘ a) (F.R ∘ g) : ℕ) : ℤ), ?_⟩
    rw [line, Planar.lineOfRays_natCast]
    simp only [Function.comp_apply]
    congr 2
    omega

variable {Q : Set (Plane →L[ℝ] ℝ)} {Fq : (Plane →L[ℝ] ℝ) → Frame}
  {sp sm : (Plane →L[ℝ] ℝ) → ℕ → Plane →L[ℝ] ℝ} {Gs : (Plane →L[ℝ] ℝ) → ℤ × ℤ → ℕ → ℤ × ℤ}

/-- **Every ray from the origin has an asymptotically linear Busemann function.** -/
theorem linear_of_env (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x)
    (hD : Data μ Q Fq sp sm) (hE : Env μ Q sp sm Gs ω) {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω 0) :
    ∃ ρ, IsSupporting μ ρ ∧ BusemannLinearTo ω g ρ := by
  have hpos := hE.pos
  have hu := hE.unique
  obtain ⟨u, hug⟩ := dir_nonempty (tendsto_cofinite_of_mem_rays hpos hg)
  have hu1 : ‖u‖ = 1 := hug.1
  have hu0 : u ≠ 0 := fun h => by rw [h, norm_zero] at hu1; exact zero_ne_one hu1
  obtain ⟨ρ, hρu⟩ := Convex.exists_isSupportAt (μ := μ.1) μ.2 hu0
  have hρ : IsSupporting μ ρ := Convex.IsSupportAt.isSupporting μ.2 hu0 hρu
  have huρ : u ∈ contactArc μ ρ := Convex.mem_contactArc_of_isSupportAt hu1 hρu
  refine ⟨ρ, hρ, ?_⟩
  have hne : (contactArc μ ρ).Nonempty := ⟨u, huρ⟩
  by_cases hρQ : ρ ∈ Q
  · -- the prefix sandwich identifies `g` with `G_ρ(0)`
    set F := Fq ρ
    have hH := hD.frameQ ρ hρQ
    have hsc := hE.sec ρ hρQ
    suffices hgc : g = Gs ρ 0 by rw [hgc]; exact hsc.busemann 0
    by_contra hgc
    have hevp := Convex.eventually_contactArc_subset (μ := μ.1) hH F.norm_e₁ hne
      (hD.sp_lim ρ hρQ)
    have hevm := Convex.eventually_contactArc_subset (μ := μ.1) hH F.norm_e₁ hne
      (hD.sm_lim ρ hρQ)
    have hr := (hE.sec _ (hD.neg ρ hρQ)).mem 0
    set K := max (Planar.splitIndex g (Gs ρ 0)) (Planar.splitIndex (Gs (-ρ) 0) (Gs ρ 0)) + 2
    obtain ⟨n, hnp, hnm, hcp, hcm⟩ := (hevp.and (hevm.and ((hE.contp ρ hρQ K).and
      (hE.contm ρ hρQ K)))).exists
    have hsm := hD.supp _ (hD.sm_mem ρ hρQ n)
    have hsp := hD.supp _ (hD.sp_mem ρ hρQ n)
    have hsa := (hE.sec _ (hD.sm_mem ρ hρQ n)).mem 0
    have hsb := (hE.sec _ (hD.sp_mem ρ hρQ n)).mem 0
    have hc0 := hsc.mem 0
    have hin := inSector_of_mem_dir hsmooth hpos hu hsm hρ hsp hnm hH hnp (hD.sm_lt ρ hρQ n)
      (hD.sp_gt ρ hρQ n) hsa.1 hsb.1 hsa.2 hsb.2 hg hug huρ
    obtain ⟨_, θ₂, θ₃, _, h23, h1, h2⟩ := Continuity.exists_cones hsmooth F hsm hsp hnm hnp
      ((hD.sm_lt ρ hρQ n).trans (hD.sp_gt ρ hρQ n))
    have hgs := tendsto_fst_of_inSector hpos hu hsa.1 hsb.1 hg h23
      (F.eventually_mem_slopeCone h1 hsa.2) (F.eventually_mem_slopeCone h2 hsb.2) hin
    have has := tendsto_fst_of_directed hpos hnm hsa
    have hbs := tendsto_fst_of_directed hpos hnp hsb
    have hcs := tendsto_fst_of_directed hpos hH hc0
    have hab := Continuity.below_of_lt hsmooth hsm hsp hnm hnp
      ((hD.sm_lt ρ hρQ n).trans (hD.sp_gt ρ hρQ n)) hpos hsa.1 hsb.1 hsa.2 hsb.2
    obtain ⟨hga, hgb⟩ := ne_of_inSector hin
    obtain ⟨hag, hgb'⟩ := (eventually_isRightOf_iff_below hpos hu hsa.1 hsb.1 hg has hbs hgs hab
      hga hgb).1 hin
    have htot := Planar.eventuallyBelow_total_of_treeLike
      (F.isRay_comp (Glue.isRay_planar hpos hg.2)) (F.isRay_comp (Glue.isRay_planar hpos hc0.1.2))
      (by simp [hg.1, hc0.1.1]) (F.treeLike_comp (Glue.treeLike_of_mem_rays hu hg hc0.1))
      (fun e => hgc (funext fun k => F.injective (congrFun e k))) hgs hcs
    rcases htot with hgc' | hcg'
    · have hac := Continuity.below_of_lt hsmooth hsm hρ hnm hH (hD.sm_lt ρ hρQ n) hpos hsa.1
        hc0.1 hsa.2 hc0.2
      have hin' := (eventually_isRightOf_iff_below hpos hu hsa.1 hc0.1 hg has hcs hgs hac hga
        hgc).2 ⟨hag, hgc'⟩
      exact false_of_line hsmooth hpos hu hρ hsm hH hnm hc0 hsa hg hr.1 hr.2 hgc (K := K)
        (by omega) (by omega) hcm (Or.inl ⟨hD.sm_lt ρ hρQ n, hin'⟩)
    · have hcb := Continuity.below_of_lt hsmooth hρ hsp hH hnp (hD.sp_gt ρ hρQ n) hpos hc0.1
        hsb.1 hc0.2 hsb.2
      have hin' := (eventually_isRightOf_iff_below hpos hu hc0.1 hsb.1 hg hcs hbs hgs hcb hgc
        hgb).2 ⟨hcg', hgb'⟩
      exact false_of_line hsmooth hpos hu hρ hsp hH hnp hc0 hsb hg hr.1 hr.2 hgc (K := K)
        (by omega) (by omega) hcp (Or.inr ⟨hD.sp_gt ρ hρQ n, hin'⟩)
  · -- a singleton contact arc: Lemma `squeeze`
    have hS : contactArc μ ρ = {u} := by
      ext w
      refine ⟨fun hw => ?_, fun hw => by rw [hw]; exact huρ⟩
      by_contra hwu
      exact hρQ (hD.nontriv ρ hρ ⟨u, huρ, w, hw, Ne.symm hwu⟩)
    obtain ⟨F, hH⟩ := hD.frame ρ hρ
    obtain ⟨qm, hqmQ, hlm, hbm⟩ := exists_seq_below hD.dense hsmooth hρ hH
    obtain ⟨qp, hqpQ, hlp, hbp⟩ := exists_seq_above hD.dense hsmooth hρ hH
    have hevm := Convex.eventually_contactArc_subset (μ := μ.1) hH F.norm_e₁ hne hlm
    have hevp := Convex.eventually_contactArc_subset (μ := μ.1) hH F.norm_e₁ hne hlp
    refine linear_of_between hsmooth hpos hu hE.shape hD.supp hE.sec hS (hH u huρ) hqmQ hqpQ
      hlm hlp hbm hbp hg ?_
    filter_upwards [hevm, hevp] with n hnm hnp
    have hsa := (hE.sec _ (hqmQ n)).mem 0
    have hsb := (hE.sec _ (hqpQ n)).mem 0
    exact inSector_of_mem_dir hsmooth hpos hu (hD.supp _ (hqmQ n)) hρ (hD.supp _ (hqpQ n)) hnm hH
      hnp (hbm n) (hbp n) hsa.1 hsb.1 hsa.2 hsb.2 hg hug huρ

/-- **Every supporting functional is realized at the origin.** -/
theorem realized_of_env (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x)
    (hD : Data μ Q Fq sp sm) (hE : Env μ Q sp sm Gs ω) {ρ : Plane →L[ℝ] ℝ}
    (hρ : IsSupporting μ ρ) : ∃ h ∈ rays ω 0, BusemannLinearTo ω h ρ := by
  have hpos := hE.pos
  have hu := hE.unique
  by_cases hρQ : ρ ∈ Q
  · exact ⟨Gs ρ 0, ((hE.sec ρ hρQ).mem 0).1, (hE.sec ρ hρQ).busemann 0⟩
  obtain ⟨u, huρ⟩ := Convex.IsSupporting.contactArc_nonempty (μ := μ.1) hρ
  have hne : (contactArc μ ρ).Nonempty := ⟨u, huρ⟩
  have hS : contactArc μ ρ = {u} := by
    ext w
    refine ⟨fun hw => ?_, fun hw => by rw [hw]; exact huρ⟩
    by_contra hwu
    exact hρQ (hD.nontriv ρ hρ ⟨u, huρ, w, hw, Ne.symm hwu⟩)
  obtain ⟨F, hH⟩ := hD.frame ρ hρ
  obtain ⟨qm, hqmQ, hlm, hbm⟩ := exists_seq_below hD.dense hsmooth hρ hH
  obtain ⟨qp, hqpQ, hlp, hbp⟩ := exists_seq_above hD.dense hsmooth hρ hH
  have hevm := Convex.eventually_contactArc_subset (μ := μ.1) hH F.norm_e₁ hne hlm
  have hevp := Convex.eventually_contactArc_subset (μ := μ.1) hH F.norm_e₁ hne hlp
  have hcm : Tendsto (fun n => qm n F.e₂) atTop (𝓝 (ρ F.e₂)) :=
    ((continuous_eval_const F.e₂).tendsto ρ).comp hlm
  have hcp : Tendsto (fun n => qp n F.e₂) atTop (𝓝 (ρ F.e₂)) :=
    ((continuous_eval_const F.e₂).tendsto ρ).comp hlp
  -- a local limit of the rays `G_{qₙ⁻}(0)`
  have ha : ∀ n, Gs (qm n) 0 ∈ directedRays ω (contactArc μ (qm n)) 0 :=
    fun n => (hE.sec _ (hqmQ n)).mem 0
  have hb : ∀ n, Gs (qp n) 0 ∈ directedRays ω (contactArc μ (qp n)) 0 :=
    fun n => (hE.sec _ (hqpQ n)).mem 0
  obtain ⟨h, -, hcl⟩ := (isCompact_pathBox (0 : ℤ × ℤ)).exists_mapClusterPt (f := atTop)
    (u := fun n => Gs (qm n) 0)
    (tendsto_principal.2 (Eventually.of_forall fun n => mem_pathBox_of_mem_rays (ha n).1))
  have hclose : ∀ K, ∃ᶠ n in atTop, Agree K (Gs (qm n) 0) h :=
    fun K => frequently_agree_of_mapClusterPt hcl K
  have hh : h ∈ rays ω 0 := mem_rays_of_approx_rays fun k => by
    obtain ⟨n, hn⟩ := (hclose k).exists
    exact ⟨_, (ha n).1, hn⟩
  refine ⟨h, hh, linear_of_between hsmooth hpos hu hE.shape hD.supp hE.sec hS (hH u huρ) hqmQ
    hqpQ hlm hlp hbm hbp hh ?_⟩
  filter_upwards [hevm, hevp] with N hNm hNp
  have hsm := hD.supp _ (hqmQ N)
  have hsp := hD.supp _ (hqpQ N)
  obtain ⟨N', ⟨hN'm, hN'p⟩, h1, h2⟩ := ((hevm.and hevp).and
    ((hcm.eventually (lt_mem_nhds (hbm N))).and (hcp.eventually (gt_mem_nhds (hbp N))))).exists
  have hsm' := hD.supp _ (hqmQ N')
  have hsp' := hD.supp _ (hqpQ N')
  -- the closed sector of the pair `N'` contains `h`
  obtain ⟨_, θ₂, θ₃, _, h23, k1, k2⟩ := Continuity.exists_cones hsmooth F hsm' hsp' hN'm hN'p
    ((hbm N').trans (hbp N'))
  have hac := F.eventually_mem_slopeCone k1 (ha N').2
  have hbc := F.eventually_mem_slopeCone k2 (hb N').2
  obtain ⟨-, -, hJ⟩ := barrier_sides hpos hu (ha N').1 (hb N').1 h23 hac hbc
  have hL := (isLine_columnFinite_line hpos hu (ha N').1 (hb N').1 h23 hac hbc).1
  have hdin : ∀ᶠ n in atTop, ∀ᶠ k in atTop,
      InSector F (Gs (qm N') 0) (Gs (qp N') 0) (Gs (qm n) 0 k) := by
    filter_upwards [hevm, hcm.eventually (lt_mem_nhds (hbm N'))] with n hn1 hn2
    exact inSector_of_lt hsmooth hpos hu hsm' (hD.supp _ (hqmQ n)) hsp' hN'm hn1 hN'p hn2
      ((hbm n).trans (hbp N')) (ha N') (ha n) (hb N')
  have hweak := weak_between hu (ha N').1 (hb N').1 hh hL hJ (fun n => (ha n).1) hclose hdin
  rcases hweak with heq | heq | hin'
  · rw [heq]
    exact inSector_of_lt hsmooth hpos hu hsm hsm' hsp hNm hN'm hNp h1 ((hbm N').trans (hbp N))
      (ha N) (ha N') (hb N)
  · rw [heq]
    exact inSector_of_lt hsmooth hpos hu hsm hsp' hsp hNm hN'p hNp ((hbm N).trans (hbp N')) h2
      (ha N) (hb N') (hb N)
  · have hhs := tendsto_fst_of_inSector hpos hu (ha N').1 (hb N').1 hh h23 hac hbc hin'
    obtain ⟨hha', hhb'⟩ := ne_of_inSector hin'
    have has' := tendsto_fst_of_directed hpos hN'm (ha N')
    have hbs' := tendsto_fst_of_directed hpos hN'p (hb N')
    have has := tendsto_fst_of_directed hpos hNm (ha N)
    have hbs := tendsto_fst_of_directed hpos hNp (hb N)
    have hab' := Continuity.below_of_lt hsmooth hsm' hsp' hN'm hN'p ((hbm N').trans (hbp N'))
      hpos (ha N').1 (hb N').1 (ha N').2 (hb N').2
    obtain ⟨b1, b2⟩ := (eventually_isRightOf_iff_below hpos hu (ha N').1 (hb N').1 hh has' hbs'
      hhs hab' hha' hhb').1 hin'
    have b3 := Continuity.below_of_lt hsmooth hsm hsm' hNm hN'm h1 hpos (ha N).1 (ha N').1
      (ha N).2 (ha N').2
    have b4 := Continuity.below_of_lt hsmooth hsp' hsp hN'p hNp h2 hpos (hb N').1 (hb N).1
      (hb N').2 (hb N).2
    have hah := below_trans b3 b1
    have hhb := below_trans b2 b4
    exact (eventually_isRightOf_iff_below hpos hu (ha N).1 (hb N).1 hh has hbs hhs
      (below_trans hah hhb) (ne_of_below hah).symm (ne_of_below hhb)).2 ⟨hah, hhb⟩

end AhlbergHoffman.R418.Allrays
