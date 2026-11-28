/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.AnchoredExcessRedraw.TailSharingE0
public import AhlbergHoffman.A2.PartE.Route.ExcessBorel
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Ends.Measurable
public import AhlbergHoffman.A2.PartD.Route.Psi.Measurability
public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.Final

/-!
# Borel versions of the anchored cylinder event

Extend the selected coordinates measurably.
The cylinder containment is universally measurable by projection; choose a
Borel full event where it agrees with its Borel representative. The excess
is a countable supremum of the measurable cylinder excesses of `PartE`.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace AnchoredExcessRedrawAux

theorem nullMeasurableSet_cyl_subset_interval (P : Measure Config) [IsProbabilityMeasure P]
    {E L U : Config → Ray} (hE : Measurable E) (hL : Measurable L) (hU : Measurable U)
    (p : List Vertex) : NullMeasurableSet {ω | ∀ g ∈ PartD.cyl ω 0 p,
      PartD.EndsLE (E ω) (L ω) g ∧ PartD.EndsLE (E ω) g (U ω)} P := by
  classical
  have hc : MeasurableSet {v : Config × Ray | v.2 ∈ PartD.cyl v.1 0 p} := by
    have heq : {v : Config × Ray | v.2 ∈ PartD.cyl v.1 0 p} =
        {v : Config × Ray | v.2 ∈ rays v.1 0} ∩
          ⋂ i : ℕ, ⋂ hi : i < p.length, {v : Config × Ray | v.2 (i + 1) = p[i]} := by
      ext v
      simp only [PartD.cyl, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [heq]
    refine (PartD.measurableSet_setOf_mem_rays 0).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => ?_)
    exact measurableSet_eq_fun ((measurable_pi_apply (i + 1)).comp
      (measurable_snd : Measurable (Prod.snd : Config × Ray → Ray))) measurable_const
  have hl := PartD.measurableSet_endsLE_comp (hE.comp measurable_fst)
    (hL.comp measurable_fst) (measurable_snd : Measurable (Prod.snd : Config × Ray → Ray))
  have hu := PartD.measurableSet_endsLE_comp (hE.comp measurable_fst)
    (measurable_snd : Measurable (Prod.snd : Config × Ray → Ray)) (hU.comp measurable_fst)
  have hn := AhlbergHoffman.nullMeasurableSet_image_fst (hc.inter (hl.inter hu).compl) P
  convert hn.compl using 1
  ext ω
  simp only [mem_ofPred_eq, mem_compl_iff, mem_image, Prod.exists, exists_and_right,
    exists_eq_right, mem_inter_iff, Function.comp_apply, not_exists, not_and]
  apply forall_congr'
  intro g
  constructor
  · intro h hg hn
    exact hn (h hg).1 (h hg).2
  · intro h hg
    by_contra hn
    exact h hg (fun hl hu => hn ⟨hl, hu⟩)

end AnchoredExcessRedrawAux

theorem Route.F641 (hF605 : Stmt.F605) (hF214 : Stmt.F214) (hF222 : Stmt.F222)
    (hF213 : Stmt.F213) (hF604 : Stmt.F604) : Stmt.F641 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs w p q E₁cl hE₁cl
  classical
  have hI := AnchoredExcessRedrawAux.measurableSet_slope_domain hF213 hF214 P hP hμ hQ hJ
  obtain ⟨E, hE, hPE, D, hD, _, hdom, r, hr, hmr⟩ :=
    AnchoredExcessRedrawAux.exists_measurable_selection_on_domain hF604 hF605 P hP hμ hQ hC hJ hO w p
  obtain ⟨M, hM, hPM, hjoint⟩ := hF222 P hP hμ hQ hC hJ hO
  obtain ⟨r', hmr', hrr⟩ := (MeasurableEmbedding.subtype_coe hD).exists_measurable_extend hmr
    (fun _ => inferInstance)
  have hrr' (ω : Config) (hω : ω ∈ D) : r' ω = r ω := congrFun hrr ⟨ω, hω⟩
  let K := D ∩ M ∩ r' ⁻¹' (slopeSet P ∩ J.int μ)
  have hK : MeasurableSet K := (hD.inter hM).inter (hI.preimage hmr')
  let pair : K → M × ↥(slopeSet P ∩ J.int μ) := fun ω =>
    (⟨ω.val, ω.property.1.2⟩, ⟨r' ω, ω.property.2⟩)
  have hpair : Measurable pair := measurable_subtype_coe.subtype_mk.prodMk
    ((hmr'.comp measurable_subtype_coe).subtype_mk)
  have hgp : Measurable (fun ω : K => O.Gp (r' ω) ω) :=
    measurable_pi_iff.mpr fun x => ((hjoint x x).1.comp hpair)
  have hgm : Measurable (fun ω : K => O.Gm (r' ω) ω) :=
    measurable_pi_iff.mpr fun x => ((hjoint x x).2.1.comp hpair)
  obtain ⟨gp, hgp, hgpEq⟩ := (MeasurableEmbedding.subtype_coe hK).exists_measurable_extend hgp
    (fun _ => inferInstance)
  obtain ⟨gm, hgm, hgmEq⟩ := (MeasurableEmbedding.subtype_coe hK).exists_measurable_extend hgm
    (fun _ => inferInstance)
  obtain ⟨bp, hbp, hbpEq⟩ := (MeasurableEmbedding.subtype_coe hK).exists_measurable_extend
    ((hjoint w 0).2.2.1.comp hpair) (fun _ => inferInstance)
  obtain ⟨bm, hbm, hbmEq⟩ := (MeasurableEmbedding.subtype_coe hK).exists_measurable_extend
    ((hjoint w 0).2.2.2.1.comp hpair) (fun _ => inferInstance)
  have hcanL := (hC J.ρl (hQ.1 hJ.1)).1.1.1
  have hcanR := (hC J.rStar (hQ.1 (NonCoalescenceAux.rStar_mem_net hQ hJ.1))).1.1.1
  let A : Set Config := {ω | PartD.pathPrefix (gm ω w) p.length = p ∧
    p ≠ PartD.pathPrefix (gp ω w) p.length ∧
    p ≠ PartD.pathPrefix (C.G J.ρl ω w) p.length ∧
    2 * Ms < bp ω - bm ω ∧ 1 ≤ q.length ∧ (PartD.cyl ω 0 q).Nonempty ∧
    q ∉ [PartD.pathPrefix (gp ω 0) q.length, PartD.pathPrefix (gm ω 0) q.length,
      PartD.pathPrefix (C.G J.rStar ω 0) q.length]}
  have hpre (f : Config → Vertex → Ray) (hf : Measurable f) (x : Vertex) (a : List Vertex) :=
    PartD.codedRays_measurableSet_pathPrefix_eq (fun k =>
      (measurable_pi_apply k).comp ((measurable_pi_apply x).comp hf)) a
  have hA : MeasurableSet A := by
    have hne (f : Config → Vertex → Ray) (hf : Measurable f) (x : Vertex) (a : List Vertex) :
        MeasurableSet {ω | a ≠ PartD.pathPrefix (f ω x) a.length} := by
      convert (hpre f hf x a).compl using 1
      ext ω
      exact ne_comm
    have hlen : MeasurableSet {ω : Config | 1 ≤ q.length} := MeasurableSet.const _
    have hlist : MeasurableSet {ω | q ∉ [PartD.pathPrefix (gp ω 0) q.length,
        PartD.pathPrefix (gm ω 0) q.length, PartD.pathPrefix (C.G J.rStar ω 0) q.length]} := by
      convert (hne gp hgp 0 q).inter ((hne gm hgm 0 q).inter (hne (C.G J.rStar) hcanR 0 q)) using 1
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff, List.mem_cons, List.not_mem_nil, or_false, not_or]

    exact (hpre gm hgm w p).inter ((hne gp hgp w p).inter ((hne (C.G J.ρl) hcanL w p).inter
      ((measurableSet_lt measurable_const (hbp.sub hbm)).inter (hlen.inter
        ((PartD.measurableSet_cyl_nonempty 0 q).inter hlist)))))
  let S : Set Config := {ω | ∀ g ∈ PartD.cyl ω 0 q,
    PartD.EndsLE (C.G J.rStar ω 0) (gp ω 0) g ∧ PartD.EndsLE (C.G J.rStar ω 0) g (gm ω 0)}
  have hS : NullMeasurableSet S P := AnchoredExcessRedrawAux.nullMeasurableSet_cyl_subset_interval P
    ((measurable_pi_apply 0).comp hcanR) ((measurable_pi_apply 0).comp hgp)
    ((measurable_pi_apply 0).comp hgm) q
  obtain ⟨H, hH, hPH, hHgood⟩ := AnchoredExcessRedrawAux.exists_borel_full_predicate
    (show ∀ᵐ ω ∂P, ω ∈ toMeasurable P S ↔ ω ∈ S from hS.toMeasurable_ae_eq.mono (fun ω hh => Iff.of_eq hh))
  have hfull : P (E ∩ M ∩ H) = 1 := (mem_ae_iff_prob_eq_one ((hE.inter hM).inter hH)).1 (by
    filter_upwards [(mem_ae_iff_prob_eq_one hE).2 hPE, ae_iff.2 hPM,
      (mem_ae_iff_prob_eq_one hH).2 hPH] with ω he hm hh
    exact ⟨⟨he, hm⟩, hh⟩)
  have hkey (ω : Config) (hω : ω ∈ E ∩ M) :
      (∃ ρ, E₁cl ω ρ) ↔ ω ∈ K ∩ A ∩ S := by
    have hcoords (hk : ω ∈ K) : gp ω = O.Gp (r' ω) ω ∧ gm ω = O.Gm (r' ω) ω ∧
        bp ω = O.Bp (r' ω) ω w 0 ∧ bm ω = O.Bm (r' ω) ω w 0 :=
      ⟨congrFun hgpEq ⟨ω, hk⟩, congrFun hgmEq ⟨ω, hk⟩,
        congrFun hbpEq ⟨ω, hk⟩, congrFun hbmEq ⟨ω, hk⟩⟩
    constructor
    · rintro ⟨ρ, he₁⟩
      have he₁' := (hE₁cl ω ρ).1 he₁
      have hd := (hdom ω).2 ⟨hω.1, ρ, he₁'.1⟩
      have heqr : ρ = r' ω := (AnchoredExcessRedrawAux.rhoStar_unique he₁'.1 (hr ω hd)).trans (hrr' ω hd).symm
      subst ρ
      have hk : ω ∈ K := ⟨⟨hd, hω.2⟩, he₁'.2.1⟩
      obtain ⟨h1, h2, h3, h4⟩ := hcoords hk
      refine ⟨⟨hk, ?_⟩, ?_⟩
      · change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
        rw [h1, h2, h3, h4]
        exact ⟨he₁'.2.2.1, he₁'.2.2.2.1, he₁'.2.2.2.2.1, he₁'.2.2.2.2.2.1,
            he₁'.2.2.2.2.2.2.1, he₁'.2.2.2.2.2.2.2.1, he₁'.2.2.2.2.2.2.2.2.1⟩
      · intro g hg
        have hh := he₁'.2.2.2.2.2.2.2.2.2 hg
        simpa only [cutLE, h1, h2] using hh.2
    · rintro ⟨⟨hk, ha⟩, hs⟩
      obtain ⟨h1, h2, h3, h4⟩ := hcoords hk
      refine ⟨r' ω, (hE₁cl ω (r' ω)).2 ?_⟩
      refine ⟨?_, hk.2, ?_⟩
      · rw [hrr' ω hk.1.1]
        exact hr ω hk.1.1
      · have ha' := ha
        change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ at ha'
        rw [h1, h2, h3, h4] at ha'
        exact ⟨ha'.1, ha'.2.1, ha'.2.2.1, ha'.2.2.2.1, ha'.2.2.2.2.1,
          ha'.2.2.2.2.2.1, ha'.2.2.2.2.2.2, fun g hg =>
            ⟨hg.1, by simpa only [cutLE, h1, h2] using hs g hg⟩⟩
  have hmeas : MeasurableSet ((E ∩ M ∩ H) ∩ {ω | ∃ ρ, E₁cl ω ρ}) := by
    convert ((hE.inter hM).inter hH).inter ((hK.inter hA).inter (measurableSet_toMeasurable P S)) using 1
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hω, he₁⟩
      have hh := (hkey ω hω.1).1 he₁
      exact ⟨hω, hh.1, (hHgood ω hω.2).2 hh.2⟩
    · rintro ⟨hω, ha, hs⟩
      exact ⟨hω, (hkey ω hω.1).2 ⟨ha, (hHgood ω hω.2).1 hs⟩⟩
  refine ⟨E ∩ M ∩ H, (hE.inter hM).inter hH, hfull, hmeas, ?_⟩
  intro T hT
  have hPhi := (PartE.measurable_excessPsi_excessPhi_route hgp 0 q).2
  convert hmeas.inter (hT.preimage hPhi) using 1
  ext ω
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage]
  constructor
  · rintro ⟨hω, ρ, he₁, ht⟩
    have he₁' := (hE₁cl ω ρ).1 he₁
    have hd := (hdom ω).2 ⟨hω.1.1, ρ, he₁'.1⟩
    have heqr : ρ = r' ω := (AnchoredExcessRedrawAux.rhoStar_unique he₁'.1 (hr ω hd)).trans (hrr' ω hd).symm
    have hk : ω ∈ K := ⟨⟨hd, hω.1.2⟩, by simpa only [mem_preimage, ← heqr] using he₁'.2.1⟩
    have hg : gp ω = O.Gp ρ ω := by
      have hh : gp ω = O.Gp (r' ω) ω := congrFun hgpEq ⟨ω, hk⟩
      simpa only [← heqr] using hh
    exact ⟨⟨hω, ρ, he₁⟩, by simpa only [PartE.excessPhi, hg] using ht⟩
  · rintro ⟨⟨hω, ρ, he₁⟩, ht⟩
    have he₁' := (hE₁cl ω ρ).1 he₁
    have hd := (hdom ω).2 ⟨hω.1.1, ρ, he₁'.1⟩
    have heqr : ρ = r' ω := (AnchoredExcessRedrawAux.rhoStar_unique he₁'.1 (hr ω hd)).trans (hrr' ω hd).symm
    have hk : ω ∈ K := ⟨⟨hd, hω.1.2⟩, by simpa only [mem_preimage, ← heqr] using he₁'.2.1⟩
    have hg : gp ω = O.Gp ρ ω := by
      have hh : gp ω = O.Gp (r' ω) ω := congrFun hgpEq ⟨ω, hk⟩
      simpa only [← heqr] using hh
    exact ⟨hω, ρ, he₁, by simpa only [PartE.excessPhi, hg] using ht⟩

end AhlbergHoffman.A2.PartF
