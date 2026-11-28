/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.SPreservesMVarMeasurable
public import AhlbergHoffman.A2.PartF.Stmt.VarParam

/-!
# Preservation of the marked crossing measure

Construct the marked level measure, use the invariance of the slice measure
on its four outgoing partitions, and transfer the result to the current.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour MarkedCrossingAux

theorem Route.F805 (hF534 : Stmt.F534) (hF742 : Stmt.F742) (hF743 : Stmt.F743)
    (hF714 : Stmt.F714) (hF725 : Stmt.F725) (hF726 : Stmt.F726) (hF804 : Stmt.F804) : Stmt.F805 := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
    H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD M hM
  classical
  rcases isEmpty_or_nonempty (MarkedState D) with hEmpty | hNonempty
  · let : IsEmpty (MarkedState D) := hEmpty
    have hs : markedStep D = id := funext fun ξ => isEmptyElim ξ
    have hb : markedBack D = id := funext fun ξ => isEmptyElim ξ
    rw [hs, hb]
    exact ⟨measurable_id.aemeasurable, measurable_id.aemeasurable, Measure.map_id, Measure.map_id⟩
  let : Nonempty (MarkedState D) := hNonempty
  obtain ⟨ν, hν⟩ := exists_markedLevelMeasure hF534 hF742 P hP hμ hQ hC hJ hO Ms Xb hXb.1 D hD
  obtain ⟨E₁, hm₁, hz₁, hW₁, _, hprof₁, hm₁'⟩ := hF742 P hP hμ hQ hC hJ hO Ms Xb hXb.1 D hD
  obtain ⟨E₂, hm₂, hz₂, _, _, hr₂, hgood₂⟩ := hF743 P hP hμ hQ hC hJ hO Ms Xb hXb.1 D hD
  have hE₁ : ∀ᵐ ω ∂P, ω ∈ E₁ := mem_ae_iff.mpr hz₁
  have hE₂ : ∀ᵐ ω ∂P, ω ∈ E₂ := mem_ae_iff.mpr hz₂
  have htrans := ae_all_iff.mpr (fun z : Vertex => hF725 P hP hμ hQ hC hJ hO Ms Xb D hD z)
  obtain ⟨E, hEfull, hEm, hEsub⟩ := (hE₁.and (hE₂.and htrans)).exists_measurable_mem
  let W : Set (Config × Slope × ℝ) := {q | q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xb q.1 ∧
    0 < q.2.2 ∧ q.2.2 < D.L q.1 q.2.1}
  have hW : MeasurableSet W := by
    convert hW₁.inter (hEm.preimage measurable_fst) using 1
    ext q
    simp only [W, mem_ofPred_eq, mem_inter_iff, mem_preimage]
    exact ⟨fun h => ⟨⟨(hEsub q.1 h.1).1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  have hw (q : Config × Slope × ℝ) (hq : q ∈ W) : q.2.2 ∈ Ioo 0 (D.L q.1 q.2.1) := hq.2.2
  let a : W → {q : Config × Slope × ℝ // q.1 ∈ E₁ ∧
      q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xb q.1 ∧ 0 < q.2.2 ∧ q.2.2 < D.L q.1 q.2.1} :=
    fun q => ⟨q, (hEsub q.1.1 q.2.1).1, q.2.2⟩
  let b : W → {q : Config × Slope × ℝ // q.1 ∈ E₂ ∧
      q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xb q.1 ∧ q.2.2 ∈ Icc 0 (D.L q.1 q.2.1)} :=
    fun q => ⟨q, (hEsub q.1.1 q.2.1).2.1, q.2.2.1, q.2.2.2.1.le, q.2.2.2.2.le⟩
  have ham : Measurable a := measurable_subtype_coe.subtype_mk
  have hbm : Measurable b := measurable_subtype_coe.subtype_mk
  have hprof x : Measurable (fun q : W => Profile (D.bAt q.1.2.1) q.1.1 q.1.2.2 x) := (hprof₁ x).comp ham
  have hr z : Measurable (fun q : W => rParam (D.lAt q.1.2.1) (D.bAt q.1.2.1) q.1.1 z q.1.2.2) := (hr₂ z).comp hbm
  have hm z : Measurable (fun q : W => mShift (D.bAt q.1.2.1) q.1.1 z q.1.2.2) := (hm₁' z).comp ham
  have hout i := measurableSet_markedLevelOut hW hprof i
  have hMlift : markedLevelCurrent hw ν = M := by
    apply markedLevelCurrent_eq hν hw hout _ hM
    filter_upwards [hEfull] with ω hω
    intro ρ hρ t
    exact ⟨fun h => h.2.2, fun ht => ⟨hω, hρ, ht⟩⟩
  let G : Set MarkedLevel := {p | (p.1, p.2.1, p.2.2.1) ∈ W ∧ p.2.2.1 ∈ D.goodTimes p.1 p.2.1}
  have hG : MeasurableSet G := by
    have hB : MeasurableSet {q : Config × Slope × ℝ | q ∈ W ∧ q.2.2 ∈ D.goodTimes q.1 q.2.1} := by
      convert hgood₂.inter (hEm.preimage measurable_fst) using 1
      ext q
      simp only [W, mem_ofPred_eq, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨⟨he, hρ, ht⟩, hg⟩
        exact ⟨⟨(hEsub q.1 he).2.1, hρ, ht.1, ht.2, hg⟩, he⟩
      · rintro ⟨⟨_, hρ, hlo, hhi, hg⟩, he⟩
        exact ⟨⟨he, hρ, hlo, hhi⟩, hg⟩
    exact hB.preimage (by fun_prop)
  have hGfull : ∀ᵐ p ∂ν, p ∈ G := by
    apply ae_markedLevel_of_fibre hν hG
    filter_upwards [hEfull, hF714 P hP hμ hQ hC hJ hO Ms Xb D hD] with ω hω ht
    intro ρ hρ
    have hgood : ∀ᵐ t ∂volume.restrict (Ioo 0 (D.L ω ρ)), t ∈ D.goodTimes ω ρ := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      apply ae_iff.mpr
      have he : {t : ℝ | ¬ (t ∈ Ioo 0 (D.L ω ρ) → t ∈ D.goodTimes ω ρ)} =
          Ioo 0 (D.L ω ρ) \ D.goodTimes ω ρ := by
        ext t
        simp only [mem_ofPred_eq, not_imp, Set.mem_sdiff]
      rw [he]
      exact (ht ρ hρ).1
    have hprod : ∀ᵐ p ∂(volume.prod volume).restrict (Ioo 0 (D.L ω ρ) ×ˢ (univ : Set ℝ)),
        p.1 ∈ D.goodTimes ω ρ := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
      exact (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioo 0 (D.L ω ρ))) (ν := (volume : Measure ℝ))).ae hgood
    filter_upwards [hprod, ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with p hp hwin
    exact ⟨⟨hω, hρ, hwin.1⟩, hp⟩
  let U : Set (MarkedState D) := {ξ | ξ.q = 0 ∧ (ξ.ω, ξ.ρ, ξ.t, ξ.s) ∈ G}
  have hcD := measurable_marked_coord D
  have hU : MeasurableSet U :=
    (measurableSet_eq_fun hcD.snd.snd.snd.snd.fst measurable_const).inter
      (hG.preimage (hcD.fst.prodMk (hcD.snd.fst.prodMk
        (hcD.snd.snd.fst.prodMk hcD.snd.snd.snd.fst))))
  have hUfull : ∀ᵐ ξ ∂M, ξ ∈ U := by
    rw [← hMlift]
    apply ae_markedLevelCurrent hw ν hout hU
    filter_upwards [hGfull] with p hp
    intro i hi
    exact ⟨rfl, hp⟩
  have hSigma : markedMeasure P μ J O Ms Xb D M = M := by
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [hUfull] with ξ hξ
    exact ⟨hξ.1, hξ.2.1.2.1, hξ.2.2⟩
  let c : U → W := fun ξ => ⟨(ξ.1.ω, ξ.1.ρ, ξ.1.t), ξ.2.2.1⟩
  have hcm : Measurable c := ((hcD.fst.prodMk (hcD.snd.fst.prodMk hcD.snd.snd.fst)).comp
    measurable_subtype_coe).subtype_mk
  have hprofU x := (hprof x).comp hcm
  have hrU z := (hr z).comp hcm
  have hmU z := (hm z).comp hcm
  have htransU (ξ : U) (z : Vertex) : Cur.TransAt (D.lAt ξ.1.ρ) (D.bAt ξ.1.ρ) z ξ.1.ω ξ.1.t :=
    (hEsub ξ.1.ω ξ.2.2.1.1).2.2 z ξ.1.ρ ξ.2.2.1.2.1 ξ.1.t ξ.2.2.2
  let pr : U → Vertex × Fin 4 := fun ξ => predData (Profile (D.bAt ξ.1.ρ) ξ.1.ω ξ.1.t) ξ.1.s (ξ.1.q, ξ.1.i)
  let su : U → Vertex × Fin 4 := fun ξ => succData (Profile (D.bAt ξ.1.ρ) ξ.1.ω ξ.1.t) ξ.1.s (ξ.1.q, ξ.1.i)
  have hcoord := hcD.comp (measurable_subtype_coe (p := fun ξ => ξ ∈ U))
  have hdata := measurable_profile_crossing_data
    (fun ξ : U => Profile (D.bAt ξ.1.ρ) ξ.1.ω ξ.1.t) (fun ξ => ξ.1.s) (fun ξ => (ξ.1.q, ξ.1.i))
    hprofU hcoord.snd.snd.snd.fst hcoord.snd.snd.snd.snd
  have hsU : Measurable (fun ξ : U => markedStep D ξ) := by
    apply measurable_marked_translation hprofU hrU hmU (markedStep D)
      (fun ξ => (pr ξ).1) (fun ξ => (pr ξ).2) hdata.1.fst hdata.1.snd
    intro ξ
    change MarkedState.coord ⟨ξ.1.ρ, translatedPredecessor (D.lAt ξ.1.ρ) (D.bAt ξ.1.ρ) ξ.1.state⟩ = _
    rw [translatedPredecessor_of (htransU ξ (pr ξ).1)]
    rfl
  have hbU : Measurable (fun ξ : U => markedBack D ξ) := by
    apply measurable_marked_translation hprofU hrU hmU (markedBack D)
      (fun ξ => (su ξ).1) (fun ξ => (su ξ).2) hdata.2.fst hdata.2.snd
    intro ξ
    change MarkedState.coord ⟨ξ.1.ρ, translatedSuccessor (D.lAt ξ.1.ρ) (D.bAt ξ.1.ρ) ξ.1.state⟩ = _
    rw [translatedSuccessor_of (htransU ξ (su ξ).1)]
    rfl
  have hs : AEMeasurable (markedStep D) M := aemeasurable_of_full_subtype hU hUfull hsU
  have hb : AEMeasurable (markedBack D) M := aemeasurable_of_full_subtype hU hUfull hbU
  obtain ⟨T, hTm, hTeq⟩ := (MeasurableEmbedding.subtype_coe hU).exists_measurable_extend hbU
    (fun _ => hNonempty)
  have hTae : T =ᵐ[M] markedBack D := by
    filter_upwards [hUfull] with ξ hξ
    exact congrFun hTeq ⟨ξ, hξ⟩
  have hΦ := fun i : Fin 4 => markedLevelShift_preserving hF742 hF743 hF726
    P hP hμ hQ hC hJ hO Ms Xb hXb.1 D hD ν hν (step i)
  have hWfull : ∀ᵐ p ∂ν, (p.1, p.2.1, p.2.2.1) ∈ W := hGfull.mono fun _ h => h.1
  have hshiftfull := ae_all_iff.mpr (fun i : Fin 4 => ae_of_ae_map (hΦ i).1
    (by rw [(hΦ i).2]; exact hWfull))
  have hTmap : M.map T = M := by
    rw [← hMlift]
    apply markedLevelCurrent_map_back hw hout (measurableSet_markedLevel_partitions hW hprof) ν hΦ T hTm
    filter_upwards [hGfull, hshiftfull] with p hp hshift
    refine ⟨hp.1, fun i => ⟨?_, hshift i, ?_⟩⟩
    · exact (hEsub p.1 hp.1.1).2.2 (step i) p.2.1 hp.1.2.1 p.2.2.1 hp.2
    · intro ho
      exact congrFun hTeq ⟨markedLevelState hw i ⟨p, ho⟩, rfl, hp⟩
  have hbmap : M.map (markedBack D) = M := (Measure.map_congr hTae).symm.trans hTmap
  have hinv := hF804 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  rw [hSigma] at hinv
  have hsmap : M.map (markedStep D) = M := by
    calc M.map (markedStep D) = (M.map (markedBack D)).map (markedStep D) := by rw [hbmap]
         _ = M.map (markedStep D ∘ markedBack D) := AEMeasurable.map_map_of_aemeasurable (hbmap.symm ▸ hs) hb
         _ = M.map id := Measure.map_congr (hinv.mono fun _ h => h.2.2.2)
         _ = M := Measure.map_id
  rw [hSigma]
  exact ⟨hs, hb, hsmap, hbmap⟩

end AhlbergHoffman.A2.PartF
