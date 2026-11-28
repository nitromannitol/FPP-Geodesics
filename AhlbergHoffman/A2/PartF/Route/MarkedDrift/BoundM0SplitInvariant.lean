/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedDrift.BoundM0
public import AhlbergHoffman.A2.PartF.Route.MarkedDrift.BoundM0Measurable
public import AhlbergHoffman.A2.PartF.Stmt.MarkedCoalescence
public import AhlbergHoffman.A2.PartF.Stmt.VarParamCovariance

/-!
# Measurability and invariance of the marked divergence split

Compose the nearest parameters with the Borel
divergence sets. Transport their membership by the injective parameter change.
The alternative class satisfies the minus dichotomy.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedDriftAux

theorem nullMeasurable_marked_div_test {P : Measure Config} {μ : PlaneNorm} {C : Canon} {J : Chart}
    {O : OneSided} {Ms : ℝ} {Xb : Set (Config × Slope)} {D : MarkedVarData}
    {M : Measure (MarkedState D)} (hM : IsMarkedCurrent P μ J O Ms Xb D M)
    {E : Set Config} (hz : P Eᶜ = 0)
    (hB : MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧
      q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xb q.1 ∧ q.2.2 ∈ D.divPlus C J O q.1 q.2.1})
    (hρ : ∀ᵐ ξ : MarkedState D ∂M, ξ.ρ ∈ jumpSetIntPlus P μ J O Ms Xb ξ.ω)
    {f : MarkedState D → ℝ} (hf : AEMeasurable f M) :
    NullMeasurableSet {ξ : MarkedState D | f ξ ∈ D.divPlus C J O ξ.ω ξ.ρ} M := by
  have hc := MarkedCrossingAux.measurable_marked_coord D
  have hm := (hc.fst.aemeasurable.prodMk (hc.snd.fst.aemeasurable.prodMk hf)).nullMeasurableSet_preimage hB
  apply hm.congr
  filter_upwards [markedCurrent_ae_env hM (mem_ae_iff.mpr hz), hρ] with ξ hE hρξ
  apply propext
  change (ξ.ω ∈ E ∧ ξ.ρ ∈ jumpSetIntPlus P μ J O Ms Xb ξ.ω ∧ f ξ ∈ D.divPlus C J O ξ.ω ξ.ρ) ↔ _
  exact ⟨fun h => h.2.2, fun h => ⟨hE, hρξ, h⟩⟩

theorem splitPlus_eq_good_inter {P : Measure Config} {μ : PlaneNorm} {C : Canon} {J : Chart}
    {O : OneSided} {Ms : ℝ} {Xb : Set (Config × Slope)} {D : MarkedVarData} {G : MarkedArrows} :
    markedSplitPlus P μ C J O Ms Xb D G = markedGood P μ C J O Ms Xb D G ∩
      {ξ | sSup (varNodes C J O ξ.ω ξ.ρ ∩ Icc 0 ξ.t) ∈ D.divPlus C J O ξ.ω ξ.ρ ∧
        sInf (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ)) ∈ D.divPlus C J O ξ.ω ξ.ρ} := by
  ext ξ
  constructor
  · rintro ⟨hg, hl, hu, h₁, h₂⟩
    exact ⟨hg, h₁, h₂⟩
  · rintro ⟨hg, h₁, h₂⟩
    obtain ⟨hl, hu, _⟩ := hg.2
    exact ⟨hg, hl, hu, h₁, h₂⟩

theorem mem_divPlus_shift_iff {D : MarkedVarData} {C : Canon} {J : Chart} {O : OneSided}
    {ω : Config} {ρ : Slope} {z : Vertex}
    (hbound : varNodes C J O ω ρ ⊆ Icc 0 (D.L ω ρ))
    (hinj : InjOn (rParam (D.lAt ρ) (D.bAt ρ) ω z) (Icc 0 (D.L ω ρ)))
    (hdiv : rParam (D.lAt ρ) (D.bAt ρ) ω z '' D.divPlus C J O ω ρ =
      D.divPlus C J O (latticeShift z ω) ρ) {u : ℝ} (hu : u ∈ Icc 0 (D.L ω ρ)) :
    rParam (D.lAt ρ) (D.bAt ρ) ω z u ∈ D.divPlus C J O (latticeShift z ω) ρ ↔
      u ∈ D.divPlus C J O ω ρ := by
  rw [← hdiv]
  constructor
  · rintro ⟨v, hv, heq⟩
    exact hinj (hbound hv.1) hu heq ▸ hv
  · intro hu'
    exact mem_image_of_mem _ hu'

theorem splitPlus_translate_iff {P : Measure Config} {μ : PlaneNorm} {C : Canon} {J : Chart}
    {O : OneSided} {Ms : ℝ} {Xb : Set (Config × Slope)} {D : MarkedVarData} {G : MarkedArrows}
    (ξ η : MarkedState D) (z : Vertex) (hω : η.ω = latticeShift z ξ.ω) (hr : η.ρ = ξ.ρ)
    (ht : η.t = rParam (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.ω z ξ.t)
    (hgood : η ∈ markedGood P μ C J O Ms Xb D G ↔ ξ ∈ markedGood P μ C J O Ms Xb D G)
    (hbound : varNodes C J O ξ.ω ξ.ρ ⊆ Icc 0 (D.L ξ.ω ξ.ρ))
    (hinj : InjOn (rParam (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.ω z) (Icc 0 (D.L ξ.ω ξ.ρ)))
    (hlo : sSup (varNodes C J O (latticeShift z ξ.ω) ξ.ρ ∩
      Icc 0 (rParam (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.ω z ξ.t)) =
      rParam (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.ω z (sSup (varNodes C J O ξ.ω ξ.ρ ∩ Icc 0 ξ.t)))
    (hup : sInf (varNodes C J O (latticeShift z ξ.ω) ξ.ρ ∩
      Icc (rParam (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.ω z ξ.t) (D.L (latticeShift z ξ.ω) ξ.ρ)) =
      rParam (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.ω z (sInf (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ))))
    (hdiv : rParam (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.ω z '' D.divPlus C J O ξ.ω ξ.ρ =
      D.divPlus C J O (latticeShift z ξ.ω) ξ.ρ) :
    η ∈ markedSplitPlus P μ C J O Ms Xb D G ↔ ξ ∈ markedSplitPlus P μ C J O Ms Xb D G := by
  rw [splitPlus_eq_good_inter]
  change (η ∈ markedGood P μ C J O Ms Xb D G ∧ _) ↔ (ξ ∈ markedGood P μ C J O Ms Xb D G ∧ _)
  rw [hgood]
  by_cases hg : ξ ∈ markedGood P μ C J O Ms Xb D G
  · obtain ⟨hl, hu, _⟩ := hg.2
    obtain ⟨hlI, huI⟩ := nearest_parameters_mem ξ hl hu
    simp only [hg, true_and, mem_ofPred_eq]
    rw [hω, hr, ht, hlo, hup]
    exact and_congr (mem_divPlus_shift_iff hbound hinj hdiv hlI)
      (mem_divPlus_shift_iff hbound hinj hdiv huI)
  · simp only [hg, false_and]

end MarkedDriftAux

theorem Route.F835 (hF834 : Stmt.F834) (hF738 : Stmt.F738) (hF740 : Stmt.F740)
    (hF741 : Stmt.F741) (hF708 : Stmt.F708) (hF719 : Stmt.F719) (hF734 : Stmt.F734) : Stmt.F835 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM
  obtain ⟨_, hgood, hinv⟩ := hF834 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    hX hR hQ₀ Xb hXb hD hG hM
  obtain ⟨hlow, hupp, hρ⟩ := MarkedDriftAux.aemeasurable_marked_nearest hF738
    P hP hμ hQ hC hJ hO Ms Xb hXb.1 hD hM
  obtain ⟨E, _, hz, hdiv, _⟩ := hF740 P hP hμ hQ hC hJ hO Ms Xb hXb.1 D hD
  have hlowdiv := MarkedDriftAux.nullMeasurable_marked_div_test hM hz hdiv hρ hlow
  have huppdiv := MarkedDriftAux.nullMeasurable_marked_div_test hM hz hdiv hρ hupp
  have hplus : NullMeasurableSet (markedSplitPlus P μ C J O Ms Xb D G) M := by
    rw [MarkedDriftAux.splitPlus_eq_good_inter]
    exact hgood.inter (hlowdiv.inter huppdiv)
  have hminus : NullMeasurableSet (markedSplitMinus P μ C J O Ms Xb D G) M := hgood.diff hplus
  have hac : markedMeasure P μ J O Ms Xb D M ≪ M := Measure.restrict_le_self.absolutelyContinuous
  have hcov := ae_all_iff.mpr (fun z : Vertex => hF741 P hP hμ hQ hC hJ hO Ms Xb D hD z)
  have hbij := ae_all_iff.mpr (fun z : Vertex => hF719 P hP hμ hQ hC hJ hO Ms Xb D hD z)
  have hbound := hF708 P hP hμ hQ hC hJ hO Ms Xb D hD
  have hsplit : ∀ᵐ ξ : MarkedState D ∂(markedMeasure P μ J O Ms Xb D M),
      (markedStep D ξ ∈ markedSplitPlus P μ C J O Ms Xb D G ↔ ξ ∈ markedSplitPlus P μ C J O Ms Xb D G) ∧
      (markedBack D ξ ∈ markedSplitPlus P μ C J O Ms Xb D G ↔ ξ ∈ markedSplitPlus P μ C J O Ms Xb D G) := by
    filter_upwards [hinv, hac.ae_le (MarkedDriftAux.markedCurrent_ae_env hM hcov),
      hac.ae_le (MarkedDriftAux.markedCurrent_ae_env hM hbij),
      hac.ae_le (MarkedDriftAux.markedCurrent_ae_env hM hbound)] with ξ hgoodξ hcovξ hbijξ hboundξ
    have key (η : MarkedState D) (z : Vertex) (hω : η.ω = latticeShift z ξ.ω) (hr : η.ρ = ξ.ρ)
        (ht : η.t = rParam (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.ω z ξ.t)
        (hgoodη : η ∈ markedGood P μ C J O Ms Xb D G ↔ ξ ∈ markedGood P μ C J O Ms Xb D G) :
        η ∈ markedSplitPlus P μ C J O Ms Xb D G ↔ ξ ∈ markedSplitPlus P μ C J O Ms Xb D G := by
      by_cases hg : ξ ∈ markedGood P μ C J O Ms Xb D G
      · have hrho := hg.1.1.2.1
        have hcov' := hcovξ z ξ.ρ hrho ξ.t (Ioo_subset_Icc_self ξ.time_window)
        exact MarkedDriftAux.splitPlus_translate_iff ξ η z hω hr ht hgoodη
          (hboundξ ξ.ρ hrho).2.1 (hbijξ z ξ.ρ hrho).2.1.injOn hcov'.1 hcov'.2.1 hcov'.2.2.1
      · constructor
        · intro h
          exact (hg (hgoodη.mp h.1)).elim
        · intro h
          exact (hg h.1).elim
    constructor
    · by_cases hT : Cur.TransAt (D.lAt ξ.ρ) (D.bAt ξ.ρ)
          (crossingPredecessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state).q ξ.ω ξ.t
      · have hη : markedStep D ξ = ⟨ξ.ρ, translateState
            (crossingPredecessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state).q ξ.state
            (crossingPredecessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state).i hT
            (crossingPredecessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state).outgoing⟩ :=
          congrArg (MarkedState.mk ξ.ρ) (translatedPredecessor_of hT)
        exact key (markedStep D ξ) _ (by rw [hη]; rfl) rfl (by rw [hη]; rfl) hgoodξ.1
      · have heq : markedStep D ξ = ξ := congrArg (MarkedState.mk ξ.ρ) (translatedPredecessor_of_not hT)
        rw [heq]
    · by_cases hT : Cur.TransAt (D.lAt ξ.ρ) (D.bAt ξ.ρ)
          (crossingSuccessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state).q ξ.ω ξ.t
      · have hη : markedBack D ξ = ⟨ξ.ρ, translateState
            (crossingSuccessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state).q ξ.state
            (crossingSuccessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state).i hT
            (crossingSuccessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state).outgoing⟩ :=
          congrArg (MarkedState.mk ξ.ρ) (translatedSuccessor_of hT)
        exact key (markedBack D ξ) _ (by rw [hη]; rfl) rfl (by rw [hη]; rfl) hgoodξ.2
      · have heq : markedBack D ξ = ξ := congrArg (MarkedState.mk ξ.ρ) (translatedSuccessor_of_not hT)
        rw [heq]
  refine ⟨?_, ?_⟩
  · intro ι
    cases ι
    · refine ⟨hminus, ?_⟩
      filter_upwards [hinv, hsplit] with ξ hi hs
      exact ⟨and_congr hi.1 (not_congr hs.1), and_congr hi.2 (not_congr hs.2)⟩
    · exact ⟨hplus, hsplit⟩
  · have hd := hF734 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ Xb
      (hXb.2.1.trans palmIntPlusRec_subset) D hD
    filter_upwards [hac.ae_le (MarkedDriftAux.markedCurrent_ae_env hM hd)] with ξ hdξ
    intro hξ hl hu
    have hg := hξ.1
    rcases hdξ ξ.ρ hg.1.1.2.1 ξ.t (Ioo_subset_Icc_self ξ.time_window) hl hu with h | h
    · exact (hξ.2 ⟨hg, hl, hu, h (by simp), h (by simp)⟩).elim
    · exact ⟨h (by simp), h (by simp)⟩

end AhlbergHoffman.A2.PartF
