/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.FluxIdentityCurrent

/-!
# Full support of the marked section

Helpers for the marked flux identity. Null sets of times have zero cell current;
full good times and countable slope fibres identify the marked measure with its current.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedCrossingAux

/-- A fixed-environment cell current is supported on the reference cell. -/
theorem currentMeasure_dirac_ae_cell (L : Config → ℝ) (B : Config → ℝ → Cocycle) (ω : Config) :
    ∀ᵐ ξ ∂currentMeasure (Measure.dirac ω) L B, ξ.q = 0 := by
  apply ae_iff.mpr
  have hm : MeasurableSet {ξ : CrossingState L B | ¬ξ.q = 0} :=
    (measurableSet_eq_fun CrossingState.coord_measurable.snd.snd.snd.fst measurable_const).compl
  rw [currentMeasure_dirac_apply L B ω hm]
  apply Finset.sum_eq_zero
  intro i hi
  have he : pull (L := L) (B := B) i {ξ | ¬ ξ.q = 0} = ∅ := by
    ext p
    simp only [mem_pull, mem_ofPred_eq, mem_empty_iff_false]
    constructor
    · rintro ⟨hp, hn⟩
      exact hn rfl
    · exact False.elim
  rw [he, measure_empty]

/-- Null sets of times remain null for the cell current, including arbitrary global data. -/
theorem currentMeasure_dirac_time_null (L : Config → ℝ) (B : Config → ℝ → Cocycle) (ω : Config)
    {N : Set ℝ} (hN : MeasurableSet N) (hz : volume N = 0) :
    currentMeasure (Measure.dirac ω) L B {ξ | ξ.t ∈ N} = 0 := by
  have hm : MeasurableSet {ξ : CrossingState L B | ξ.t ∈ N} :=
    hN.preimage CrossingState.coord_measurable.snd.fst
  rw [currentMeasure_dirac_apply L B ω hm]
  apply Finset.sum_eq_zero
  intro i hi
  apply le_antisymm _ (zero_le)
  calc levelMeasure (Measure.dirac ω) L (pull i {ξ | ξ.t ∈ N}) ≤
      levelMeasure (Measure.dirac ω) L {p | p.2.1 ∈ N} := by
        apply measure_mono
        rintro p hp
        obtain ⟨hout, ht⟩ := mem_pull.mp hp
        exact ht
       _ = 0 := by
        rw [levelMeasure_dirac_apply]
        have hprod : ((volume : Measure ℝ).prod volume) (N ×ˢ (univ : Set ℝ)) = 0 := by
          rw [Measure.prod_prod, hz, zero_mul]
        apply le_antisymm _ (zero_le)
        have hsub : Prod.mk ω ⁻¹' {p : LevelBase | p.2.1 ∈ N} ⊆
            N ×ˢ (univ : Set ℝ) := fun p hp => ⟨hp, mem_univ _⟩
        exact (Measure.restrict_le_self _).trans ((measure_mono hsub).trans hprod.le)

/-- If good times have full Lebesgue measure, the marked fibre is supported on the marked section. -/
theorem markedKernel_compl_sigma {P : Measure Config} {μ : PlaneNorm} {J : Chart} {O : OneSided}
    {Ms : ℝ} {Xb : Set (Config × Slope)} {D : MarkedVarData} {ω : Config}
    [Countable (jumpSetIntPlus P μ J O Ms Xb ω)]
    (hgood : ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω,
      volume (Ioo 0 (D.L ω ρ) \ D.goodTimes ω ρ) = 0) :
    markedKernel P μ J O Ms Xb D ω (markedSigma P μ J O Ms Xb D)ᶜ = 0 := by
  unfold markedKernel
  rw [Measure.sum_apply_of_countable]
  apply ENNReal.tsum_eq_zero.mpr
  intro ρ
  let N := toMeasurable volume (Ioo 0 (D.L ω ρ) \ D.goodTimes ω ρ)
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hz : volume N = 0 := by
    change volume (toMeasurable volume _) = 0
    rw [measure_toMeasurable, hgood ρ ρ.2]
  let U : Set (MarkedState D) := {ξ | ξ.ω = ω ∧ ξ.ρ = ρ ∧ ξ.q = 0 ∧ ξ.t ∉ N}
  have hc := measurable_marked_coord D
  have hU : MeasurableSet U :=
    (measurableSet_eq_fun hc.fst measurable_const).inter
      ((measurableSet_eq_fun hc.snd.fst measurable_const).inter
        ((measurableSet_eq_fun hc.snd.snd.snd.snd.fst measurable_const).inter
          (hN.preimage hc.snd.snd.fst).compl))
  have hsub : U ⊆ markedSigma P μ J O Ms Xb D := by
    intro ξ hξ
    obtain ⟨he, hr, hq, ht⟩ := hξ
    refine ⟨hq, ?_, ?_⟩
    · simpa only [he, hr] using ρ.2
    · rw [he, hr]
      by_contra hbad
      have hw := ξ.time_window
      rw [he, hr] at hw
      exact ht (subset_toMeasurable volume _ ⟨hw, hbad⟩)
  apply measure_mono_null (compl_subset_compl.mpr hsub)
  rw [Measure.map_apply (measurable_marked_mk D ρ) hU.compl]
  apply ae_iff.mp
  have hω : ∀ᵐ ξ ∂currentMeasure (Measure.dirac ω) (D.lAt ρ) (D.bAt ρ), ξ.ω = ω := by
    apply ae_iff.mpr
    exact currentMeasure_dirac_env_zero _ _ ω (measurableSet_singleton ω).compl (by simp)
  have ht : ∀ᵐ ξ ∂currentMeasure (Measure.dirac ω) (D.lAt ρ) (D.bAt ρ), ξ.t ∉ N := by
    apply ae_iff.mpr
    simpa only [not_not] using currentMeasure_dirac_time_null (D.lAt ρ) (D.bAt ρ) ω hN hz
  filter_upwards [hω, currentMeasure_dirac_ae_cell (D.lAt ρ) (D.bAt ρ) ω, ht] with ξ he hq ht
  exact ⟨he, rfl, hq, ht⟩

/-- The full-time property identifies the restricted marked measure with the current. -/
theorem markedMeasure_eq_current {P : Measure Config} {μ : PlaneNorm} {J : Chart} {O : OneSided}
    {Ms : ℝ} {Xb : Set (Config × Slope)} {D : MarkedVarData} {M : Measure (MarkedState D)}
    (hM : IsMarkedCurrent P μ J O Ms Xb D M)
    (hm : ∀ A, MeasurableSet A →
      AEMeasurable (fun ω => markedKernel P μ J O Ms Xb D ω A) P)
    (hσ : NullMeasurableSet (markedSigma P μ J O Ms Xb D) M)
    (hcount : ∀ᵐ ω ∂P, (jumpSetIntPlus P μ J O Ms Xb ω).Countable)
    (hgood : ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω,
      volume (Ioo 0 (D.L ω ρ) \ D.goodTimes ω ρ) = 0) :
    markedMeasure P μ J O Ms Xb D M = M := by
  apply Measure.restrict_eq_self_of_ae_mem
  apply mem_ae_iff.mpr
  change M (markedSigma P μ J O Ms Xb D)ᶜ = 0
  rw [measure_lintegral_nullMeasurable hm hM hσ.compl]
  rw [← lintegral_zero (μ := P)]
  apply lintegral_congr_ae
  filter_upwards [hcount, hgood] with ω hc hg
  let := hc.to_subtype
  exact markedKernel_compl_sigma hg

end MarkedCrossingAux

/-- The Borel enumeration gives countability for the marked subfamily. -/
theorem MarkedCrossingAux.ae_countable_marked_slopes (hF534 : Stmt.F534) :
    ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
      {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
      {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
      (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xb : Set (Config × Slope)),
      ∀ᵐ ω ∂P, (jumpSetIntPlus P μ J O Ms Xb ω).Countable := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO Ms Xb
  obtain ⟨Ω, dom, r, _, hΩ, _, _, he⟩ := hF534 P hP hμ hQ hC hJ hO
  filter_upwards [hΩ] with ω hω
  apply (Set.countable_range (fun m => r m ω)).mono
  intro ρ hρ
  have hh := jumpSetIntPlus_subset_jumpSet P μ J O Ms Xb ω hρ
  rw [(he ω hω).1] at hh
  obtain ⟨m, _, hm⟩ := hh
  exact ⟨m, hm⟩

end AhlbergHoffman.A2.PartF
