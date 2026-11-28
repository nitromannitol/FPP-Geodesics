/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.SPreservesMVarTransport

/-! # Reference occurrences over marked level coordinates -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour
namespace MarkedCrossingAux

/-- Outgoing reference occurrences in a parameter window. -/
def markedLevelOut (D : MarkedVarData) (W : Set (Config × Slope × ℝ)) (i : Fin 4) : Set MarkedLevel :=
  {p | (p.1, p.2.1, p.2.2.1) ∈ W ∧
    (∀ x, Profile (D.bAt p.2.1) p.1 p.2.2.1 x ≠ p.2.2.2) ∧
    IsOutgoing (Profile (D.bAt p.2.1) p.1 p.2.2.1) p.2.2.2 0 i}

/-- Joint profiles on a Borel window make its outgoing occurrences Borel. -/
theorem measurableSet_markedLevelOut {D : MarkedVarData} {W : Set (Config × Slope × ℝ)}
    (hW : MeasurableSet W)
    (hprof : ∀ x : Vertex, Measurable (fun q : W => Profile (D.bAt q.1.2.1) q.1.1 q.1.2.2 x))
    (i : Fin 4) : MeasurableSet (markedLevelOut D W i) := by
  choose v hvm hveq using fun x => (MeasurableEmbedding.subtype_coe hW).exists_measurable_extend
    (hprof x) (fun _ => (inferInstance : Nonempty ℝ))
  let f : Config × Slope × ℝ → Vertex → ℝ := fun q x => v x q
  have hfeq (q : W) : f q = Profile (D.bAt q.1.2.1) q.1.1 q.1.2.2 := by
    funext x
    exact congrFun (hveq x) q
  let a : MarkedLevel → (Config × Slope) × (ℝ × ℝ) := fun p => ((p.1, p.2.1), p.2.2)
  have hA := (measurableSet_outgoingCoordinateSet hW hvm MeasurableSet.univ i).preimage
    (show Measurable a by fun_prop)
  convert hA using 1
  ext p
  by_cases hp : (p.1, p.2.1, p.2.2.1) ∈ W
  · simp only [markedLevelOut, outgoingCoordinateSet, a, mem_ofPred_eq, mem_preimage, hp, true_and,
      mem_univ, and_true]
    rw [← hfeq ⟨_, hp⟩]
  · simp only [markedLevelOut, outgoingCoordinateSet, a, mem_ofPred_eq, mem_preimage, hp, false_and]

/-- The reference state belonging to an outgoing marked level occurrence. -/
def markedLevelState {D : MarkedVarData} {W : Set (Config × Slope × ℝ)}
    (hwindow : ∀ q ∈ W, q.2.2 ∈ Ioo 0 (D.L q.1 q.2.1)) (i : Fin 4)
    (p : markedLevelOut D W i) : MarkedState D :=
  ⟨p.1.2.1, {
    ω := p.1.1
    t := p.1.2.2.1
    s := p.1.2.2.2
    q := 0
    i := i
    time_window := hwindow _ p.2.1
    regular := fun ⟨x, hx⟩ => p.2.2.1 x hx
    outgoing := p.2.2.2 }⟩

/-- The constructor of reference states is measurable in level coordinates. -/
theorem measurable_markedLevelState {D : MarkedVarData} {W : Set (Config × Slope × ℝ)}
    (hw : ∀ q ∈ W, q.2.2 ∈ Ioo 0 (D.L q.1 q.2.1)) (i : Fin 4) :
    Measurable (markedLevelState hw i) := by
  apply measurable_comap_iff.mpr
  change Measurable (fun p : markedLevelOut D W i =>
    (p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2, (0 : Vertex), i))
  fun_prop

/-- The measure on states obtained by summing the four outgoing occurrences. -/
noncomputable def markedLevelCurrent {D : MarkedVarData} {W : Set (Config × Slope × ℝ)}
    (hw : ∀ q ∈ W, q.2.2 ∈ Ioo 0 (D.L q.1 q.2.1)) (ν : Measure MarkedLevel) : Measure (MarkedState D) :=
  ∑ i : Fin 4, (ν.comap (Subtype.val : markedLevelOut D W i → MarkedLevel)).map (markedLevelState hw i)

/-- Pull back a measurable state event to the outgoing level coordinates. -/
def markedLevelPull {D : MarkedVarData} {W : Set (Config × Slope × ℝ)}
    (hw : ∀ q ∈ W, q.2.2 ∈ Ioo 0 (D.L q.1 q.2.1)) (i : Fin 4) (A : Set (MarkedState D)) : Set MarkedLevel :=
  Subtype.val '' (markedLevelState hw i ⁻¹' A)

/-- The pullback event is Borel. -/
theorem measurableSet_markedLevelPull {D : MarkedVarData} {W : Set (Config × Slope × ℝ)}
    (hw : ∀ q ∈ W, q.2.2 ∈ Ioo 0 (D.L q.1 q.2.1)) (i : Fin 4)
    (hO : MeasurableSet (markedLevelOut D W i)) {A : Set (MarkedState D)} (hA : MeasurableSet A) :
    MeasurableSet (markedLevelPull hw i A) :=
  (MeasurableEmbedding.subtype_coe hO).measurableSet_image.mpr ((measurable_markedLevelState hw i) hA)

/-- Evaluation of the lifted current by its four outgoing events. -/
theorem markedLevelCurrent_apply {D : MarkedVarData} {W : Set (Config × Slope × ℝ)}
    (hw : ∀ q ∈ W, q.2.2 ∈ Ioo 0 (D.L q.1 q.2.1)) (ν : Measure MarkedLevel)
    (hm : ∀ i, MeasurableSet (markedLevelOut D W i)) {A : Set (MarkedState D)} (hA : MeasurableSet A) :
    markedLevelCurrent hw ν A = ∑ i : Fin 4, ν (markedLevelPull hw i A) := by
  rw [markedLevelCurrent, Measure.coe_finsetSum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Measure.map_apply (measurable_markedLevelState hw i) hA]
  exact (MeasurableEmbedding.subtype_coe (hm i)).comap_apply ν _

/-- Membership in the pulled event, without a choice of constructor proof. -/
theorem mem_markedLevelPull {D : MarkedVarData} {W : Set (Config × Slope × ℝ)}
    (hw : ∀ q ∈ W, q.2.2 ∈ Ioo 0 (D.L q.1 q.2.1)) (i : Fin 4)
    (A : Set (MarkedState D)) (p : MarkedLevel) :
    p ∈ markedLevelPull hw i A ↔ ∃ hp : p ∈ markedLevelOut D W i, markedLevelState hw i ⟨p, hp⟩ ∈ A := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.2, hq⟩
  · rintro ⟨hp, ha⟩
    exact ⟨⟨p, hp⟩, ha, rfl⟩

/-- A slice current evaluates the same outgoing events as the marked lift. -/
theorem slice_current_markedLevelPull {D : MarkedVarData} {W : Set (Config × Slope × ℝ)}
    (hw : ∀ q ∈ W, q.2.2 ∈ Ioo 0 (D.L q.1 q.2.1))
    (ω : Config) (ρ : Slope)
    (hW : ∀ t, (ω, ρ, t) ∈ W ↔ t ∈ Ioo 0 (D.L ω ρ))
    {A : Set (MarkedState D)} (hA : MeasurableSet A) :
    ((currentMeasure (Measure.dirac ω) (D.lAt ρ) (D.bAt ρ)).map (MarkedState.mk (D := D) ρ)) A =
      ∑ i : Fin 4, ((volume.prod volume).restrict (Ioo 0 (D.L ω ρ) ×ˢ (univ : Set ℝ)))
        ((fun p : ℝ × ℝ => (ω, ρ, p.1, p.2)) ⁻¹' markedLevelPull hw i A) := by
  rw [Measure.map_apply (measurable_marked_mk D ρ) hA,
    currentMeasure_dirac_apply _ _ _ ((measurable_marked_mk D ρ) hA)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [levelMeasure_dirac_apply, Measure.restrict_apply' (measurableSet_Ioo.prod MeasurableSet.univ),
    Measure.restrict_apply' (measurableSet_Ioo.prod MeasurableSet.univ)]
  congr 1
  ext p
  constructor
  · rintro ⟨hp, ht⟩
    obtain ⟨hout, ha⟩ := mem_pull.mp hp
    refine ⟨(mem_markedLevelPull hw i A _).mpr ⟨⟨(hW p.1).mpr ht.1, hout.2⟩, ?_⟩, ht⟩
    exact ha
  · rintro ⟨hp, ht⟩
    obtain ⟨hout, ha⟩ := (mem_markedLevelPull hw i A _).mp hp
    exact ⟨mem_pull.mpr ⟨⟨ht.1, hout.2⟩, ha⟩, ht⟩

/-- The lifted level measure agrees with every current satisfying the specification. -/
theorem markedLevelCurrent_eq {P : Measure Config} {μ : PlaneNorm} {J : Chart} {O : OneSided}
    {Ms : ℝ} {Xb : Set (Config × Slope)} {D : MarkedVarData} {ν : Measure MarkedLevel}
    (hν : ∀ f : MarkedLevel → ℝ≥0∞, AEMeasurable f ν →
      (∫⁻ p, f p ∂ν) = ∫⁻ ω, (∑' ρ : jumpSetIntPlus P μ J O Ms Xb ω,
        ∫⁻ p in Ioo 0 (D.L ω ρ) ×ˢ (univ : Set ℝ), f (ω, (ρ : Slope), p.1, p.2)) ∂P)
    {W : Set (Config × Slope × ℝ)}
    (hw : ∀ q ∈ W, q.2.2 ∈ Ioo 0 (D.L q.1 q.2.1))
    (hm : ∀ i, MeasurableSet (markedLevelOut D W i))
    (hW : ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω,
      ∀ t, (ω, ρ, t) ∈ W ↔ t ∈ Ioo 0 (D.L ω ρ))
    {M : Measure (MarkedState D)} (hM : IsMarkedCurrent P μ J O Ms Xb D M) :
    markedLevelCurrent hw ν = M := by
  apply Measure.ext
  intro A hA
  have hp i := measurableSet_markedLevelPull hw i (hm i) hA
  rw [markedLevelCurrent_apply hw ν hm hA, hM A hA]
  have hi : (∑ i : Fin 4, ν (markedLevelPull hw i A)) =
      ∫⁻ p, ∑ i : Fin 4, (markedLevelPull hw i A).indicator (fun _ => (1 : ℝ≥0∞)) p ∂ν := by
    rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (hp i))]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [lintegral_indicator (hp i), setLIntegral_const, one_mul]
  rw [hi, hν _ ((Finset.measurable_sum _ (fun i _ => measurable_const.indicator (hp i))).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [hW] with ω hω
  rw [markedKernel, Measure.sum_apply _ hA]
  apply tsum_congr
  intro ρ
  rw [slice_current_markedLevelPull hw ω ρ (hω ρ ρ.2) hA]
  have hmi (i : Fin 4) : Measurable (fun p : ℝ × ℝ =>
      (markedLevelPull hw i A).indicator (fun _ => (1 : ℝ≥0∞)) (ω, (ρ : Slope), p.1, p.2)) :=
    (measurable_const.indicator (hp i)).comp (by fun_prop)
  rw [lintegral_finsetSum _ (fun i _ => hmi i)]
  apply Finset.sum_congr rfl
  intro i hi
  have he : (fun p : ℝ × ℝ => (markedLevelPull hw i A).indicator (fun _ => (1 : ℝ≥0∞)) (ω, (ρ : Slope), p.1, p.2)) =
      ((fun p : ℝ × ℝ => (ω, (ρ : Slope), p.1, p.2)) ⁻¹' markedLevelPull hw i A).indicator (fun _ => 1) := by
    funext p
    exact (indicator_comp_right (fun p : ℝ × ℝ => (ω, (ρ : Slope), p.1, p.2))).symm
  rw [he, lintegral_indicator (hp i |>.preimage (by fun_prop)), setLIntegral_const, one_mul, Measure.volume_eq_prod]

end MarkedCrossingAux
end AhlbergHoffman.A2.PartF
