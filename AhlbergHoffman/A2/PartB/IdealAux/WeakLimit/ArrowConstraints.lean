/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.ClosedConstraints

/-!
# Calibrated arrows in the weak limit

At a fixed marked vertex, a finite-target arrow is calibrated unless that vertex is the target.
For a fixed configuration, at most one square offset can put the target at that vertex. Thus the
exceptional mass vanishes in the square averages, and closed-set portmanteau transfers local arrow
calibration to the limit.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open AhlbergHoffman
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartB.Ideal

/-- States whose arrow at `x` is calibrated by the cocycle on that edge. -/
def weakArrowCalibrationDirection (x : WeakVertex) (k : Fin 4) : Set WeakState :=
  {w | weakStateArrow w x = Planar.unitVec k ∧
    weakStateCocycle w x (x + Planar.unitVec k) = weakStateEdgeWeight x k w}

/-- States with a calibrated unit arrow at a fixed vertex. -/
def weakArrowCalibrationConstraint (x : WeakVertex) : Set WeakState :=
  ⋃ k : Fin 4, weakArrowCalibrationDirection x k

theorem isClosed_weakArrowCalibrationDirection (x : WeakVertex) (k : Fin 4) :
    IsClosed (weakArrowCalibrationDirection x k) := by
  have ha : IsClosed {w : WeakState | weakStateArrow w x = Planar.unitVec k} :=
    isClosed_eq (continuous_weakStateArrowAt x) continuous_const
  have hb : IsClosed {w : WeakState | weakStateCocycle w x
      (x + Planar.unitVec k) = weakStateEdgeWeight x k w} :=
    isClosed_eq (continuous_weakStateCocycleAt x (x + Planar.unitVec k))
      (continuous_weakStateEdgeWeight x k)
  simpa only [weakArrowCalibrationDirection, Set.ofPred_and] using ha.inter hb

theorem isClosed_weakArrowCalibrationConstraint (x : WeakVertex) :
    IsClosed (weakArrowCalibrationConstraint x) := by
  apply isClosed_iUnion_of_finite
  intro k
  exact isClosed_weakArrowCalibrationDirection x k

/-- A finite-target sample has a calibrated arrow unless the target is the current vertex. -/
theorem finiteTargetSample_arrowCalibration_of_ne
    {G : Config → WeakVertex → ℕ → WeakVertex} {N : ℕ} {ω : Config}
    {z x : WeakVertex} (hω : IsMetricConfig ω) (hne : x + z ≠ G ω 0 N) :
    weakStateShift z (finiteTargetState G N ω) ∈ weakArrowCalibrationConstraint x := by
  let k := finiteTargetDirection ω (x + z) (G ω 0 N)
  have hk : finiteTargetTight ω (x + z) (G ω 0 N) k :=
    finiteTargetDirection_tight_of_ne hω hne
  have he :
      finiteTargetCocycle G ω N (x + z) ((x + z) + Planar.unitVec k) =
        (ω (R418.Exist.nbrEdge (x + z) k) : ℝ) := by
    exact finiteTargetCocycle_eq_weight_of_tight hk
  have hw : latticeShift z ω (R418.Exist.nbrEdge x k) =
      ω (R418.Exist.nbrEdge (x + z) k) := by
    rw [A2.latticeShift_eq_shift]
    exact R418.Exist.nbrEdge_envAct z ω x k
  refine Set.mem_iUnion.mpr ⟨k, ?_⟩
  constructor
  · simp [k, weakStateArrow_shift, finiteTargetState_arrow, finiteTargetDisplacement]
  · calc
      weakStateCocycle (weakStateShift z (finiteTargetState G N ω)) x
          (x + Planar.unitVec k) =
        finiteTargetCocycle G ω N (x + z) ((x + z) + Planar.unitVec k) := by
          simp only [weakStateCocycle_shift, finiteTargetState_cocycle]
          congr 1
          abel
      _ = (ω (R418.Exist.nbrEdge (x + z) k) : ℝ) := he
      _ = weakStateEdgeWeight x k (weakStateShift z (finiteTargetState G N ω)) := by
          simp only [weakStateEdgeWeight, weakStateEnv_shift, finiteTargetState_env]
          exact congrArg (fun t : ℝ≥0 => (t : ℝ)) hw.symm

/-- The set of offsets at which a fixed vertex is the finite target. -/
def finiteTargetAt (G : Config → WeakVertex → ℕ → WeakVertex) (N : ℕ)
    (x z : WeakVertex) : Set Config :=
  {ω | x + z = G ω 0 N}

theorem measurableSet_finiteTargetAt {G : Config → WeakVertex → ℕ → WeakVertex}
    (hG : Measurable G) (N : ℕ) (x z : WeakVertex) :
    MeasurableSet (finiteTargetAt G N x z) := by
  exact measurableSet_eq_fun measurable_const (measurable_familyCoordinate hG 0 N)

theorem finiteTargetAt_pairwiseDisjoint (G : Config → WeakVertex → ℕ → WeakVertex)
    (N : ℕ) (x : WeakVertex) (S : Finset WeakVertex) :
    Set.PairwiseDisjoint (↑S : Set WeakVertex) (finiteTargetAt G N x) := by
  intro z hz v hv hzv
  apply Set.disjoint_left.2
  intro ω hωz hωv
  exact hzv (add_left_cancel (hωz.trans hωv.symm))

theorem sum_measure_finiteTargetAt_le_one
    {P : Measure Config} [IsProbabilityMeasure P]
    {G : Config → WeakVertex → ℕ → WeakVertex} (hG : Measurable G)
    (N : ℕ) (x : WeakVertex) (S : Finset WeakVertex) :
    ∑ z ∈ S, P (finiteTargetAt G N x z) ≤ 1 := by
  have hdisj := finiteTargetAt_pairwiseDisjoint G N x S
  have hmeas : ∀ z ∈ S, MeasurableSet (finiteTargetAt G N x z) := by
    intro z hz
    exact measurableSet_finiteTargetAt hG N x z
  rw [← measure_biUnion_finset hdisj hmeas]
  calc
    P (⋃ z ∈ S, finiteTargetAt G N x z) ≤ P Set.univ := measure_mono (by
      intro ω hω
      trivial)
    _ = 1 := measure_univ

theorem averagedFiniteTargetLaw_arrowCalibration_compl_le
    {P : Measure Config} [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {G : Config → WeakVertex → ℕ → WeakVertex}
    (hG : Measurable G) (x : WeakVertex) (N n : ℕ) :
    (averagedFiniteTargetLaw P G N n : Measure WeakState)
      (weakArrowCalibrationConstraint x)ᶜ ≤ ((weakSquare n).card : ℝ≥0∞)⁻¹ := by
  let B : Set WeakState := (weakArrowCalibrationConstraint x)ᶜ
  have hB : MeasurableSet B :=
    (isClosed_weakArrowCalibrationConstraint x).measurableSet.compl
  rw [averagedFiniteTargetLaw_apply hG N n hB]
  have hmetric : P {ω | ¬ IsMetricConfig ω} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [A2.ae_isMetricConfig P hP] with ω hω
    simpa using hω
  have hterm (z : WeakVertex) :
      P ((fun ω => weakStateShift z (finiteTargetState G N ω)) ⁻¹' B) ≤
        P (finiteTargetAt G N x z) := by
    have hsub : (fun ω => weakStateShift z (finiteTargetState G N ω)) ⁻¹' B ⊆
        finiteTargetAt G N x z ∪ {ω | ¬ IsMetricConfig ω} := by
      intro ω hbad
      by_cases hm : IsMetricConfig ω
      · by_cases ht : x + z = G ω 0 N
        · exact Or.inl ht
        · exact (hbad (finiteTargetSample_arrowCalibration_of_ne hm ht)).elim
      · exact Or.inr hm
    calc
      P ((fun ω => weakStateShift z (finiteTargetState G N ω)) ⁻¹' B) ≤
          P (finiteTargetAt G N x z ∪ {ω | ¬ IsMetricConfig ω}) := measure_mono hsub
      _ ≤ P (finiteTargetAt G N x z) + P {ω | ¬ IsMetricConfig ω} := measure_union_le _ _
      _ = P (finiteTargetAt G N x z) := by rw [hmetric, add_zero]
  have hsum :
      ∑ z ∈ weakSquare n,
        P ((fun ω => weakStateShift z (finiteTargetState G N ω)) ⁻¹' B) ≤ 1 := by
    calc
      _ ≤ ∑ z ∈ weakSquare n, P (finiteTargetAt G N x z) := by
        apply Finset.sum_le_sum
        intro z hz
        exact hterm z
      _ ≤ 1 := sum_measure_finiteTargetAt_le_one hG N x (weakSquare n)
  calc
    _ = ((weakSquare n).card : ℝ≥0∞)⁻¹ *
        ∑ z ∈ weakSquare n,
          P ((fun ω => weakStateShift z (finiteTargetState G N ω)) ⁻¹' B) := rfl
    _ ≤ ((weakSquare n).card : ℝ≥0∞)⁻¹ * 1 := by gcongr
    _ = ((weakSquare n).card : ℝ≥0∞)⁻¹ := by simp

theorem tendsto_inv_card_weakSquare :
    Tendsto (fun n => ((weakSquare n).card : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds (x := (0 : ℝ≥0∞))) ENNReal.tendsto_inv_nat_nhds_zero
  · intro n
    exact zero_le
  · intro n
    apply (ENNReal.inv_le_inv).2
    have hn : n ≤ (weakSquare n).card := by
      rw [card_weakSquare]
      nlinarith
    exact_mod_cast hn

theorem measure_eq_one_of_open_complement_tendsto
    {μ : ℕ → ProbabilityMeasure WeakState} {ν : ProbabilityMeasure WeakState}
    (hμ : Tendsto μ atTop (𝓝 ν)) {F : Set WeakState} (hF : IsClosed F)
    (hcompl : Tendsto (fun n => (μ n : Measure WeakState) Fᶜ) atTop (𝓝 0)) :
    (ν : Measure WeakState) F = 1 := by
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hF.isOpen_compl
  rw [hcompl.liminf_eq] at hport
  have hzero : (ν : Measure WeakState) Fᶜ = 0 := le_antisymm hport zero_le
  exact (prob_compl_eq_zero_iff hF.measurableSet).1 hzero

theorem weakLimit_ae_arrowCalibration_at
    {P : Measure Config} [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {G : Config → WeakVertex → ℕ → WeakVertex} (hG : Measurable G)
    {N : ℕ → ℕ} {ν : ProbabilityMeasure WeakState} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hlim : Tendsto (fun n => averagedFiniteTargetLaw P G (N (φ n)) (φ n))
      atTop (𝓝 ν)) (x : WeakVertex) :
    (ν : Measure WeakState) (weakArrowCalibrationConstraint x) = 1 := by
  apply measure_eq_one_of_open_complement_tendsto hlim
    (isClosed_weakArrowCalibrationConstraint x)
  have hδ := tendsto_inv_card_weakSquare.comp hφ.tendsto_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds (x := (0 : ℝ≥0∞))) hδ
  · intro n
    exact zero_le
  · intro n
    exact averagedFiniteTargetLaw_arrowCalibration_compl_le hP hG x (N (φ n)) (φ n)

theorem weakLimit_ae_all_arrowCalibration
    {P : Measure Config} [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {G : Config → WeakVertex → ℕ → WeakVertex} (hG : Measurable G)
    {N : ℕ → ℕ} {ν : ProbabilityMeasure WeakState} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hlim : Tendsto (fun n => averagedFiniteTargetLaw P G (N (φ n)) (φ n))
      atTop (𝓝 ν)) :
    ∀ᵐ w ∂(ν : Measure WeakState),
      ∀ x, weakStateArrow w x ∈ Set.range Planar.unitVec ∧
        ∃ k : Fin 4,
          weakStateArrow w x = Planar.unitVec k ∧
          weakStateCocycle w x (x + Planar.unitVec k) = weakStateEdgeWeight x k w := by
  let : Countable WeakVertex := inferInstance
  rw [ae_all_iff]
  intro x
  have hxone := weakLimit_ae_arrowCalibration_at hP hG hφ hlim x
  have hxzero : (ν : Measure WeakState) (weakArrowCalibrationConstraint x)ᶜ = 0 :=
    (prob_compl_eq_zero_iff (isClosed_weakArrowCalibrationConstraint x).measurableSet).2 hxone
  have hxae : ∀ᵐ w ∂(ν : Measure WeakState),
      w ∈ weakArrowCalibrationConstraint x := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hxzero] with w hw
    simpa using hw
  filter_upwards [hxae] with w hw
  have hx := Set.mem_iUnion.mp hw
  rcases hx with ⟨k, hk⟩
  exact ⟨⟨k, hk.1.symm⟩, ⟨k, hk.1, hk.2⟩⟩

end AhlbergHoffman.A2.PartB.Ideal
