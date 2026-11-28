/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.PrefixProbability
public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.Prokhorov
public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.JointMarginalLimit
public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.ClosedConstraints
public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.ArrowConstraints
public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.RayCalibration
public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.Stationarity
public import AhlbergHoffman.A2.PartB.IdealAux.Retention

/-!
# A stationary calibrated weak limit retaining the path family

Favorable roots identify every fixed prefix of a finite-target path with the retained family with
probability at least one half in the square averages, up to an error tending to zero. The retained
family is a coordinate of the state space, so closed-prefix portmanteau and continuity from above
give agreement of the full ray in a stationary limit.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open AhlbergHoffman
open scoped ENNReal NNReal Topology

namespace AhlbergHoffman.A2.PartB.Ideal

/-- The structural conclusions carried by the stationary marked weak-limit state. -/
structure IsStationaryCalibratedWeakLimit
    (P : Measure Config) (ν : ProbabilityMeasure WeakState) : Prop where
  stationary :
    R418.IsStationaryExtension P (ν : Measure WeakState) weakStateShift weakStateEnv
  measurableArrow : ∀ x, Measurable fun w => weakStateArrow w x
  measurableCocycle : ∀ x y, Measurable fun w => weakStateCocycle w x y
  arrowCovariant : ∀ᵐ w ∂(ν : Measure WeakState), ∀ z x,
    weakStateArrow (weakStateShift z w) x = weakStateArrow w (x + z)
  cocycleCovariant : ∀ᵐ w ∂(ν : Measure WeakState), ∀ z x y,
    weakStateCocycle (weakStateShift z w) x y =
      weakStateCocycle w (x + z) (y + z)
  calibrated : ∀ᵐ w ∂(ν : Measure WeakState),
    IsCocycle (weakStateCocycle w) ∧
    IsDominated (weakStateEnv w) (weakStateCocycle w) ∧
    IsRecovering (weakStateEnv w) (weakStateCocycle w) ∧
    ∀ x, arrowPath (weakStateArrow w) x ∈ rays (weakStateEnv w) x ∧
      ∀ i j, i ≤ j →
        weakStateCocycle w (arrowPath (weakStateArrow w) x i)
            (arrowPath (weakStateArrow w) x j) =
          (passageTime (weakStateEnv w) (arrowPath (weakStateArrow w) x i)
            (arrowPath (weakStateArrow w) x j) : ℝ)

/-- Invariance also holds when the square sizes are restricted to a strictly increasing
subsequence. -/
theorem weakLimit_subseq_averagedFiniteTargetLaw_invariant
    {P : Measure Config} [IsProbabilityMeasure P]
    (G : Config → WeakVertex → ℕ → WeakVertex)
    (N : ℕ → ℕ) {ν : ProbabilityMeasure WeakState} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hlim : Tendsto (fun n => averagedFiniteTargetLaw P G (N (φ n)) (φ n))
      atTop (𝓝 ν)) :
    ∀ v : WeakVertex, ν.map (weakStateShift v) = ν := by
  intro v
  apply AhlbergHoffman.WeakLimit.map_eq_self_of_tendsto hlim
    (continuous_weakStateShift v)
    ((tendsto_translatedWeakSquare_boundary_fraction v).comp hφ.tendsto_atTop)
  intro n A hA
  have hlaw : (fun z => weakStateOrbitLaw
      (finiteTargetLaw P G (N (φ n))) z) =
      fun z => shiftedFiniteTargetLaw P G (N (φ n)) z := by
    funext z
    apply ProbabilityMeasure.toMeasure_injective
    rfl
  have havg : weakStateOrbitAverage
      (finiteTargetLaw P G (N (φ n))) (φ n) =
      averagedFiniteTargetLaw P G (N (φ n)) (φ n) := by
    change finiteAverage (weakSquare (φ n)) (weakSquare_nonempty (φ n))
        (fun z => weakStateOrbitLaw (finiteTargetLaw P G (N (φ n))) z) =
      finiteAverage (weakSquare (φ n)) (weakSquare_nonempty (φ n))
        (fun z => shiftedFiniteTargetLaw P G (N (φ n)) z)
    exact congrArg (finiteAverage (weakSquare (φ n)) (weakSquare_nonempty (φ n))) hlaw
  have hbound := weakStateOrbitAverage_map_shift_apply_le
    (finiteTargetLaw P G (N (φ n))) (φ n) v (A := A)
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (continuous_weakStateShift v).measurable hA] at hbound
  rw [havg] at hbound
  exact hbound

/-- A subsequential weak limit has the required stationary cocycle and calibrated arrows, once
its environmental-family marginal is fixed. -/
theorem stationaryCalibratedWeakLimit_of_subseq_limit
    {P : Measure Config} [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (G : Config → WeakVertex → ℕ → WeakVertex) (hG : Measurable G)
    (N : ℕ → ℕ) {φ : ℕ → ℕ} {ν : ProbabilityMeasure WeakState}
    (hφ : StrictMono φ)
    (hlim : Tendsto (fun n => averagedFiniteTargetLaw P G (N (φ n)) (φ n))
      atTop (𝓝 ν))
    (hmarkPM : (ν.map weakStateRetainedMark : ProbabilityMeasure
      (Config × (WeakVertex → ℕ → WeakVertex))) = retainedMarkProbabilityLaw P G hG) :
    IsStationaryCalibratedWeakLimit P ν := by
  have hshift : ∀ z : WeakVertex,
      Measure.map (weakStateShift z) (ν : Measure WeakState) = ν := by
    intro z
    have h := weakLimit_subseq_averagedFiniteTargetLaw_invariant
      (P := P) G N hφ hlim z
    have h' := congrArg (fun μ : ProbabilityMeasure WeakState => (μ : Measure WeakState)) h
    simpa only [ProbabilityMeasure.toMeasure_map] using h'
  have hmark : Measure.map weakStateRetainedMark (ν : Measure WeakState) =
      retainedMarkLaw P G := by
    have hm := congrArg
      (fun μ : ProbabilityMeasure (Config × (WeakVertex → ℕ → WeakVertex)) =>
        (μ : Measure (Config × (WeakVertex → ℕ → WeakVertex)))) hmarkPM
    change Measure.map weakStateRetainedMark (ν : Measure WeakState) =
      retainedMarkLaw P G at hm
    exact hm
  have henv : Measure.map weakStateEnv (ν : Measure WeakState) = P := by
    have hmap :
        Measure.map weakStateEnv (ν : Measure WeakState) =
          Measure.map Prod.fst (Measure.map weakStateRetainedMark (ν : Measure WeakState)) := by
      rw [Measure.map_map measurable_fst measurable_weakStateRetainedMark]
      rfl
    rw [hmap, hmark]
    change Measure.map Prod.fst (retainedMarkLaw P G) = P
    rw [retainedMarkLaw, Measure.map_map measurable_fst (measurable_retainedMarkOf hG)]
    change Measure.map (fun ω : Config => ω) P = P
    exact Measure.map_id'
  have hstat :
      R418.IsStationaryExtension P (ν : Measure WeakState) weakStateShift weakStateEnv :=
    weakState_stationaryExtension hshift henv
  have hconstraints := ae_weakLimit_averagedFiniteTarget_cocycle_and_walk_bounds
    hG (N := N) (φ := φ) hlim
  have hmetric : ∀ᵐ w ∂(ν : Measure WeakState), IsMetricConfig (weakStateEnv w) :=
    hstat.ae_factor (A2.ae_isMetricConfig P hP)
  have harrowRaw := weakLimit_ae_all_arrowCalibration hP hG hφ hlim
  have harrow : ∀ᵐ w ∂(ν : Measure WeakState),
      ∀ x, w ∈ weakArrowCalibrationConstraint x := by
    filter_upwards [harrowRaw] with w hw
    intro x
    rcases hw x with ⟨_, ⟨k, hk₁, hk₂⟩⟩
    exact Set.mem_iUnion.mpr ⟨k, ⟨hk₁, hk₂⟩⟩
  have hdom : ∀ᵐ w ∂(ν : Measure WeakState),
      IsDominated (weakStateEnv w) (weakStateCocycle w) := by
    filter_upwards [hmetric, hconstraints] with w hm hc
    intro x y
    obtain ⟨p, hp, _⟩ := hm.2.2 x y
    change walkCost (weakStateEnv w) p = passageTime (weakStateEnv w) x y at hp
    calc
      |weakStateCocycle w x y| ≤ (walkCost (weakStateEnv w) p : ℝ) := hc.2 x y p
      _ = (passageTime (weakStateEnv w) x y : ℝ) := by
        exact congrArg (fun t : ℝ≥0 => (t : ℝ)) hp
  have hgood : ∀ᵐ w ∂(ν : Measure WeakState),
      IsCocycle (weakStateCocycle w) ∧
      IsDominated (weakStateEnv w) (weakStateCocycle w) ∧
      IsRecovering (weakStateEnv w) (weakStateCocycle w) ∧
      ∀ x, arrowPath (weakStateArrow w) x ∈ rays (weakStateEnv w) x ∧
        ∀ i j, i ≤ j →
          weakStateCocycle w (arrowPath (weakStateArrow w) x i)
              (arrowPath (weakStateArrow w) x j) =
            (passageTime (weakStateEnv w) (arrowPath (weakStateArrow w) x i)
              (arrowPath (weakStateArrow w) x j) : ℝ) := by
    filter_upwards [hconstraints, hdom, harrow] with w hc hd ha
    have hrec : IsRecovering (weakStateEnv w) (weakStateCocycle w) := by
      intro x
      constructor
      · intro y hxy
        obtain ⟨k, hk⟩ := R418.Exist.exists_unitVec_of_adj hxy
        subst y
        have he : (⟨s(x, x + Planar.unitVec k), hxy⟩ : Edge) =
            R418.Exist.nbrEdge x k := by
          apply Subtype.ext
          rfl
        calc
          weakStateCocycle w x (x + Planar.unitVec k) ≤
              |weakStateCocycle w x (x + Planar.unitVec k)| := le_abs_self _
          _ ≤ (passageTime (weakStateEnv w) x (x + Planar.unitVec k) : ℝ) :=
            hd x (x + Planar.unitVec k)
          _ ≤ (weakStateEnv w (R418.Exist.nbrEdge x k) : ℝ) := by
            exact_mod_cast R418.Exist.passageTime_le_nbrEdge (weakStateEnv w) x k
          _ = (weakStateEnv w ⟨s(x, x + Planar.unitVec k), hxy⟩ : ℝ) := by
            rw [← congrArg (fun e : Edge => (weakStateEnv w e : ℝ)) he]
      · refine ⟨x + weakStateArrow w x,
          weakState_tightSuccessor_of_arrowCalibration w x (ha x)⟩
    have hray := weakState_arrowPath_rays_of_calibration hc.1 hd (fun x => ha x)
    refine ⟨hc.1, hd, hrec, ?_⟩
    intro x
    exact hray x
  refine ⟨hstat, ?_, ?_, ?_, ?_, hgood⟩
  · intro x
    exact measurable_weakStateArrowAt x
  · intro x y
    exact measurable_weakStateCocycleAt x y
  · filter_upwards with w z x
    rfl
  · filter_upwards with w z x y
    rfl

/-- Favorable-root averaging and the retained family yield the half-probability full-ray event in
any weak limit along the selected finite-target laws. -/
theorem weakLimit_retainedAgreement_probability
    {P : Measure Config} [IsProbabilityMeasure P]
    (G : Config → WeakVertex → ℕ → WeakVertex) (hG : Measurable G)
    (Favorable : Config → WeakVertex → WeakVertex → Prop)
    (hhalf : ∀ n,
      (1 / 2 : ℝ) ≤
        (∑ z ∈ weakSquare n, P.real {ω | Favorable ω z 0}) /
          ((weakSquare n).card : ℝ))
    (N : ℕ → ℕ) (hN : ∀ n,
      ∑ z ∈ weakSquare n,
        P.real (finiteTargetPrefixFailure Favorable G (N n) z n) ≤
          ((weakSquare n).card : ℝ) * (1 / (n + 1 : ℝ)))
    {φ : ℕ → ℕ} {ν : ProbabilityMeasure WeakState}
    (hφ : StrictMono φ)
    (hlim : Tendsto (fun n => averagedFiniteTargetLaw P G (N (φ n)) (φ n))
      atTop (𝓝 ν))
    (hmarkPM : (ν.map weakStateRetainedMark : ProbabilityMeasure
      (Config × (WeakVertex → ℕ → WeakVertex))) = retainedMarkProbabilityLaw P G hG) :
    (1 / 2 : ℝ≥0∞) ≤
      (ν : Measure WeakState)
        {w | arrowPath (weakStateArrow w) 0 = G (weakStateEnv w) 0} := by
  let : MetricSpace (ℕ → WeakVertex) := weakPathMetric
  let : BorelSpace (ℕ → WeakVertex) := weakPathBorel
  let : MetricSpace (WeakVertex → ℕ → WeakVertex) := weakPathFamilyMetric
  let : BorelSpace (WeakVertex → ℕ → WeakVertex) := weakPathFamilyBorel
  have hprefixBound : ∀ j,
      (1 / 2 : ℝ≥0∞) ≤
        (ν : Measure WeakState) (weakState_arrowPath_agreement j) := by
    intro j
    let ε : ℕ → ℕ → ℝ≥0∞ := fun _ n => ENNReal.ofReal (1 / (φ n + 1 : ℝ))
    have hε : ∀ k, Tendsto (ε k) atTop (𝓝 0) := by
      intro k
      have hbase : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hcomp : Tendsto
          ((fun n : ℕ => (1 : ℝ) / (n + 1)) ∘ φ) atTop (𝓝 0) :=
        hbase.comp hφ.tendsto_atTop
      have hreal : Tendsto (fun n : ℕ => (1 : ℝ) / (φ n + 1)) atTop (𝓝 0) := by
        convert hcomp using 1
        funext n
        rfl
      change Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (φ n + 1 : ℝ))) atTop
        (𝓝 (0 : ℝ≥0∞))
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
    have hboundEventually : ∀ᶠ n in atTop,
        (1 / 2 : ℝ≥0∞) ≤
          (averagedFiniteTargetLaw P G (N (φ n)) (φ n) : Measure WeakState)
            (weakState_arrowPath_agreement j) + ε j n := by
      filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop j)] with n hnj
      have hdeep := averagedFiniteTargetLaw_prefix_lower_bound hhalf hG N hN (φ n)
      apply hdeep.trans
      gcongr
      · intro w hw k hk
        exact hw k (hk.trans hnj)
    exact le_measure_closed_of_tendsto hlim (isClosed_weakState_arrowPath_agreeUpTo j)
      (hε j) hboundEventually
  let arrowPathAtOrigin : WeakState → ℕ → WeakVertex :=
    fun w => arrowPath (weakStateArrow w) 0
  let retainedPathAtOrigin : WeakState → ℕ → WeakVertex :=
    fun w => weakStateFamily w 0
  have hpathProb : (1 / 2 : ℝ≥0∞) ≤
      (ν : Measure WeakState)
        {w | arrowPathAtOrigin w = retainedPathAtOrigin w} := by
    exact le_measure_eq_of_prefix_bounds (ν : Measure WeakState)
      ((continuous_weakStateArrowPath 0).measurable)
      ((continuous_weakStatePath 0).measurable) (fun j => hprefixBound j)
  have hmarkSet : MeasurableSet
      {m : Config × (WeakVertex → ℕ → WeakVertex) | m.2 0 = G m.1 0} :=
    measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_snd)
      ((measurable_pi_apply 0).comp (hG.comp measurable_fst))
  have hrootMark : ∀ᵐ m ∂(retainedMarkLaw P G),
      m.2 0 = G m.1 0 := by
    rw [retainedMarkLaw]
    exact (ae_map_iff (measurable_retainedMarkOf hG).aemeasurable hmarkSet).2
      (Filter.Eventually.of_forall fun ω => rfl)
  have hmark : Measure.map weakStateRetainedMark (ν : Measure WeakState) =
      retainedMarkLaw P G := by
    have hm := congrArg
      (fun μ : ProbabilityMeasure (Config × (WeakVertex → ℕ → WeakVertex)) =>
        (μ : Measure (Config × (WeakVertex → ℕ → WeakVertex)))) hmarkPM
    change Measure.map weakStateRetainedMark (ν : Measure WeakState) =
      retainedMarkLaw P G at hm
    exact hm
  have hrootMarkLimit : ∀ᵐ m ∂(Measure.map weakStateRetainedMark
      (ν : Measure WeakState)), m.2 0 = G m.1 0 := by
    rw [hmark]
    exact hrootMark
  have hroot : ∀ᵐ w ∂(ν : Measure WeakState),
      weakStateFamily w 0 = G (weakStateEnv w) 0 :=
    (ae_map_iff measurable_weakStateRetainedMark.aemeasurable hmarkSet).1 hrootMarkLimit
  have hevents :
      {w | arrowPathAtOrigin w = retainedPathAtOrigin w} =ᵐ[(ν : Measure WeakState)]
      {w | arrowPathAtOrigin w = G (weakStateEnv w) 0} := by
    filter_upwards [hroot] with w hw
    simp [arrowPathAtOrigin, retainedPathAtOrigin, hw]
  have hfinal : (1 / 2 : ℝ≥0∞) ≤
      (ν : Measure WeakState) {w | arrowPathAtOrigin w = G (weakStateEnv w) 0} := by
    rw [← measure_congr hevents]
    exact hpathProb
  simpa [arrowPathAtOrigin] using hfinal

/-- The marked square-average limit is stationary, retains the environmental family, and carries
an arrow field and a dominated recovering cocycle whose arrow rays are calibrated geodesic rays.
The final probability bound records agreement at the origin with the retained `G` ray. -/
theorem exists_stationary_limit_retaining
    {P : Measure Config} [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (G : Config → WeakVertex → ℕ → WeakVertex) (hG : Measurable G)
    (hRay : ∀ᵐ ω ∂P, ∀ x, G ω x ∈ rays ω x)
    (hcov : ∀ᵐ ω ∂P, ∀ z x,
      G (latticeShift z ω) x = fun k => G ω (x + z) k - z)
    (Favorable : Config → WeakVertex → WeakVertex → Prop)
    (hFavorable : ∀ x y, MeasurableSet {ω | Favorable ω x y})
    (hunique : ∀ᵐ ω ∂P, ∀ x y, Favorable ω x y → ∀ k,
      IsGeodesicPrefixLimit ω x (G ω y) k → k = G ω x)
    (hhalf : ∀ n,
      (1 / 2 : ℝ) ≤
        (∑ z ∈ weakSquare n, P.real {ω | Favorable ω z 0}) /
          ((weakSquare n).card : ℝ)) :
    ∃ (ν : ProbabilityMeasure WeakState),
      IsStationaryCalibratedWeakLimit P ν ∧
      (1 / 2 : ℝ≥0∞) ≤
        (ν : Measure WeakState)
          {w | arrowPath (weakStateArrow w) 0 = G (weakStateEnv w) 0} := by
  let : MetricSpace (ℕ → WeakVertex) := weakPathMetric
  let : BorelSpace (ℕ → WeakVertex) := weakPathBorel
  let : MetricSpace (WeakVertex → ℕ → WeakVertex) := weakPathFamilyMetric
  let : BorelSpace (WeakVertex → ℕ → WeakVertex) := weakPathFamilyBorel
  obtain ⟨N, hN⟩ := exists_finiteTargetIndexSequence_with_small_prefix_error
    hP hFavorable hG hRay hunique
  obtain ⟨ν, φ, hφ, hlim⟩ := exists_subseq_tendsto_averagedFiniteTargetLaw
    G hG hcov hP.ergodic.1 N
  have hmarkPM : (ν.map weakStateRetainedMark : ProbabilityMeasure
      (Config × (WeakVertex → ℕ → WeakVertex))) = retainedMarkProbabilityLaw P G hG :=
    AhlbergHoffman.WeakLimit.map_eq_of_tendsto hlim continuous_weakStateRetainedMark
      (fun n => by
        apply ProbabilityMeasure.toMeasure_injective
        change Measure.map weakStateRetainedMark
            (averagedFiniteTargetLaw P G (N (φ n)) (φ n) : Measure WeakState) =
          (retainedMarkProbabilityLaw P G hG : Measure _)
        exact averagedFiniteTargetLaw_map_retainedMark hG hcov hP.ergodic.1
          (N (φ n)) (φ n))
  have hstructure := stationaryCalibratedWeakLimit_of_subseq_limit
    hP G hG N hφ hlim hmarkPM
  have hprob := weakLimit_retainedAgreement_probability
    G hG Favorable hhalf N hN hφ hlim hmarkPM
  exact ⟨ν, hstructure, hprob⟩

end AhlbergHoffman.A2.PartB.Ideal
