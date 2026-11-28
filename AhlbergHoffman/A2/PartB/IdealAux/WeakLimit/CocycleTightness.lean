/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.CoordinateTightness

/-!
# Tightness of cocycle coordinates

Finite-target cocycle differences are dominated by passage times. Translation invariance gives one
tail bound for every translated square coordinate, uniformly over the target index.
-/

@[expose] public section

open MeasureTheory Topology
open AhlbergHoffman
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartB.Ideal

/-- Embed a real cocycle value into its marked coordinate. -/
def weakCocycleCoordinateValue (t : ℝ) : WeakCoord := (0, (0, t))

theorem continuous_weakCocycleCoordinateValue :
    Continuous weakCocycleCoordinateValue := by
  fun_prop [weakCocycleCoordinateValue]

theorem compact_weakCocycleCoordinateBall (R : ℝ) :
    IsCompact (weakCocycleCoordinateValue '' Metric.closedBall (0 : ℝ) R) := by
  exact (isCompact_closedBall (0 : ℝ) R).image continuous_weakCocycleCoordinateValue

theorem weakStateCoordinate_cocycle_sample (G : Config → WeakVertex → ℕ → WeakVertex)
    (N : ℕ) (x y z : WeakVertex) (ω : Config) :
    weakStateCoordinate (weakCocycleIndex x y)
      (weakStateShift z (finiteTargetState G N ω)) =
        weakCocycleCoordinateValue (finiteTargetCocycle G ω N (x + z) (y + z)) := by
  rfl

/-- A fixed passage-time law has a bounded tail on some real interval of arbitrarily high
probability. -/
theorem exists_passageTime_tail_bound {P : Measure Config} [IsProbabilityMeasure P]
    (x y : WeakVertex) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ P {ω | R < (passageTime ω x y : ℝ)} ≤ ε := by
  let T : Config → ℝ≥0 := fun ω => passageTime ω x y
  let η : ProbabilityMeasure ℝ≥0 := ⟨Measure.map T P, inferInstance⟩
  have htight : IsTightMeasureSet {(η : Measure ℝ≥0)} := isTightMeasureSet_singleton
  obtain ⟨K, hK, hbound⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight) ε hε
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℝ≥0)
  let R : ℝ := |r| + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hrR : r ≤ R := by dsimp [R]; linarith [le_abs_self r]
  have htailSubset : {t : ℝ≥0 | R < (t : ℝ)} ⊆ Kᶜ := by
    intro t ht htk
    have hball := hr htk
    have hdist : dist t (0 : ℝ≥0) ≤ r := Metric.mem_closedBall.mp hball
    have htR : (t : ℝ) ≤ R := by
      have ht' : (t : ℝ) ≤ r := by simpa [NNReal.dist_eq] using hdist
      exact ht'.trans hrR
    exact (not_lt_of_ge htR) ht
  have htailMeas : MeasurableSet {t : ℝ≥0 | R < (t : ℝ)} := by
    exact measurableSet_lt measurable_const
      ((measurable_id : Measurable (fun t : ℝ≥0 => t)).coe_nnreal_real)
  refine ⟨R, hR, ?_⟩
  calc
    P {ω | R < (passageTime ω x y : ℝ)} =
        (η : Measure ℝ≥0) {t | R < (t : ℝ)} := by
          change P {ω | R < (passageTime ω x y : ℝ)} =
            (Measure.map T P) {t | R < (t : ℝ)}
          rw [Measure.map_apply (Shape.measurable_passageTime x y) htailMeas]
          rfl
    _ ≤ (η : Measure ℝ≥0) Kᶜ := measure_mono htailSubset
    _ ≤ ε := hbound (η : Measure ℝ≥0) (Set.mem_singleton (η : Measure ℝ≥0))

/-- The cocycle coordinate is eventually contained in a compact cylinder, uniformly over every
finite target index and square average. -/
theorem averagedFiniteTargetLaw_cocycleCoordinate_tight
    {P : Measure Config} [IsProbabilityMeasure P]
    {G : Config → WeakVertex → ℕ → WeakVertex} (hG : Measurable G)
    (hP : IsTranslationInvariant P) (x y : WeakVertex) {N : ℕ → ℕ}
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set WeakCoord, IsCompact K ∧ ∀ n,
      (averagedFiniteTargetLaw P G (N n) n : Measure WeakState)
        ((weakStateCoordinate (weakCocycleIndex x y)) ⁻¹' Kᶜ) ≤ ε := by
  obtain ⟨R, -, htail⟩ := exists_passageTime_tail_bound (P := P) x y hε
  let K : Set WeakCoord := weakCocycleCoordinateValue '' Metric.closedBall (0 : ℝ) R
  have hK : IsCompact K := compact_weakCocycleCoordinateBall R
  refine ⟨K, hK, fun n => ?_⟩
  have hA : MeasurableSet ((weakStateCoordinate (weakCocycleIndex x y)) ⁻¹' Kᶜ) :=
    (hK.isClosed.measurableSet.compl).preimage (measurable_weakStateCoordinate _)
  rw [averagedFiniteTargetLaw_apply hG (N n) n hA]
  have hterm (z : WeakVertex) :
      P ((fun ω => weakStateShift z (finiteTargetState G (N n) ω)) ⁻¹'
        ((weakStateCoordinate (weakCocycleIndex x y)) ⁻¹' Kᶜ)) ≤ ε := by
    have hsubset :
        (fun ω => weakStateShift z (finiteTargetState G (N n) ω)) ⁻¹'
          ((weakStateCoordinate (weakCocycleIndex x y)) ⁻¹' Kᶜ) ⊆
        (fun ω => latticeShift z ω) ⁻¹'
          {ω | R < (passageTime ω x y : ℝ)} := by
      intro ω hω
      have hcoord : weakStateCoordinate (weakCocycleIndex x y)
          (weakStateShift z (finiteTargetState G (N n) ω)) ∉ K := hω
      have hlarge : R < |finiteTargetCocycle G ω (N n) (x + z) (y + z)| := by
        by_contra hnot
        have habs : |finiteTargetCocycle G ω (N n) (x + z) (y + z)| ≤ R := le_of_not_gt hnot
        have hball : finiteTargetCocycle G ω (N n) (x + z) (y + z) ∈
            Metric.closedBall (0 : ℝ) R := by
          simpa [Metric.mem_closedBall, Real.dist_eq] using habs
        have hmem : weakStateCoordinate (weakCocycleIndex x y)
            (weakStateShift z (finiteTargetState G (N n) ω)) ∈ K := by
          refine ⟨finiteTargetCocycle G ω (N n) (x + z) (y + z), hball, ?_⟩
          exact weakStateCoordinate_cocycle_sample G (N n) x y z ω
        exact hcoord hmem
      have hdom := finiteTargetCocycle_isDominated G ω (N n) (x + z) (y + z)
      have hT : R < (passageTime ω (x + z) (y + z) : ℝ) := lt_of_lt_of_le hlarge hdom
      have hshiftT : passageTime ω (x + z) (y + z) =
          passageTime (latticeShift z ω) x y := by
        exact (AhlbergHoffman.A2.passageTime_latticeShift z ω x y).symm
      change R < (passageTime (latticeShift z ω) x y : ℝ)
      rw [← hshiftT]
      exact hT
    calc
      _ ≤ P ((fun ω => latticeShift z ω) ⁻¹' {ω | R < (passageTime ω x y : ℝ)}) :=
        measure_mono hsubset
      _ = P {ω | R < (passageTime ω x y : ℝ)} := by
        calc
          _ = P ((AhlbergHoffman.Shape.shift z) ⁻¹'
              {ω | R < (passageTime ω x y : ℝ)}) := by
                rw [AhlbergHoffman.A2.latticeShift_eq_shift]
          _ = P {ω | R < (passageTime ω x y : ℝ)} :=
            (hP.measurePreserving_shift z).measure_preimage
              ((measurableSet_lt measurable_const
                (Shape.measurable_passageTime_real x y)).nullMeasurableSet)
      _ ≤ ε := htail
  have hsum :
      ∑ z ∈ weakSquare n,
        P ((fun ω => weakStateShift z (finiteTargetState G (N n) ω)) ⁻¹'
          ((weakStateCoordinate (weakCocycleIndex x y)) ⁻¹' Kᶜ)) ≤
        ((weakSquare n).card : ℝ≥0∞) * ε := by
    calc
      _ ≤ ∑ z ∈ weakSquare n, ε := by
        apply Finset.sum_le_sum
        intro z hz
        exact hterm z
      _ = _ := by simp
  calc
    _ = ((weakSquare n).card : ℝ≥0∞)⁻¹ *
        ∑ z ∈ weakSquare n,
          P ((fun ω => weakStateShift z (finiteTargetState G (N n) ω)) ⁻¹'
            ((weakStateCoordinate (weakCocycleIndex x y)) ⁻¹' Kᶜ)) := rfl
    _ ≤ ((weakSquare n).card : ℝ≥0∞)⁻¹ *
        (((weakSquare n).card : ℝ≥0∞) * ε) := by gcongr
    _ = ε := by
      have hcard : ((weakSquare n).card : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (weakSquare_nonempty n).card_pos)
      rw [← mul_assoc, ENNReal.inv_mul_cancel hcard (by simp), one_mul]

end AhlbergHoffman.A2.PartB.Ideal
