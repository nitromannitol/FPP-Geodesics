/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.BothArms.BranchingProbabilityBoundAuxGeometry
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Bigeo.Part1.ShiftAux

/-!
# Stationarity in the branching bound

Translating the configuration by `x` translates the branching event and the far event, so their probabilities do not
depend on the site; the far event is measurable and its probability is at most the supremum of the statement.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.BranchingProbabilityBoundAux

/-- The configurations with a branching vertex at `x`: two injective bigeodesics through `x` that share their past
and leave `x` by different steps. -/
def branchingSet (x : ℤ × ℤ) : Set Config :=
  {ω : Config | ∃ p q : ℤ → ℤ × ℤ, Function.Injective p ∧ IsBigeodesic ω p ∧
    Function.Injective q ∧ IsBigeodesic ω q ∧ p 0 = x ∧ q 0 = x ∧ (∀ i : ℤ, i ≤ 0 → p i = q i) ∧
    p 1 ≠ q 1}

/-- The branching event at `x` is the preimage of the one at `0` under the translation by `x`. -/
theorem branchingSet_eq_preimage (x : ℤ × ℤ) :
    branchingSet x = Shape.shift x ⁻¹' branchingSet 0 := by
  ext ω
  simp only [mem_preimage, branchingSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, q, hp, hpb, hq, hqb, hp0, hq0, hpq, hne⟩
    refine ⟨fun k => p k - x, fun k => q k - x, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k k' h
      exact hp (sub_left_inj.1 h)
    · exact (Bigeo.Part1.isBigeodesic_envAct_iff_aux ω x _).2 (by simpa only [sub_add_cancel] using hpb)
    · intro k k' h
      exact hq (sub_left_inj.1 h)
    · exact (Bigeo.Part1.isBigeodesic_envAct_iff_aux ω x _).2 (by simpa only [sub_add_cancel] using hqb)
    · simp [hp0]
    · simp [hq0]
    · intro i hi
      simp [hpq i hi]
    · intro h
      exact hne (sub_left_inj.1 h)
  · rintro ⟨p, q, hp, hpb, hq, hqb, hp0, hq0, hpq, hne⟩
    refine ⟨fun k => p k + x, fun k => q k + x, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k k' h
      exact hp (add_right_cancel h)
    · exact (Bigeo.Part1.isBigeodesic_envAct_iff_aux ω x _).1 hpb
    · intro k k' h
      exact hq (add_right_cancel h)
    · exact (Bigeo.Part1.isBigeodesic_envAct_iff_aux ω x _).1 hqb
    · simp [hp0]
    · simp [hq0]
    · intro i hi
      simp [hpq i hi]
    · intro h
      exact hne (add_right_cancel h)

/-- The branching event has the same probability at every site. -/
theorem measure_branchingSet {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) (x : ℤ × ℤ) : P (branchingSet x) = P (branchingSet 0) := by
  rw [branchingSet_eq_preimage x]
  exact (Shape.measurePreserving_shift hP x).measure_preimage_equiv _

/-- The excess of passage through `0` in a translated configuration. -/
theorem passExcess_shift (a : ℤ × ℤ) (ω : Config) (b z : ℤ × ℤ) :
    passExcess (Shape.shift a ω) 0 b z = passExcess ω a (b + a) (z + a) := by
  unfold passExcess
  rw [Shape.passageTime_shift, Shape.passageTime_shift, Shape.passageTime_shift, zero_add]

/-- The far event for `(a, b)` is the preimage of the excess event for `b - a` under the translation by `a`. -/
theorem farEvent_eq_preimage (R : ℕ) (a b : ℤ × ℤ) :
    farEvent R a b = Shape.shift a ⁻¹' excessEvent R (b - a) := by
  ext ω
  simp only [farEvent, excessEvent, mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b', hb', hx⟩
    refine ⟨b' - a, hb', ?_⟩
    rw [passExcess_shift, sub_add_cancel, sub_add_cancel]
    exact hx
  · rintro ⟨b'', hb'', hx⟩
    rw [passExcess_shift, sub_add_cancel] at hx
    exact ⟨b'' + a, by simpa using hb'', hx⟩

theorem measurable_passExcess (x b z : ℤ × ℤ) : Measurable fun ω : Config => passExcess ω x b z := by
  unfold passExcess
  exact ((Shape.measurable_passageTime_real b x).add (Shape.measurable_passageTime_real x z)).sub
    (Shape.measurable_passageTime_real b z)

theorem measurableSet_farEvent (R : ℕ) (a b : ℤ × ℤ) : MeasurableSet (farEvent R a b) := by
  have h : farEvent R a b = ⋃ b' : ℤ × ℤ, {_ω : Config | (R : ℝ) ≤ ‖toPlane (b' - a)‖} ∩
      {ω | passExcess ω a b' b ≤ 0} := by
    ext ω
    simp [farEvent]
  rw [h]
  exact MeasurableSet.iUnion fun b' => (MeasurableSet.const _).inter
    (measurableSet_le (measurable_passExcess a b' b) measurable_const)

theorem measurableSet_weightEvent (R : ℕ) (a b : ℤ × ℤ) : MeasurableSet (weightEvent R a b) := by
  unfold weightEvent
  split_ifs
  · exact MeasurableSet.univ
  · exact measurableSet_farEvent R a b

theorem mem_weightEvent_of_mem_retSet {ω : Config} {n : ℕ} {a b : ℤ × ℤ} (R : ℕ) (h : b ∈ retSet ω n a) :
    ω ∈ weightEvent R a b := by
  unfold weightEvent
  split_ifs
  · exact Set.mem_univ _
  · exact mem_farEvent_of_mem_retSet R h

/-- The probability of the weight event is at most the indicator of closeness plus the supremum `α_R`. -/
theorem measure_weightEvent_le {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure P]
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) (R : ℕ) (a b : ℤ × ℤ) :
    P (weightEvent R a b) ≤ (if ‖toPlane (b - a)‖ < (R : ℝ) then 1 else 0) +
      ⨆ z ∈ {z : ℤ × ℤ | (R : ℝ) ≤ ‖toPlane z‖}, P (excessEvent R z) := by
  unfold weightEvent
  split_ifs with h
  · rw [measure_univ]
    exact le_self_add
  · rw [farEvent_eq_preimage, (Shape.measurePreserving_shift hP a).measure_preimage_equiv, zero_add]
    exact le_iSup₂ (f := fun z (_ : z ∈ {z : ℤ × ℤ | (R : ℝ) ≤ ‖toPlane z‖}) => P (excessEvent R z))
      (b - a) (not_lt.1 h)

end AhlbergHoffman.Ordinary.BranchingProbabilityBoundAux
