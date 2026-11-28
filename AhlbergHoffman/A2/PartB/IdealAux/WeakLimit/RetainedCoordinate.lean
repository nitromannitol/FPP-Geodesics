/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.JointMarginalLimit

/-!
# Coordinate laws determined by the retained mark

The environment and retained path coordinates are projections of the joint mark. Their laws are
therefore fixed throughout the square averages.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2.PartB.Ideal

/-- Read one coordinate of the marked state. -/
def weakStateCoordinate (i : WeakIndex) : WeakState → WeakCoord := fun w => w i

theorem measurable_weakStateCoordinate (i : WeakIndex) : Measurable (weakStateCoordinate i) :=
  measurable_pi_apply i

/-- Read a weight coordinate from the retained environment-family mark. -/
def retainedWeightCoordinate (e : Edge) :
    Config × (WeakVertex → ℕ → WeakVertex) → WeakCoord :=
  fun m => (m.1 e, ((0, 0), (0 : ℝ)))

/-- Read a path coordinate from the retained environment-family mark. -/
def retainedPathCoordinate (x : WeakVertex) (k : ℕ) :
    Config × (WeakVertex → ℕ → WeakVertex) → WeakCoord :=
  fun m => (0, (m.2 x k, (0 : ℝ)))

theorem measurable_retainedWeightCoordinate (e : Edge) :
    Measurable (retainedWeightCoordinate e) := by
  unfold retainedWeightCoordinate
  fun_prop

theorem measurable_retainedPathCoordinate (x : WeakVertex) (k : ℕ) :
    Measurable (retainedPathCoordinate x k) := by
  unfold retainedPathCoordinate
  fun_prop

theorem weakStateCoordinate_weight_sample (G : Config → WeakVertex → ℕ → WeakVertex)
    (N : ℕ) (e : Edge) (z : WeakVertex) (ω : Config) :
    weakStateCoordinate (weakWeightIndex e) (weakStateShift z (finiteTargetState G N ω)) =
      retainedWeightCoordinate e
        (weakStateRetainedMark (weakStateShift z (finiteTargetState G N ω))) := by
  rfl

theorem weakStateCoordinate_path_sample (G : Config → WeakVertex → ℕ → WeakVertex)
    (N : ℕ) (x : WeakVertex) (k : ℕ) (z : WeakVertex) (ω : Config) :
    weakStateCoordinate (weakFamilyIndex x k) (weakStateShift z (finiteTargetState G N ω)) =
      retainedPathCoordinate x k
        (weakStateRetainedMark (weakStateShift z (finiteTargetState G N ω))) := by
  rfl

/-- Equality on every translated finite-target sample is equality almost surely under the square
average. -/
theorem ae_eq_of_shiftedFiniteTarget
    {P : Measure Config} [IsProbabilityMeasure P]
    {G : Config → WeakVertex → ℕ → WeakVertex} (hG : Measurable G)
    {Y : Type*} [MeasurableSpace Y] [MeasurableEq Y]
    {f : Config × (WeakVertex → ℕ → WeakVertex) → Y} (hf : Measurable f)
    {g : WeakState → Y} (hg : Measurable g)
    (hshift : ∀ N z ω, g (weakStateShift z (finiteTargetState G N ω)) =
      f (weakStateRetainedMark (weakStateShift z (finiteTargetState G N ω))))
    (N n : ℕ) :
    g =ᵐ[(averagedFiniteTargetLaw P G N n : Measure WeakState)]
      fun w => f (weakStateRetainedMark w) := by
  rw [Filter.EventuallyEq, ae_iff]
  let bad : Set WeakState := {w | g w ≠ f (weakStateRetainedMark w)}
  have hbad : MeasurableSet bad :=
    (measurableSet_eq_fun hg (hf.comp measurable_weakStateRetainedMark)).compl
  change (averagedFiniteTargetLaw P G N n : Measure WeakState) bad = 0
  rw [averagedFiniteTargetLaw, finiteAverage_apply]
  have hterm (z : WeakVertex) :
      (shiftedFiniteTargetLaw P G N z : Measure WeakState) bad = 0 := by
    rw [shiftedFiniteTargetLaw_apply hG N z hbad]
    have hpre : (fun ω => weakStateShift z (finiteTargetState G N ω)) ⁻¹' bad = ∅ := by
      ext ω
      simp only [bad, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_ne_iff]
      exact hshift N z ω
    rw [hpre, measure_empty]
  simp [hterm]

/-- Mapping an averaged state by any measurable function of the retained mark is the fixed
push-forward of the retained joint law. -/
theorem averagedFiniteTargetLaw_map_of_retained
    {P : Measure Config} [IsProbabilityMeasure P]
    {G : Config → WeakVertex → ℕ → WeakVertex} (hG : Measurable G)
    (hcov : ∀ᵐ ω ∂P, ∀ z x, G (latticeShift z ω) x = fun n => G ω (x + z) n - z)
    (hP : IsTranslationInvariant P) {Y : Type*} [MeasurableSpace Y] [MeasurableEq Y]
    (f : Config × (WeakVertex → ℕ → WeakVertex) → Y) (hf : Measurable f)
    (g : WeakState → Y) (hg : Measurable g)
    (hshift : ∀ N z ω, g (weakStateShift z (finiteTargetState G N ω)) =
      f (weakStateRetainedMark (weakStateShift z (finiteTargetState G N ω)))) (N n : ℕ) :
    Measure.map g (averagedFiniteTargetLaw P G N n : Measure WeakState) =
      Measure.map f (retainedMarkLaw P G) := by
  have hae := ae_eq_of_shiftedFiniteTarget (P := P) (G := G) hG hf hg hshift N n
  calc
    Measure.map g (averagedFiniteTargetLaw P G N n : Measure WeakState) =
        Measure.map (fun w => f (weakStateRetainedMark w))
          (averagedFiniteTargetLaw P G N n : Measure WeakState) := Measure.map_congr hae
    _ = Measure.map f
        (Measure.map weakStateRetainedMark
          (averagedFiniteTargetLaw P G N n : Measure WeakState)) := by
            rw [Measure.map_map hf measurable_weakStateRetainedMark]
            congr 1
    _ = Measure.map f (retainedMarkLaw P G) := by
          rw [averagedFiniteTargetLaw_map_retainedMark hG hcov hP N n]

theorem averagedFiniteTargetLaw_map_weightCoordinate
    {P : Measure Config} [IsProbabilityMeasure P]
    {G : Config → WeakVertex → ℕ → WeakVertex} (hG : Measurable G)
    (hcov : ∀ᵐ ω ∂P, ∀ z x, G (latticeShift z ω) x = fun n => G ω (x + z) n - z)
    (hP : IsTranslationInvariant P) (e : Edge) (N n : ℕ) :
    Measure.map (weakStateCoordinate (weakWeightIndex e))
        (averagedFiniteTargetLaw P G N n : Measure WeakState) =
      Measure.map (retainedWeightCoordinate e) (retainedMarkLaw P G) := by
  exact averagedFiniteTargetLaw_map_of_retained hG hcov hP
    (retainedWeightCoordinate e) (measurable_retainedWeightCoordinate e)
    _ (measurable_weakStateCoordinate _) (fun N z ω =>
      weakStateCoordinate_weight_sample G N e z ω) N n

theorem averagedFiniteTargetLaw_map_pathCoordinate
    {P : Measure Config} [IsProbabilityMeasure P]
    {G : Config → WeakVertex → ℕ → WeakVertex} (hG : Measurable G)
    (hcov : ∀ᵐ ω ∂P, ∀ z x, G (latticeShift z ω) x = fun n => G ω (x + z) n - z)
    (hP : IsTranslationInvariant P) (x : WeakVertex) (k : ℕ) (N n : ℕ) :
    Measure.map (weakStateCoordinate (weakFamilyIndex x k))
        (averagedFiniteTargetLaw P G N n : Measure WeakState) =
      Measure.map (retainedPathCoordinate x k) (retainedMarkLaw P G) := by
  exact averagedFiniteTargetLaw_map_of_retained hG hcov hP
    (retainedPathCoordinate x k) (measurable_retainedPathCoordinate x k)
    _ (measurable_weakStateCoordinate _) (fun N z ω =>
      weakStateCoordinate_path_sample G N x k z ω) N n

end AhlbergHoffman.A2.PartB.Ideal
