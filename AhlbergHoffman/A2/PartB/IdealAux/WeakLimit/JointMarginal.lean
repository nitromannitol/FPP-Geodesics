/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.Laws

/-!
# The retained environment and path-family marginal

The finite-target arrows and cocycles may vary with the target index. The environment and the full
retained path family have exactly the same joint law in every shifted finite-target approximation.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace AhlbergHoffman.A2.PartB.Ideal

/-- The retained environmental mark read from a marked state. -/
def weakStateRetainedMark (w : WeakState) : Config × (WeakVertex → ℕ → WeakVertex) :=
  (weakStateEnv w, weakStateFamily w)

/-- The environmental pair consisting of the configuration and its retained path family. -/
def retainedMarkOf (G : Config → WeakVertex → ℕ → WeakVertex) (ω : Config) :
    Config × (WeakVertex → ℕ → WeakVertex) := (ω, G ω)

theorem measurable_weakStateRetainedMark : Measurable weakStateRetainedMark := by
  have hfamily : Measurable (weakStateFamily : WeakState → WeakVertex → ℕ → WeakVertex) := by
    apply measurable_pi_iff.2
    intro x
    exact measurable_weakStatePath x
  exact measurable_weakStateEnv.prodMk hfamily

theorem measurable_retainedMarkOf {G : Config → WeakVertex → ℕ → WeakVertex}
    (hG : Measurable G) : Measurable (retainedMarkOf G) :=
  measurable_id.prodMk hG

/-- The law of the retained environment-family mark. -/
noncomputable def retainedMarkLaw (P : Measure Config)
    (G : Config → WeakVertex → ℕ → WeakVertex) :
    Measure (Config × (WeakVertex → ℕ → WeakVertex)) :=
  Measure.map (retainedMarkOf G) P

/-- Every shifted finite-target law retains the exact joint environment-family law. -/
theorem shiftedFiniteTargetLaw_map_retainedMark
    {P : Measure Config} [IsProbabilityMeasure P]
    {G : Config → WeakVertex → ℕ → WeakVertex} (hG : Measurable G)
    (hcov : ∀ᵐ ω ∂P, ∀ z x, G (latticeShift z ω) x = fun n => G ω (x + z) n - z)
    (hP : IsTranslationInvariant P) (N : ℕ) (z : WeakVertex) :
    Measure.map weakStateRetainedMark (shiftedFiniteTargetLaw P G N z : Measure WeakState) =
      retainedMarkLaw P G := by
  change Measure.map weakStateRetainedMark
      (Measure.map (weakStateShift z) (Measure.map (finiteTargetState G N) P)) =
    Measure.map (retainedMarkOf G) P
  have hfun : (fun ω => weakStateRetainedMark
      (weakStateShift z (finiteTargetState G N ω))) =ᵐ[P]
        fun ω => retainedMarkOf G (latticeShift z ω) := by
    filter_upwards [hcov] with ω hω
    ext x n <;> simp [weakStateRetainedMark, retainedMarkOf, hω z]
  calc
    Measure.map weakStateRetainedMark
        (Measure.map (weakStateShift z) (Measure.map (finiteTargetState G N) P)) =
      Measure.map (fun ω => weakStateRetainedMark
        (weakStateShift z (finiteTargetState G N ω))) P := by
          rw [Measure.map_map measurable_weakStateRetainedMark
            (continuous_weakStateShift z).measurable,
            Measure.map_map (measurable_weakStateRetainedMark.comp
              (continuous_weakStateShift z).measurable)
              (measurable_finiteTargetState hG N)]
          rfl
    _ = Measure.map (fun ω => retainedMarkOf G (latticeShift z ω)) P :=
      Measure.map_congr hfun
    _ = Measure.map (retainedMarkOf G) (Measure.map (latticeShift z) P) := by
      simpa only [Function.comp_def] using
        (Measure.map_map (measurable_retainedMarkOf hG) (measurable_latticeShift z)).symm
    _ = Measure.map (retainedMarkOf G) P := by
      have hPmap : Measure.map (latticeShift z) P = P := by
        rw [AhlbergHoffman.A2.latticeShift_eq_shift]
        exact (hP.measurePreserving_shift z).map_eq
      rw [hPmap]

/-- Averaging translations also leaves the retained joint marginal unchanged. -/
theorem averagedFiniteTargetLaw_map_retainedMark
    {P : Measure Config} [IsProbabilityMeasure P]
    {G : Config → WeakVertex → ℕ → WeakVertex} (hG : Measurable G)
    (hcov : ∀ᵐ ω ∂P, ∀ z x, G (latticeShift z ω) x = fun n => G ω (x + z) n - z)
    (hP : IsTranslationInvariant P) (N n : ℕ) :
    Measure.map weakStateRetainedMark
        (averagedFiniteTargetLaw P G N n : Measure WeakState) = retainedMarkLaw P G := by
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply measurable_weakStateRetainedMark hA,
    averagedFiniteTargetLaw, finiteAverage_apply,
    retainedMarkLaw,
    Measure.map_apply (measurable_retainedMarkOf hG) hA]
  have hterm (z : WeakVertex) :
      (shiftedFiniteTargetLaw P G N z : Measure WeakState)
          (weakStateRetainedMark ⁻¹' A) =
        P ((retainedMarkOf G) ⁻¹' A) := by
    have hz := shiftedFiniteTargetLaw_map_retainedMark hG hcov hP N z
    have hzA := congrArg (fun μ : Measure _ => μ A) hz
    simpa only [Measure.map_apply measurable_weakStateRetainedMark hA,
      retainedMarkLaw, Measure.map_apply (measurable_retainedMarkOf hG) hA] using hzA
  have hsum :
      (∑ z ∈ weakSquare n,
        (shiftedFiniteTargetLaw P G N z : Measure WeakState)
          (weakStateRetainedMark ⁻¹' A)) =
        ((weakSquare n).card : ℝ≥0∞) * P ((retainedMarkOf G) ⁻¹' A) := by
    calc
      _ = ∑ _z ∈ weakSquare n, P ((retainedMarkOf G) ⁻¹' A) := by
        apply Finset.sum_congr rfl
        intro z hz
        exact hterm z
      _ = _ := by simp
  rw [hsum]
  have hcard : ((weakSquare n).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (weakSquare_nonempty n).card_pos)
  rw [← mul_assoc, ENNReal.inv_mul_cancel hcard (by simp), one_mul]

end AhlbergHoffman.A2.PartB.Ideal
