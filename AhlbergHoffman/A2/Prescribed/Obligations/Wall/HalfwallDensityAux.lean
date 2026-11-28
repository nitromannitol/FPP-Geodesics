/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.Basic
public import AhlbergHoffman.A2.Prescribed.Core.Staircase
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.HalfwallConstants
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.Density
public import AhlbergHoffman.Infra.Shape.Radial

/-!
# Helpers for `ae_halfwall_density`

The event `halfwallSet w η M` on which the halfwall inequality holds at the root `0` along the
staircase of the period word `w` with the constant `M`. It is measurable, covariant under the
lattice shift (`latticeShift c ω ∈ halfwallSet w η M` iff the inequality holds at `c` for `ω`),
and for fixed words and `η` the events with both words have positive probability for some `M`.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- The configurations at which the halfwall inequality with constant `M` holds at the root `0`
along the staircase of the word `w`. -/
@[expose] def halfwallSet (w : List (ℤ × ℤ)) (η : ℝ) (M : ℕ) : Set Config :=
  {ω | ∀ i n : ℕ, (1 - η) * (passageTime ω (staircaseLine 0 w (-(i : ℤ))) 0 : ℝ) - M ≤
    (passageTime ω (staircaseLine 0 w (-(i : ℤ))) (staircaseLine 0 w n) : ℝ) -
      passageTime ω 0 (staircaseLine 0 w n)}

/-- The staircase through `c` is the translate by `c` of the staircase through `0`. -/
theorem halfwallDensity_staircaseLine_zero_add (c : ℤ × ℤ) (w : List (ℤ × ℤ)) (n : ℤ) :
    staircaseLine 0 w n + c = staircaseLine c w n := by
  simp only [staircaseLine, zero_add]
  abel

/-- Covariance: `θ_c ω` satisfies the halfwall inequality at the root iff `ω` satisfies it at `c`. -/
theorem halfwallDensity_latticeShift_mem_iff (c : ℤ × ℤ) (ω : Config) (w : List (ℤ × ℤ)) (η : ℝ)
    (M : ℕ) :
    latticeShift c ω ∈ halfwallSet w η M ↔
      ∀ i n : ℕ, (1 - η) * (passageTime ω (staircaseLine c w (-(i : ℤ))) c : ℝ) - M ≤
        (passageTime ω (staircaseLine c w (-(i : ℤ))) (staircaseLine c w n) : ℝ) -
          passageTime ω c (staircaseLine c w n) := by
  simp only [halfwallSet, Set.mem_ofPred_eq, passageTime_latticeShift,
    halfwallDensity_staircaseLine_zero_add, zero_add]

/-- The event `halfwallSet w η M` is measurable. -/
theorem halfwallDensity_measurableSet (w : List (ℤ × ℤ)) (η : ℝ) (M : ℕ) :
    MeasurableSet (halfwallSet w η M) := by
  have h : halfwallSet w η M = ⋂ i : ℕ, ⋂ n : ℕ,
      {ω : Config | (1 - η) * (passageTime ω (staircaseLine 0 w (-(i : ℤ))) 0 : ℝ) - M ≤
        (passageTime ω (staircaseLine 0 w (-(i : ℤ))) (staircaseLine 0 w n) : ℝ) -
          passageTime ω 0 (staircaseLine 0 w n)} := by
    ext ω
    simp only [halfwallSet, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [h]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun n => ?_
  exact measurableSet_le
    ((measurable_const.mul (_root_.AhlbergHoffman.Shape.measurable_passageTime_real _ _)).sub
      measurable_const)
    ((_root_.AhlbergHoffman.Shape.measurable_passageTime_real _ _).sub
      (_root_.AhlbergHoffman.Shape.measurable_passageTime_real _ _))

/-- Raising the constant weakens the halfwall inequality. -/
theorem halfwallDensity_mono {w : List (ℤ × ℤ)} {η : ℝ} {M M' : ℕ} (h : M ≤ M') :
    halfwallSet w η M ⊆ halfwallSet w η M' := by
  intro ω hω i n
  have h1 := hω i n
  have h2 : (M : ℝ) ≤ M' := by exact_mod_cast h
  linarith

/-- For fixed period words and rational `η ∈ (0, 1)` there is a constant `M` for which the event
that both halfwall inequalities hold at the root with the constant `M` has positive probability. -/
theorem halfwallDensity_exists_pos (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {w₁ w₂ : List (ℤ × ℤ)}
    (h₁ : IsPeriodWord w₁) (h₂ : IsPeriodWord w₂) {η : ℚ} (h0 : 0 < η) (h1 : η < 1) :
    ∃ M : ℕ, 0 < P (halfwallSet w₁ η M ∩ halfwallSet w₂ η M) := by
  by_contra hcon
  have hnull : P (⋃ M : ℕ, halfwallSet w₁ η M ∩ halfwallSet w₂ η M) = 0 :=
    measure_iUnion_null fun M =>
      by_contra fun h => hcon ⟨M, pos_iff_ne_zero.2 h⟩
  have hη0 : (0 : ℝ) < η := by exact_mod_cast h0
  have hη1 : (η : ℝ) < 1 := by exact_mod_cast h1
  have hae := ae_halfwall P hP μ hμ
  have hnot : ∀ᵐ ω ∂P, ω ∉ ⋃ M : ℕ, halfwallSet w₁ η M ∩ halfwallSet w₂ η M :=
    measure_eq_zero_iff_ae_notMem.1 hnull
  obtain ⟨ω, hω, hω'⟩ := (hae.and hnot).exists
  refine hω' ?_
  obtain ⟨M₁, hM₁⟩ := hω 0 w₁ h₁ η hη0 hη1
  obtain ⟨M₂, hM₂⟩ := hω 0 w₂ h₂ η hη0 hη1
  refine Set.mem_iUnion.2 ⟨max M₁ M₂, ?_, ?_⟩
  · exact halfwallDensity_mono (le_max_left _ _) hM₁
  · exact halfwallDensity_mono (le_max_right _ _) hM₂

end AhlbergHoffman.A2.Prescribed
