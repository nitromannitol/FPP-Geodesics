/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.ClockScale
public import AhlbergHoffman.Strict.Roads.IntervalDefect
public import AhlbergHoffman.Strict.R415.P2.Gauge.Interpolation
import Mathlib.Tactic

/-! # Grouped periods keep physical cost units

A new period consists of exactly `D` old
periods, including all partial-edge occurrences. No factor `1/n` appears.
-/

@[expose] public noncomputable section

open MeasureTheory Finset

namespace AhlbergHoffman.Strict.R415.P10

theorem sum_periodDifference (F : ℤ → ℝ) (a : ℤ) (m : ℕ) :
    (∑ k ∈ range m, (F (a+(k : ℤ)+1)-F (a+(k : ℤ)))) = F (a+(m : ℤ))-F a := by
  induction m with
  | zero => simp only [sum_range_zero,Nat.cast_zero,add_zero,sub_self]
  | succ m ih =>
    rw [sum_range_succ,ih]
    simp only [Nat.cast_add,Nat.cast_one,add_assoc]
    ring

theorem roadPeriodCost_eq_primitive (ω : Config) (R : ParametrizedWalk) (i : ℤ) :
    roadPeriodCost ω R i =
      Roads.interpolateSequence (Roads.costPrimitive ω R) (cutParameter R ((i+1 : ℤ) : ℝ))-
        Roads.interpolateSequence (Roads.costPrimitive ω R) (cutParameter R i) := by
  simpa only [roadPeriodCost,Roads.fractionalOccurrenceCost,Roads.occurrenceOverlap,Int.cast_add,Int.cast_one] using
    Roads.fractionalOccurrenceCost_eq_primitive ω R (P1.cutParameter_mono R (by linarith : (i : ℝ) ≤ (i : ℝ)+1))

theorem periodCost_scaleClock (ω : Config) (R : ParametrizedWalk) (D : ℕ+) (i : ℤ) :
    roadPeriodCost ω (Roads.scaleClock R D) i =
      ∑ k ∈ range (D : ℕ), roadPeriodCost ω R (i*(D : ℤ)+(k : ℤ)) := by
  simp_rw [roadPeriodCost_eq_primitive]
  rw [sum_periodDifference (fun j : ℤ => Roads.interpolateSequence (Roads.costPrimitive ω R) (cutParameter R j))]
  rw [Roads.scaleClock_cutParameter,Roads.scaleClock_cutParameter]
  change Roads.interpolateSequence (Roads.costPrimitive ω R) (cutParameter R (((i+1 : ℤ) : ℝ)*(D : ℝ)))-
    Roads.interpolateSequence (Roads.costPrimitive ω R) (cutParameter R ((i : ℝ)*(D : ℝ))) = _
  have hl : (i : ℝ)*(D : ℝ) = ((i*(D : ℤ) : ℤ) : ℝ) := by push_cast; rfl
  have hr : ((i+1 : ℤ) : ℝ)*(D : ℝ) = ((i*(D : ℤ)+(D : ℤ) : ℤ) : ℝ) := by push_cast; ring
  rw [hl,hr]

/-- The signed raw period on an arbitrary physical road rule. -/
def ruleSignedPeriod (h : Plane →L[ℝ] ℝ) (ω : Config) (R : ParametrizedWalk) (i : ℤ) : ℝ :=
  roadPeriodCost ω R i-h (walkPoint R (cutParameter R ((i+1 : ℤ) : ℝ))-walkPoint R (cutParameter R i))

theorem signedPeriod_scaleClock (h : Plane →L[ℝ] ℝ) (ω : Config)
    (R : ParametrizedWalk) (D : ℕ+) (i : ℤ) :
    ruleSignedPeriod h ω (Roads.scaleClock R D) i =
      ∑ k ∈ range (D : ℕ), ruleSignedPeriod h ω R (i*(D : ℤ)+(k : ℤ)) := by
  have ht := sum_periodDifference (fun j : ℤ => h (walkPoint R (cutParameter R j)))
    (i*(D : ℤ)) (D : ℕ)
  have ht' : (∑ k ∈ range (D : ℕ), h (walkPoint R (cutParameter R ((i*(D : ℤ)+(k : ℤ)+1 : ℤ) : ℝ))-
      walkPoint R (cutParameter R ((i*(D : ℤ)+(k : ℤ) : ℤ) : ℝ)))) =
      h (walkPoint R (cutParameter R ((i*(D : ℤ)+(D : ℤ) : ℤ) : ℝ)))-
        h (walkPoint R (cutParameter R ((i*(D : ℤ) : ℤ) : ℝ))) := by
    simpa only [map_sub] using ht
  simp only [ruleSignedPeriod]
  rw [sum_sub_distrib,periodCost_scaleClock,ht',map_sub,
    Roads.scaleClock_cutParameter,Roads.scaleClock_cutParameter]
  change _-(h (walkPoint R (cutParameter R (((i+1 : ℤ) : ℝ)*(D : ℝ))))-
    h (walkPoint R (cutParameter R ((i : ℝ)*(D : ℝ))))) = _
  have hl : (i : ℝ)*(D : ℝ) = ((i*(D : ℤ) : ℤ) : ℝ) := by push_cast; rfl
  have hr : ((i+1 : ℤ) : ℝ)*(D : ℝ) = ((i*(D : ℤ)+(D : ℤ) : ℤ) : ℝ) := by push_cast; ring
  rw [hl,hr]

/-- Integrability of grouped physical costs follows from the finite sum;
there is no new uniform-integrability requirement on the input road class. -/
theorem integrable_grouped_period {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (env : Ω → Config) (R : Ω → ParametrizedWalk) (D : ℕ+) (i : ℤ)
    (hi : ∀ j, Integrable (fun ω => roadPeriodCost (env ω) (R ω) j) Q) :
    Integrable (fun ω => roadPeriodCost (env ω) (Roads.scaleClock (R ω) D) i) Q := by
  simp_rw [periodCost_scaleClock]
  exact integrable_finsetSum _ (fun j _ => hi _)

theorem integral_grouped_signedPeriod_le {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (h : Plane →L[ℝ] ℝ) (env : Ω → Config) (R : Ω → ParametrizedWalk) (D : ℕ+) (i : ℤ) (β : ℝ)
    (hi : ∀ j, Integrable (fun ω => ruleSignedPeriod h (env ω) (R ω) j) Q)
    (hmean : ∀ j, (∫ ω, ruleSignedPeriod h (env ω) (R ω) j ∂Q) ≤ β) :
    Integrable (fun ω => ruleSignedPeriod h (env ω) (Roads.scaleClock (R ω) D) i) Q ∧
      (∫ ω, ruleSignedPeriod h (env ω) (Roads.scaleClock (R ω) D) i ∂Q) ≤ (D : ℝ)*β := by
  simp_rw [signedPeriod_scaleClock]
  refine ⟨integrable_finsetSum _ (fun j _ => hi _),?_⟩
  rw [integral_finsetSum _ (fun j _ => hi _)]
  exact (sum_le_sum (fun j _ => hmean _)).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])

end AhlbergHoffman.Strict.R415.P10
