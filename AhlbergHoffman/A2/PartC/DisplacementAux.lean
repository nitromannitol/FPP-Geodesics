/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.Statements.IsShapeNorm
import AhlbergHoffman.A2.Shape.Basic
import AhlbergHoffman.A2.Statements.AssumptionA2
import AhlbergHoffman.Infra.Convex.Basic
import AhlbergHoffman.R413.Travel.ShapeProb

/-! # Passage-time escape estimates for bounded displacement -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartC

/-- Along a deterministic sequence escaping in sup norm, the passage time from the origin
exceeds each fixed threshold with probability tending to one. -/
theorem tendsto_measure_le_passageTime_of_supNorm_escape
    (P : Measure Config) [IsProbabilityMeasure P] (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (u : ℕ → ℤ × ℤ)
    (hu : Tendsto (fun k => max |(u k).1| |(u k).2|) atTop atTop) (M : ℝ) :
    Tendsto (fun k => P {ω | (passageTime ω 0 (u k) : ℝ) ≤ M}) atTop (𝓝 0) := by
  obtain ⟨c, hc, hcμ⟩ := Convex.exists_pos_mul_norm_le μ.2
  let R : ℝ := 2 * M / c + 1
  have hMR : M < c / 2 * R := by
    dsimp [R]
    have hcne : c ≠ 0 := ne_of_gt hc
    field_simp
    nlinarith
  have hbad := R413.tendsto_measure_shapeBad (P := P) (μ := μ) hμ (by positivity : 0 < c / 2)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hbad.eventually (Iic_mem_nhds hε))
  let S : ℝ := max R K
  have hRS : R ≤ S := le_max_left _ _
  have hSprob : P (R413.shapeBad μ (c / 2) S) ≤ ε := hK S (le_max_right _ _)
  have hevNorm : ∀ᶠ k in atTop, S ≤ ‖toPlane (u k)‖ := by
    have hceil : S ≤ (⌈S⌉ : ℤ) := Int.le_ceil S
    filter_upwards [hu.eventually (eventually_ge_atTop (⌈S⌉ : ℤ))] with k hk
    let n : ℤ := max |(u k).1| |(u k).2|
    have hmax : (⌈S⌉ : ℤ) ≤ n := hk
    have hmaxReal : S ≤ (n : ℝ) := hceil.trans (by exact_mod_cast hmax)
    have hcoord := R413.toPlane_apply_le_norm (u k)
    have hmaxNorm : (n : ℝ) ≤ ‖toPlane (u k)‖ := by
      have h1 : (|(u k).1| : ℝ) ≤ ‖toPlane (u k)‖ := by exact_mod_cast hcoord.1
      have h2 : (|(u k).2| : ℝ) ≤ ‖toPlane (u k)‖ := by exact_mod_cast hcoord.2
      dsimp [n]
      simpa only [Int.cast_max, Int.cast_abs] using max_le h1 h2
    exact hmaxReal.trans hmaxNorm
  filter_upwards [hevNorm] with k hkNorm
  have hsub : {ω | (passageTime ω 0 (u k) : ℝ) ≤ M} ⊆ R413.shapeBad μ (c / 2) S := by
    intro ω hω
    by_contra hnot
    have hcontrol : |(passageTime ω 0 (u k) : ℝ) - μ.1 (toPlane (u k))| ≤
        (c / 2) * ‖toPlane (u k)‖ := by
      by_contra hlarge
      exact hnot ⟨u k, hkNorm, lt_of_not_ge hlarge⟩
    have hμu := hcμ (toPlane (u k))
    have habs : μ.1 (toPlane (u k)) - (passageTime ω 0 (u k) : ℝ) ≤
        |(passageTime ω 0 (u k) : ℝ) - μ.1 (toPlane (u k))| := by
      simpa only [neg_sub] using neg_le_abs ((passageTime ω 0 (u k) : ℝ) - μ.1 (toPlane (u k)))
    have hRnorm : R ≤ ‖toPlane (u k)‖ := hRS.trans hkNorm
    have hcontr : M < (passageTime ω 0 (u k) : ℝ) := by
      nlinarith [hMR, hRnorm, hc, hμu, hcontrol, habs]
    exact (not_lt_of_ge hω) hcontr
  calc
    P {ω | (passageTime ω 0 (u k) : ℝ) ≤ M} ≤ P (R413.shapeBad μ (c / 2) S) := measure_mono hsub
    _ ≤ ε := hSprob

/-- Midpoint decay when the two endpoints have a fixed displacement. -/
theorem tendsto_midpoint_of_const_displacement_aux (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (h : ℤ × ℤ) (u : ℕ → ℤ × ℤ)
    (hu : Tendsto (fun k => max |(u k).1| |(u k).2|) atTop atTop) :
    Tendsto (fun k => P {ω | 0 ∈ geoSet ω (u k) (u k + h)}) atTop (𝓝 0) := by
  obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  have hsmall := tendsto_measure_le_passageTime_of_supNorm_escape P μ hμ u hu
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hhalf : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((R413.tendsto_measure_lt_passageTime (P := P) h).eventually (Iic_mem_nhds hhalf))
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((hsmall M).eventually (Iic_mem_nhds hhalf))
  filter_upwards [eventually_ge_atTop K] with k hk
  let low : Set Config := {ω | (passageTime ω 0 (u k) : ℝ) ≤ M}
  let tail : Set Config := {ω | M < (passageTime ω (u k) (u k + h) : ℝ)}
  have hsplit : {ω | 0 ∈ geoSet ω (u k) (u k + h)} ⊆ low ∪ tail := by
    intro ω hω
    by_cases hlow : (passageTime ω 0 (u k) : ℝ) ≤ M
    · exact Or.inl hlow
    · right
      change M < (passageTime ω (u k) (u k + h) : ℝ)
      have hlarge : M < (passageTime ω 0 (u k) : ℝ) := lt_of_not_ge hlow
      obtain ⟨p, hp, hzero⟩ := AhlbergHoffman.A2.mem_geoSet.mp hω
      have hpass := AhlbergHoffman.A2.passageTime_le_of_mem_support ω p hzero
      have hsplitTime : (passageTime ω (u k) 0 : ℝ) ≤
          (passageTime ω (u k) (u k + h) : ℝ) := by
        calc
          (passageTime ω (u k) 0 : ℝ) ≤ (walkCost ω p : ℝ) := by exact_mod_cast hpass
          _ = (passageTime ω (u k) (u k + h) : ℝ) := by exact_mod_cast hp
      have hsymm : (passageTime ω 0 (u k) : ℝ) = (passageTime ω (u k) 0 : ℝ) := by
        exact_mod_cast AhlbergHoffman.Shape.passageTime_symm ω 0 (u k)
      rw [hsymm] at hlarge
      exact lt_of_lt_of_le hlarge hsplitTime
  have htail (k : ℕ) : P {ω | M < (passageTime ω (u k) (u k + h) : ℝ)} =
      P {ω | M < (passageTime ω 0 h : ℝ)} := by
    have hset : {ω | M < (passageTime ω (u k) (u k + h) : ℝ)} =
        latticeShift (u k) ⁻¹' {ω | M < (passageTime ω 0 h : ℝ)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      rw [AhlbergHoffman.A2.passageTime_latticeShift]
      simp [add_comm]
    rw [hset]
    exact (hP.ergodic.1 (u k)).measure_preimage
      (measurableSet_lt measurable_const
        (AhlbergHoffman.Shape.measurable_passageTime_real 0 h)).nullMeasurableSet
  have hbound : P {ω | 0 ∈ geoSet ω (u k) (u k + h)} ≤ P low + P tail := by
    calc
      _ ≤ P (low ∪ tail) := measure_mono hsplit
      _ ≤ P low + P tail := measure_union_le _ _
  calc
    P {ω | 0 ∈ geoSet ω (u k) (u k + h)} ≤ P low + P tail := hbound
    _ ≤ ε / 2 + ε / 2 := by
      refine add_le_add (hK k hk) ?_
      rw [htail k]
      exact hM M le_rfl
    _ = ε := ENNReal.add_halves ε

end AhlbergHoffman.A2.PartC
