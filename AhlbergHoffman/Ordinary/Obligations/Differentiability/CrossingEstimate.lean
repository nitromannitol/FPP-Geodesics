/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Crossing
import AhlbergHoffman.Ordinary.Obligations.Differentiability.CrossingEstimateAuxAssembly

/-!
# (C): a crossing between two prescribed columns

Source: Part I, Section 3 ((C): a crossing between two prescribed columns).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **(C): a crossing between two prescribed columns** (Part I, Section 3). Under the broader law, for a direction
`u = (1, b)`, `|b| ≤ 1`, and for either one-sided derivative `a ∈ {a₋, a₊}` of `v ↦ μ(1, v)` at `b`, with
`F = m₀ x + a r` and fixed `R, ε > 0`: uniformly over the deterministic columns `i, j`, the probability that some path
inside the strip `|r| ≤ R s`, from column `i` to column `j` (it may leave the longitudinal interval between them), has
defect `t(P) - F(ΔP) < -ε s` tends to zero as `s → ∞`. -/
theorem exists_forall_measure_exists_isLPath_defect_lt_le (P : Measure Config) [IsProbabilityMeasure P]
    (hP : BroaderLaw P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (b : ℝ) (hb : |b| ≤ 1) (a : ℝ)
    (ha : a = R413.aLeft μ.1 b ∨ a = R413.aRight μ.1 b) (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) (δ : ℝ≥0∞)
    (hδ : 0 < δ) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ i j : ℤ,
      P {ω : Config | ∃ (z : ℕ → ℤ × ℤ) (n : ℕ), R413.IsLPath z n ∧ (z 0).1 = i ∧ (z n).1 = j ∧
        (∀ k ≤ n, |R413.rc b (z k)| ≤ R * s) ∧
        R413.segCost ω z 0 n < R413.linZ (μ.1 (R413.dirVec b)) a b (z n) -
          R413.linZ (μ.1 (R413.dirVec b)) a b (z 0) - ε * s} ≤ δ := by
  classical
  by_cases hδone : 1 ≤ δ
  · exact ⟨0, fun _ _ _ _ => prob_le_one.trans hδone⟩
  have hδlt : δ < 1 := lt_of_not_ge hδone
  have hδtop : δ ≠ ∞ := ne_of_lt (hδlt.trans (by simp))
  have hπ0 : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδtop
  have hπ1 : δ.toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hδlt.le
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ,
      (σ = 1 ∧ a = R413.aRight μ.1 b) ∨ (σ = -1 ∧ a = R413.aLeft μ.1 b) := by
    rcases ha with ha | ha
    · exact ⟨-1, Or.inr ⟨rfl, ha⟩⟩
    · exact ⟨1, Or.inl ⟨rfl, ha⟩⟩
  obtain ⟨s₀, hs₀⟩ := CrossingEstimateAux.exists_scale_stripEvent_le P hP μ hμ b hb a σ hσ
    R ε δ.toReal hR hε hπ0 hπ1
  refine ⟨s₀, fun s hs i j => ?_⟩
  simpa only [CrossingEstimateAux.stripEvent, sub_zero, ENNReal.ofReal_toReal hδtop] using
    hs₀ s hs i j

end AhlbergHoffman.Ordinary
