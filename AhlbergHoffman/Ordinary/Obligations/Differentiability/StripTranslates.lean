/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Infra.Shape.Moments
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Ordinary.Core.Crossing
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.StripTranslatesAuxEvent

/-!
# The translated strips fail independently

Source: Part I, Section 3 (translates of the strip by l h e_2 have disjoint internal edge sets; P(J >= l) <= (1 - pi)^l).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The translated strips fail independently** (Part I, Section 3). Let `W l` be the event that there is a path from
column `i` to column `j` inside the strip `|r - l h| ≤ R s` with defect `t(P) - F(ΔP) < -ε s`, for the linear
functional `F = linZ m₀ a b` and the spacing `h = ⌈(2R + 4) s⌉`. The strips have disjoint internal edge sets, so the
probability that none of the first `L` events occurs is at most `(1 - P(W 0))^L`. -/
theorem measure_iInter_compl_strip_le_pow (P : Measure Config) [IsProbabilityMeasure P] {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) (m₀ a b R ε : ℝ) (_hR : 0 < R) (s : ℕ) (hs : 1 ≤ s)
    (i j : ℤ) (W : ℕ → Set Config)
    (hW : ∀ l : ℕ, W l = {ω : Config | ∃ (z : ℕ → ℤ × ℤ) (n : ℕ), R413.IsLPath z n ∧ (z 0).1 = i ∧ (z n).1 = j ∧
        (∀ k ≤ n, |R413.rc b (z k) - ((l * ⌈(2 * R + 4) * s⌉₊ : ℕ) : ℝ)| ≤ R * s) ∧
        R413.segCost ω z 0 n < R413.linZ m₀ a b (z n) - R413.linZ m₀ a b (z 0) - ε * s})
    (L : ℕ) :
    P (⋂ l ∈ Finset.range L, (W l)ᶜ) ≤ (1 - P (W 0)) ^ L := by
  classical
  set h : ℕ := ⌈(2 * R + 4) * s⌉₊ with hh
  have hWe : ∀ l : ℕ, W l = StripTranslatesAux.stripEvent m₀ a b R ε s i j ((l * h : ℕ) : ℝ) :=
    fun l => hW l
  have hmeas : ∀ l : ℕ, MeasurableSet (W l) := fun l => by
    rw [hWe l]
    exact StripTranslatesAux.measurableSet_stripEvent
  have hcyl : ∀ l ∈ Finset.range L, MeasurableSet[cylinderEvents
      (StripTranslatesAux.stripEdges b ((l * h : ℕ) : ℝ) (R * s))] (W l)ᶜ := fun l _ => by
    rw [hWe l]
    exact (Shape.measurableSet_cylinderEvents_of_dependsOn
      StripTranslatesAux.measurableSet_stripEvent StripTranslatesAux.dependsOn_stripEvent).compl
  have hdisj : ((Finset.range L : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun l : ℕ => StripTranslatesAux.stripEdges b ((l * h : ℕ) : ℝ) (R * s) :=
    fun l _ l' _ hll => StripTranslatesAux.disjoint_stripEdges
      (StripTranslatesAux.two_mul_lt_abs_sub hs hll)
  have hge : ∀ l : ℕ, P (W 0) ≤ P (W l) := fun l => by
    have h0 : ((0 * h : ℕ) : ℝ) = 0 := by simp
    have hv : R413.rc b ((0 : ℤ), ((l * h : ℕ) : ℤ)) = ((l * h : ℕ) : ℝ) := by
      simp [R413.rc]
    rw [hWe l, hWe 0, h0, ← hv]
    exact StripTranslatesAux.measure_stripEvent_zero_le hP _ rfl
  rw [Shape.measure_biInter_eq_prod hP (Finset.range L) hdisj hcyl]
  calc ∏ l ∈ Finset.range L, P (W l)ᶜ ≤ ∏ l ∈ Finset.range L, (1 - P (W 0)) :=
        Finset.prod_le_prod fun l _ => by
          rw [prob_compl_eq_one_sub (hmeas l)]
          exact tsub_le_tsub_left (hge l) 1
    _ = (1 - P (W 0)) ^ L := by simp

end AhlbergHoffman.Ordinary
