/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Core.Crossing
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.LongCrossing
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.ShortCrossing
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.RareLengthAux

/-!
# The first rare length

Source: Part I, Section 4 and (L1) ((L1): the first rare length; also Part I, Section 5: pairs of scales).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The first rare length** (Part I, Section 4 and (L1), (L1), and Part I, Section 5). Under the broader law, for `0 < q ≤ 1/4` there are
lengths `L(s)` for all large integer widths `s` with `L(s) ≤ s^3`, `P(E(s, L(s))) ≤ q`, `P(E(s, n)) > q` for
`1 ≤ n < L(s)`, `L(s)/s → ∞`; and for every integer base `B ≥ 2`, infinitely many `j` have `L(B^j) ≤ B^4 L(B^(j-1))`. -/
theorem exists_rareLength (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P) (μ : PlaneNorm)
    (hμ : IsShapeNorm P μ) (b : ℝ) (hb : |b| ≤ 1) (q : ℝ≥0∞) (hq0 : 0 < q) (hq4 : q ≤ 1 / 4) :
    ∃ (L : ℕ → ℕ) (s₁ : ℕ),
      (∀ s : ℕ, s₁ ≤ s → 1 ≤ L s ∧ L s ≤ s ^ 3 ∧ P (crossingEvent (μ.1 (R413.dirVec b)) b (R413.constK (R413.aLeft μ.1 b) (R413.aRight μ.1 b)) s (L s)) ≤ q ∧
        ∀ n : ℕ, 1 ≤ n → n < L s → q < P (crossingEvent (μ.1 (R413.dirVec b)) b (R413.constK (R413.aLeft μ.1 b) (R413.aRight μ.1 b)) s n)) ∧
      Tendsto (fun s : ℕ => (L s : ℝ) / s) atTop atTop ∧
      ∀ B : ℕ, 2 ≤ B → ∃ᶠ j : ℕ in atTop, L (B ^ j) ≤ B ^ 4 * L (B ^ (j - 1)) := by
  obtain ⟨F, hF, hiid⟩ := hP.exists_isIIDWeights
  refine RareLengthAux.exists_firstLength
    (fun s n : ℕ => P (crossingEvent (μ.1 (R413.dirVec b)) b (R413.constK (R413.aLeft μ.1 b) (R413.aRight μ.1 b)) s n))
    q hq0 (tendsto_measure_crossingEvent_pow_three P hP μ hμ b hb) fun C => ?_
  obtain ⟨s₀, hs₀⟩ := exists_forall_measure_compl_crossingEvent_le P hiid μ hμ b hb C (1 / 2) (by norm_num)
  refine ⟨s₀, fun s n hs hn1 hn => ?_⟩
  have hE := measurableSet_crossingEvent (μ.1 (R413.dirVec b)) b
    (R413.constK (R413.aLeft μ.1 b) (R413.aRight μ.1 b)) s n
  have hc := hs₀ s n hs hn1 hn
  have hsum := measure_add_measure_compl (μ := P) hE
  have h14 : q < 1 / 2 := lt_of_le_of_lt hq4 (by
    rw [one_div, one_div]
    exact ENNReal.inv_lt_inv.2 (by norm_num))
  refine lt_of_lt_of_le h14 ?_
  by_contra hlt
  rw [not_le] at hlt
  have : P (crossingEvent (μ.1 (R413.dirVec b)) b (R413.constK (R413.aLeft μ.1 b) (R413.aRight μ.1 b)) s n) +
      P (crossingEvent (μ.1 (R413.dirVec b)) b (R413.constK (R413.aLeft μ.1 b) (R413.aRight μ.1 b)) s n)ᶜ < 1 / 2 + 1 / 2 :=
    ENNReal.add_lt_add_of_lt_of_le (by simp) hlt hc
  rw [hsum, measure_univ, ENNReal.add_halves] at this
  exact lt_irrefl _ this

end AhlbergHoffman.Ordinary
