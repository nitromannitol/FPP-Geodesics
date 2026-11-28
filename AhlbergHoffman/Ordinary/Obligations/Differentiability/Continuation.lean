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
public import AhlbergHoffman.Infra.Shape.Moments
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.R413.Glue.Events
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.Connection
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.ConnectionCost

/-!
# The continuation succeeds with probability at least `q/2`

Source: Part I, Section 5 (the continuation succeeds with probability at least q0/2).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The continuation succeeds with probability at least `q/2`** (Part I, Section 5). Under the broader law, with
`m₀ > 0`, `|b| ≤ 1`, `K ≥ 0` and `q > 0` there are `C` and `w₀` such that, whenever `w ≥ w₀`, `21 w ≤ h*` and the
narrow crossing events `E(w, n)` have probability above `q` for all `n` in `[h* - 20 w, 2h* + 20 w]`, every vertex `v`
and every column `J ∈ [x(v) + h*, x(v) + 2h*]` are joined by a continuation of probability at least `q/2`. -/
theorem exists_measure_contEvent_ge (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (m₀ a b K : ℝ) (hb : |b| ≤ 1) (hm₀ : 0 < m₀) (hK : 0 ≤ K) (q : ℝ≥0∞) (hq : 0 < q) :
    ∃ (C : ℝ) (w₀ : ℕ), ∀ w hstar : ℕ, w₀ ≤ w → 21 * w ≤ hstar →
      (∀ n : ℕ, hstar ≤ n + 20 * w → n ≤ 2 * hstar + 20 * w → q < P (crossingEvent m₀ b K w n)) →
      ∀ (v : ℤ × ℤ) (J : ℤ), v.1 + hstar ≤ J → J ≤ v.1 + 2 * hstar →
        q / 2 ≤ P ({ω : Config | ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), R413.IsLPath z l ∧ z 0 = v ∧ (z l).1 = J ∧
        (∀ k < l, R413.linZ m₀ a b v < R413.linZ m₀ a b (z k) ∨
          R413.linZ m₀ a b v < R413.linZ m₀ a b (z (k + 1))) ∧
        (∀ k ≤ l, |(((z k).1 - v.1 : ℤ) : ℝ)| ≤ 2 * hstar + C * w ∧
          |R413.rc b (z k) - R413.rc b v| ≤ C * w) ∧
        R413.segCost ω z 0 l ≤ R413.linZ m₀ a b (z l) - R413.linZ m₀ a b v + C * w}) := by
  obtain ⟨F, hF, hiid⟩ := hP.exists_isIIDWeights
  obtain ⟨C', w₁, hC', hcost⟩ := exists_measure_connection_cost_gt_le P hP q hq
  refine ⟨C' + K + 16 * |a| + 100, max w₁ 1, fun w hstar hw hh hcross v J hJ₁ hJ₂ => ?_⟩
  have hw₁ : w₁ ≤ w := le_trans (le_max_left _ _) hw
  have hw1 : 1 ≤ w := le_trans (le_max_right _ _) hw
  obtain ⟨o, n, Eraw, Sh, Sv, hn₁, hn₂, -, hEraw, hShSv, hsub⟩ :=
    exists_subset_contEvent_of_crossing m₀ a b K hb hm₀ hK w hstar hw1 hh v J hJ₁ hJ₂
  have hbad := hcost w hw₁ Eraw Sh Sv hEraw hShSv
  have hsub' := hsub C' hC'
  set T : Set Config := {ω : Config | ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), R413.IsLPath z l ∧ z 0 = v ∧ (z l).1 = J ∧
        (∀ k < l, R413.linZ m₀ a b v < R413.linZ m₀ a b (z k) ∨
          R413.linZ m₀ a b v < R413.linZ m₀ a b (z (k + 1))) ∧
        (∀ k ≤ l, |(((z k).1 - v.1 : ℤ) : ℝ)| ≤ 2 * hstar + (C' + K + 16 * |a| + 100) * w ∧
          |R413.rc b (z k) - R413.rc b v| ≤ (C' + K + 16 * |a| + 100) * w) ∧
        R413.segCost ω z 0 l ≤ R413.linZ m₀ a b (z l) - R413.linZ m₀ a b v +
          (C' + K + 16 * |a| + 100) * w} with hT
  set Bad : Set Config := {ω : Config | (w : ℝ) < ∑ e ∈ Eraw, (ω e : ℝ)} ∪
        {ω : Config | C' * w < (Sh.map fun y => (Shape.hCost ω y : ℝ)).sum +
          (Sv.map fun y => (Shape.vCost ω y : ℝ)).sum} with hBad
  have hE : P ((fun ω : Config => ω ∘ ⇑(Bridge.edgeShift o)) ⁻¹' crossingEvent m₀ b K w n) =
      P (crossingEvent m₀ b K w n) := R413.measure_preimage_comp_edgeShift hiid o _
  have hqE : q < P ((fun ω : Config => ω ∘ ⇑(Bridge.edgeShift o)) ⁻¹' crossingEvent m₀ b K w n) := by
    rw [hE]
    exact hcross n hn₁ hn₂
  have hincl : (fun ω : Config => ω ∘ ⇑(Bridge.edgeShift o)) ⁻¹' crossingEvent m₀ b K w n ⊆ T ∪ Bad := by
    intro ω hω
    by_cases hb1 : (w : ℝ) < ∑ e ∈ Eraw, (ω e : ℝ)
    · exact Or.inr (Or.inl hb1)
    by_cases hb2 : C' * w < (Sh.map fun y => (Shape.hCost ω y : ℝ)).sum +
          (Sv.map fun y => (Shape.vCost ω y : ℝ)).sum
    · exact Or.inr (Or.inr hb2)
    exact Or.inl (hsub' ⟨⟨hω, not_lt.1 hb1⟩, not_lt.1 hb2⟩)
  have hq_top : q ≠ ⊤ := by
    intro h
    rw [h] at hqE
    exact not_top_lt hqE
  have hle : q ≤ P T + q / 2 :=
    calc q ≤ _ := hqE.le
      _ ≤ P (T ∪ Bad) := measure_mono hincl
      _ ≤ P T + P Bad := measure_union_le _ _
      _ ≤ P T + q / 2 := by gcongr
  have hhalf : q / 2 ≠ ⊤ := ENNReal.div_ne_top hq_top (by norm_num)
  refine ENNReal.le_of_add_le_add_right hhalf ?_
  rw [ENNReal.add_halves]
  exact hle

end AhlbergHoffman.Ordinary
