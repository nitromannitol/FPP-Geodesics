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
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.FirstLevel
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.PointReflection
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.TwoApplicationsAuxColumns

/-!
# Two applications of (5.1) and the crossing estimate

Source: Part I, Section 5 (apply (5.1), reflect and reverse, apply (5.1) again, then (C) for each bounded pair of mesh columns).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Two applications of (5.1) and the crossing estimate** (Part I, Section 5). Suppose a continuation of probability at
least `p` exists from every site `v` to every column `J ∈ [x(v) + h*, x(v) + 2h*]` (`hcont`, as in `mul_measure_defect_lt_le_measure_continuation`), and
that every path event between two prescribed columns inside the strip `|r| ≤ Y + 2 C w` with defect `< -(d - 2 C w)` has
probability at most `δ'` (`hC`, the estimate (C)). Then `p²` times the probability of a path in `{|x| ≤ X, |r| ≤ Y}` with
defect `< -d` is at most `δ'` times the numbers of mesh columns `h* ∣ x` in the two enlarged ranges. -/
theorem mul_sq_measure_le_mul_mul_of_continuation (P : Measure Config) [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hP : IsIIDWeights P F) (m₀ a b : ℝ) (w hstar : ℕ)
    (hh : 1 ≤ hstar) (C X Y d : ℝ) (p δ' : ℝ≥0∞)
    (hcont : ∀ (v : ℤ × ℤ) (J : ℤ), v.1 + hstar ≤ J → J ≤ v.1 + 2 * hstar →
      p ≤ P ({ω : Config | ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), R413.IsLPath z l ∧ z 0 = v ∧ (z l).1 = J ∧
        (∀ k < l, R413.linZ m₀ a b v < R413.linZ m₀ a b (z k) ∨
          R413.linZ m₀ a b v < R413.linZ m₀ a b (z (k + 1))) ∧
        (∀ k ≤ l, |(((z k).1 - v.1 : ℤ) : ℝ)| ≤ 2 * hstar + C * w ∧
          |R413.rc b (z k) - R413.rc b v| ≤ C * w) ∧
        R413.segCost ω z 0 l ≤ R413.linZ m₀ a b (z l) - R413.linZ m₀ a b v + C * w}))
    (hC : ∀ i j : ℤ, P {ω : Config | ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), R413.IsLPath z l ∧ (z 0).1 = i ∧ (z l).1 = j ∧
        (∀ k ≤ l, |R413.rc b (z k)| ≤ Y + 2 * C * w) ∧
        R413.segCost ω z 0 l < R413.linZ m₀ a b (z l) - R413.linZ m₀ a b (z 0) - (d - 2 * C * w)} ≤ δ') :
    p ^ 2 * P {ω : Config | ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), R413.IsLPath z l ∧
        (∀ k ≤ l, |((z k).1 : ℝ)| ≤ X ∧ |R413.rc b (z k)| ≤ Y) ∧
        R413.segCost ω z 0 l < R413.linZ m₀ a b (z l) - R413.linZ m₀ a b (z 0) - d} ≤
      ((2 * ⌊(X + 2 * hstar + C * w) / hstar⌋₊ + 1 : ℕ) : ℝ≥0∞) *
        ((2 * ⌊(X + 4 * hstar + 2 * C * w) / hstar⌋₊ + 1 : ℕ) : ℝ≥0∞) * δ' := by
  classical
  -- the two column events and the bound `(C)` for each pair of columns
  have hC' : ∀ i j : ℤ, P (TwoApplicationsAux.pathEvent m₀ a b (X + 2 * hstar + C * w + 2 * hstar + C * w)
      (Y + C * w + C * w) (d - C * w - C * w) (TwoApplicationsAux.column i)
      (TwoApplicationsAux.column j)) ≤ δ' := by
    intro i j
    refine le_trans (measure_mono ?_) (hC i j)
    rintro ω ⟨z, l, hz, h0, hl, hr, hd⟩
    exact ⟨z, l, hz, h0, hl, fun k hk => by have := (hr k hk).2; linarith, by linarith⟩
  -- second application of (5.1) after reflection, for one end column `h * j` of the first step
  have hterm : ∀ j : ℤ, p * P (TwoApplicationsAux.pathEvent m₀ a b (X + 2 * hstar + C * w)
      (Y + C * w) (d - C * w) Set.univ (TwoApplicationsAux.column ((hstar : ℤ) * j))) ≤
      ((2 * ⌊(X + 4 * hstar + 2 * C * w) / hstar⌋₊ + 1 : ℕ) : ℝ≥0∞) * δ' := by
    intro j
    rw [TwoApplicationsAux.measure_pathEvent_neg P hP]
    have h2 := mul_measure_defect_lt_le_measure_continuation P hP m₀ a b w hstar hh C
      (X + 2 * hstar + C * w) (Y + C * w) (d - C * w) p
      (TwoApplicationsAux.column (-((hstar : ℤ) * j))) hcont
    refine le_trans (le_trans (mul_le_mul_right (measure_mono ?_) p) h2) ?_
    · rintro ω ⟨z, l, hz, h0, -, hr, hd⟩
      have h0' : -(z 0).1 = (hstar : ℤ) * j := h0
      exact ⟨z, l, hz, by show (z 0).1 = _; omega, hr, hd⟩
    · refine le_trans (TwoApplicationsAux.measure_pathEvent_mesh_le_sum P hh m₀ a b
        (X + 2 * hstar + C * w + 2 * hstar + C * w) (Y + C * w + C * w) (d - C * w - C * w)
        (TwoApplicationsAux.column (-((hstar : ℤ) * j))) (X + 4 * hstar + 2 * C * w)
        (by linarith)) ?_
      exact TwoApplicationsAux.sum_Icc_le _ δ' _ fun j' => hC' _ _
  -- first application of (5.1), then the split over the first end columns
  rw [pow_two, mul_assoc]
  have h1 := mul_measure_defect_lt_le_measure_continuation P hP m₀ a b w hstar hh C X Y d p
    Set.univ hcont
  refine le_trans (mul_le_mul_right (le_trans (mul_le_mul_right (measure_mono ?_) p) h1) p) ?_
  · rintro ω ⟨z, l, hz, hr, hd⟩
    exact ⟨z, l, hz, Set.mem_univ _, hr, hd⟩
  refine le_trans (mul_le_mul_right (TwoApplicationsAux.measure_pathEvent_mesh_le_sum P hh m₀ a b
    (X + 2 * hstar + C * w) (Y + C * w) (d - C * w) Set.univ (X + 2 * hstar + C * w) le_rfl) p) ?_
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun j _ => hterm j) ?_
  refine le_trans (TwoApplicationsAux.sum_Icc_le _ _ (fun _ => _) fun _ => le_rfl) ?_
  exact (mul_assoc _ _ _).symm.le

end AhlbergHoffman.Ordinary
