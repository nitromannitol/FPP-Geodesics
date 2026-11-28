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
public import AhlbergHoffman.R413.Lowering.HighEdges
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Infra.Shape.Radial

/-!
# Splicing a defective strip path into a passage time

Source: Part I, Section 3 (T(A,B') <= T(A,p) + t(P) + T(q,B') and additivity of F).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Splicing a defective strip path into a passage time** (Part I, Section 3). If a path from column `i` to column
`j` in the strip `|r - c| ≤ R s` has defect below `-ε s`, there are its end sites `p`, `q` such that, for all sites
`A`, `B`, `T(A, B) - F(B - A) + ε s ≤ [T(A, p) - F(p - A)] + [T(q, B) - F(B - q)]`. -/
theorem exists_passageTime_sub_le_of_strip_witness (m₀ a b R ε : ℝ) (s h : ℕ) (i j : ℤ) (l : ℕ) (ω : Config)
    (hω : ∃ (z : ℕ → ℤ × ℤ) (n : ℕ), R413.IsLPath z n ∧ (z 0).1 = i ∧ (z n).1 = j ∧
        (∀ k ≤ n, |R413.rc b (z k) - ((l * h : ℕ) : ℝ)| ≤ R * s) ∧
        R413.segCost ω z 0 n < R413.linZ m₀ a b (z n) - R413.linZ m₀ a b (z 0) - ε * s)
    (A B : ℤ × ℤ) :
    ∃ p q : ℤ × ℤ, p.1 = i ∧ q.1 = j ∧ |R413.rc b p - ((l * h : ℕ) : ℝ)| ≤ R * s ∧
      |R413.rc b q - ((l * h : ℕ) : ℝ)| ≤ R * s ∧
      (passageTime ω A B : ℝ) - (R413.linZ m₀ a b B - R413.linZ m₀ a b A) + ε * s ≤
        ((passageTime ω A p : ℝ) - (R413.linZ m₀ a b p - R413.linZ m₀ a b A)) +
        ((passageTime ω q B : ℝ) - (R413.linZ m₀ a b B - R413.linZ m₀ a b q)) := by
  obtain ⟨z, n, hz, h0, hn, hband, hlt⟩ := hω
  refine ⟨z 0, z n, h0, hn, hband 0 (Nat.zero_le _), hband n le_rfl, ?_⟩
  -- the vertex sequence is a walk, so `T(p, q) ≤ segCost`
  have hpq : (passageTime ω (z 0) (z n) : ℝ) ≤ R413.segCost ω z 0 n := by
    rw [← R413.walkCost_walkOfSeq ω z n hz]
    exact_mod_cast Shape.passageTime_le_walkCost ω (R413.walkOfSeq z n hz)
  -- two triangle inequalities
  have t1 : (passageTime ω A B : ℝ) ≤ passageTime ω A (z 0) + passageTime ω (z 0) B := by
    exact_mod_cast Shape.passageTime_triangle ω A (z 0) B
  have t2 : (passageTime ω (z 0) B : ℝ) ≤ passageTime ω (z 0) (z n) + passageTime ω (z n) B := by
    exact_mod_cast Shape.passageTime_triangle ω (z 0) (z n) B
  linarith

end AhlbergHoffman.Ordinary
