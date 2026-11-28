/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.R418.Rayb.Busemann

/-!
# Strict colours persist along representatives
Part II, Section 5.1 (a strict winner keeps its colour along its representative).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Strict colours persist along representatives** (Part II, (5.1) and Section 5.1). Let `H i` be
three represented ends with Busemann functions `B i`, and let the scores `S i = B i 0 + c i` carry constant
offsets. If colour `i` is the strict winner at a vertex `w`, it is the strict winner at every vertex of the
representative `H i w`: the score of `i` grows by the full cost `T(w, ·)` and each competitor by at most that
cost. -/
theorem isStrictColor_along_representative (ω : Config)
    (H : Fin 3 → ℤ × ℤ → ℕ → ℤ × ℤ) (B : Fin 3 → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (S : Fin 3 → ℤ × ℤ → ℝ) (c : Fin 3 → ℝ) (hS : ∀ i w, S i w = B i 0 w + c i)
    (i : Fin 3) (w : ℤ × ℤ) (hw : IsStrictColor S i w) (k : ℕ) :
    IsStrictColor S i (H i w k) := by
  -- the Busemann function of `H i 0` is the Busemann function of `H i w`
  have hBw : IsBusemann ω (H i w) (B i) := by
    obtain ⟨a, c, hac⟩ := (hH i).2 0 w
    intro x y
    have h1 := (hB i x y).comp (tendsto_add_atTop_nat a)
    rw [← tendsto_add_atTop_iff_nat c]
    refine h1.congr fun n => ?_
    simp only [Function.comp_apply, add_comm _ a, add_comm _ c, hac n]
  have hroot : H i w 0 = w := ((hH i).1 w).1
  -- calibration: the potential of `i` gains the full cost along its representative
  have hcal : B i w (H i w k) = (passageTime ω w (H i w k) : ℝ) := by
    have := R418.isBusemann_calibration hBw ((hH i).1 w).2 (Nat.zero_le k)
    rwa [hroot] at this
  have hadd : B i 0 (H i w k) = B i 0 w + (passageTime ω w (H i w k) : ℝ) := by
    rw [R418.isBusemann_add (hB i) 0 w (H i w k), hcal]
  intro j hj
  -- domination: a competitor gains at most the cost
  have hdom : B j 0 (H i w k) ≤ B j 0 w + (passageTime ω w (H i w k) : ℝ) := by
    have h1 := R418.isBusemann_add (hB j) 0 w (H i w k)
    have h2 := R418.isBusemann_abs_le (hB j) w (H i w k)
    have h3 := (abs_le.mp h2).2
    linarith only [h1, h3]
  have hwj := hw j hj
  rw [hS j, hS i, hadd]
  rw [hS j, hS i] at hwj
  linarith only [hdom, hwj]

end AhlbergHoffman.A2.Faces
