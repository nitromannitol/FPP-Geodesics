/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Strip
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Prescribed.Core.Staircase
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Infra.Planar.Lattice
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.StaircaseLine
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.HalfwallFromSidesAux
public import AhlbergHoffman.R418.Exist

/-!
# The halfwall inequality from the side bounds
Part II, Section 3.1 and (3.2) (from the side bound through the first staircase visit beyond x of a full-plane geodesic).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **The halfwall inequality from the side bounds** (Part II, Section 3.1). On a metric configuration, suppose for both
closed sides `S` of the staircase through `x` that `D_S(a, h) ≥ T(x, h) + (1 - η) T(a, x) - C` for all boundary vertices
`a = ℓ(-i)`, `h = ℓ n` (`i, n ≥ 0`), with `0 ≤ η ≤ 1`, `C ≥ 0`. Then `T(p, h) - T(x, h) ≥ (1 - η) T(p, x) - C` for all
boundary vertices `p = ℓ(-i)`, `h = ℓ n`. -/
theorem halfwall_of_sideDist_lower_bound (ω : Config) (hω : IsMetricConfig ω) (x : ℤ × ℤ)
    (w : List (ℤ × ℤ)) (hw : IsPeriodWord w) (η C : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hC : 0 ≤ C)
    (hlow : ∀ S : Set (ℤ × ℤ),
      (S = closedLeftSide (staircaseLine x w) ∨ S = closedRightSide (staircaseLine x w)) →
        ∀ i n : ℕ, (passageTime ω (staircaseLine x w 0) (staircaseLine x w n) : ℝ) +
            (1 - η) * (passageTime ω (staircaseLine x w (-(i : ℤ))) (staircaseLine x w 0) : ℝ) - C ≤
          (sideDist ω S (staircaseLine x w (-(i : ℤ))) (staircaseLine x w n)).toReal) :
    ∀ i n : ℕ, (1 - η) * (passageTime ω (staircaseLine x w (-(i : ℤ))) x : ℝ) - C ≤
      (passageTime ω (staircaseLine x w (-(i : ℤ))) (staircaseLine x w n) : ℝ) -
        passageTime ω x (staircaseLine x w n) := by
  intro i n
  obtain ⟨G, hG, -⟩ := hω.2.2 (staircaseLine x w (-(i : ℤ))) (staircaseLine x w n)
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [Nat.cast_zero, neg_zero, staircaseLine_zero, R418.Exist.passageTime_self,
      NNReal.coe_zero, mul_zero, zero_sub, sub_self]
    linarith only [hC]
  · have hℓ := (staircaseLine_isLine x w hw).1
    obtain ⟨j', j, i', m, hlt, hj, hi', ha, hb, hin⟩ :=
      halfwallAux_exists_cut hℓ G i n hi rfl rfl
    obtain ⟨seg, hseg, hsegsupp⟩ := halfwallAux_segment hG hlt.le hj
    obtain ⟨S, hS, hsideS⟩ : ∃ S : Set (ℤ × ℤ),
        (S = closedLeftSide (staircaseLine x w) ∨ S = closedRightSide (staircaseLine x w)) ∧
          ∀ t, j' ≤ t → t ≤ j → G.getVert t ∈ S := by
      rcases halfwallAux_side hℓ G hlt hj ha ⟨_, hb.symm⟩ hin with h | h
      · exact ⟨_, Or.inl rfl, h⟩
      · exact ⟨_, Or.inr rfl, h⟩
    have hD : sideDist ω S (G.getVert j') (G.getVert j) ≤
        ((passageTime ω (G.getVert j') (G.getVert j) : NNReal) : ENNReal) := by
      refine (sideDist_le_walkCost ω S seg ?_).trans (le_of_eq (by rw [hseg]))
      intro z hz
      obtain ⟨t, h1, h2, rfl⟩ := hsegsupp z hz
      exact hsideS t h1 h2
    have hsplit := halfwallAux_passageTime_split hG hlt.le hj
    rw [ha, hb] at hD hsplit
    have hDreal := ENNReal.toReal_mono ENNReal.coe_ne_top hD
    rw [ENNReal.coe_toReal] at hDreal
    have hl := hlow S hS i' m
    simp only [staircaseLine_zero] at hl
    have t1 := Shape.passageTime_triangle ω x (staircaseLine x w m) (staircaseLine x w n)
    have t2 := Shape.passageTime_triangle ω (staircaseLine x w (-(i : ℤ)))
      (staircaseLine x w (-(i' : ℤ))) x
    have t1' : (passageTime ω x (staircaseLine x w n) : ℝ) ≤
        passageTime ω x (staircaseLine x w m) + passageTime ω (staircaseLine x w m)
          (staircaseLine x w n) := by exact_mod_cast t1
    have t2' : (passageTime ω (staircaseLine x w (-(i : ℤ))) x : ℝ) ≤
        passageTime ω (staircaseLine x w (-(i : ℤ))) (staircaseLine x w (-(i' : ℤ))) +
          passageTime ω (staircaseLine x w (-(i' : ℤ))) x := by exact_mod_cast t2
    have n1 : (0 : ℝ) ≤ passageTime ω (staircaseLine x w (-(i : ℤ)))
      (staircaseLine x w (-(i' : ℤ))) := NNReal.coe_nonneg _
    have e1 : η * (passageTime ω (staircaseLine x w (-(i : ℤ)))
      (staircaseLine x w (-(i' : ℤ))) : ℝ) ≥ 0 := mul_nonneg hη n1
    have e2 : (1 - η) * (passageTime ω (staircaseLine x w (-(i : ℤ))) x : ℝ) ≤
        (1 - η) * (passageTime ω (staircaseLine x w (-(i : ℤ)))
          (staircaseLine x w (-(i' : ℤ))) + passageTime ω (staircaseLine x w (-(i' : ℤ))) x) :=
      mul_le_mul_of_nonneg_left t2' (by linarith only [hη1])
    nlinarith only [hl, hDreal, hsplit, t1', e1, e2]

end AhlbergHoffman.A2.Prescribed
