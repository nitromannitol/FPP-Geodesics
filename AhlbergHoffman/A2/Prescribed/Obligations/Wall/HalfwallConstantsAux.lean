/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Prescribed.Core.Staircase
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.WallLowerBound
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.HalfwallFromSides
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.SideStationary

/-!
# Helpers for the constants of `eq:halfwall`

The deterministic step of `ae_halfwall`: if the excess of the shifted configuration `θ_c ω` at the root `0` is
sublinear on both sides of the staircase through `0`, then on a shape configuration `ω` the half-wall inequality holds
at the site `c` with an integer constant.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- The staircase through `c` is the staircase through `0` translated by `c`. -/
theorem halfwallConstants_staircaseLine_zero_add (c : ℤ × ℤ) (w : List (ℤ × ℤ)) (m : ℤ) :
    staircaseLine 0 w m + c = staircaseLine c w m := by
  unfold staircaseLine
  abel

/-- Transport of the sublinear excess bound from the root `0` of `θ_c ω` to the root `c` of `ω`, and the
resulting lower bound for the side distance on one closed side. -/
theorem halfwallConstants_side_lower_bound (μ : PlaneNorm) (ω : Config) (hω : IsShapeConfig μ ω)
    (c : ℤ × ℤ) (w : List (ℤ × ℤ)) (hw : IsPeriodWord w) (S S' : Set (ℤ × ℤ))
    (hS' : S' = closedLeftSide (staircaseLine c w) ∨ S' = closedRightSide (staircaseLine c w))
    (hcov : ∀ a b : ℤ × ℤ, sideDist (latticeShift c ω) S a b = sideDist ω S' (a + c) (b + c))
    (hQ : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ k n : ℕ,
      (sideDist (latticeShift c ω) S (staircaseLine 0 w (-(k : ℤ) * (w.length : ℤ)))
          (staircaseLine 0 w 0)).toReal +
        (sideDist (latticeShift c ω) S (staircaseLine 0 w 0) (staircaseLine 0 w n)).toReal -
        (sideDist (latticeShift c ω) S (staircaseLine 0 w (-(k : ℤ) * (w.length : ℤ)))
          (staircaseLine 0 w n)).toReal ≤ ε * k + C)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, ∀ i n : ℕ, (passageTime ω (staircaseLine c w 0) (staircaseLine c w n) : ℝ) +
        (1 - η) * (passageTime ω (staircaseLine c w (-(i : ℤ))) (staircaseLine c w 0) : ℝ) - C ≤
      (sideDist ω S' (staircaseLine c w (-(i : ℤ))) (staircaseLine c w n)).toReal := by
  refine sideDist_lower_bound μ ω hω c w hw S' hS' (fun ε hε => ?_) η hη
  obtain ⟨C, hC⟩ := hQ ε hε
  refine ⟨C, fun k n => ?_⟩
  have h := hC k n
  rw [hcov, hcov, hcov] at h
  simpa only [halfwallConstants_staircaseLine_zero_add] using h

/-- **The deterministic half-wall step.** If the excess bound holds for `θ_c ω` on both closed sides of the staircase
through `0`, then `ω ∈ Ω_metric` satisfies the half-wall inequality of the staircase through `c` with a natural
number constant. -/
theorem halfwallConstants_of_shifted (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (ω : Config) (hω : IsShapeConfig μ ω) (c : ℤ × ℤ)
    (w : List (ℤ × ℤ)) (hw : IsPeriodWord w)
    (hQ : ∀ S : Set (ℤ × ℤ),
      (S = closedLeftSide (staircaseLine 0 w) ∨ S = closedRightSide (staircaseLine 0 w)) →
        ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ k n : ℕ,
          (sideDist (latticeShift c ω) S (staircaseLine 0 w (-(k : ℤ) * (w.length : ℤ)))
              (staircaseLine 0 w 0)).toReal +
            (sideDist (latticeShift c ω) S (staircaseLine 0 w 0) (staircaseLine 0 w n)).toReal -
            (sideDist (latticeShift c ω) S (staircaseLine 0 w (-(k : ℤ) * (w.length : ℤ)))
              (staircaseLine 0 w n)).toReal ≤ ε * k + C)
    (η : ℝ) (hη : 0 < η) (hη1 : η < 1) :
    ∃ M : ℕ, ∀ i n : ℕ, (1 - η) * (passageTime ω (staircaseLine c w (-(i : ℤ))) c : ℝ) - M ≤
      (passageTime ω (staircaseLine c w (-(i : ℤ))) (staircaseLine c w n) : ℝ) -
        passageTime ω c (staircaseLine c w n) := by
  have hcov := (sideDist_measurable_covariant_integrable P hP).2.1 c 0 w ω
  simp only [zero_add] at hcov
  obtain ⟨CL, hCL⟩ := halfwallConstants_side_lower_bound μ ω hω c w hw
    (closedLeftSide (staircaseLine 0 w)) (closedLeftSide (staircaseLine c w))
    (Or.inl rfl) (fun a b => (hcov a b).1) (hQ _ (Or.inl rfl)) η hη
  obtain ⟨CR, hCR⟩ := halfwallConstants_side_lower_bound μ ω hω c w hw
    (closedRightSide (staircaseLine 0 w)) (closedRightSide (staircaseLine c w))
    (Or.inr rfl) (fun a b => (hcov a b).2) (hQ _ (Or.inr rfl)) η hη
  set C : ℝ := max (max CL CR) 0 with hCdef
  have hC0 : 0 ≤ C := le_max_right _ _
  have hCLC : CL ≤ C := (le_max_left CL CR).trans (le_max_left _ _)
  have hCRC : CR ≤ C := (le_max_right CL CR).trans (le_max_left _ _)
  have hlow : ∀ S : Set (ℤ × ℤ),
      (S = closedLeftSide (staircaseLine c w) ∨ S = closedRightSide (staircaseLine c w)) →
        ∀ i n : ℕ, (passageTime ω (staircaseLine c w 0) (staircaseLine c w n) : ℝ) +
            (1 - η) * (passageTime ω (staircaseLine c w (-(i : ℤ))) (staircaseLine c w 0) : ℝ) - C ≤
          (sideDist ω S (staircaseLine c w (-(i : ℤ))) (staircaseLine c w n)).toReal := by
    intro S hS i n
    rcases hS with rfl | rfl
    · have := hCL i n
      linarith
    · have := hCR i n
      linarith
  have key := halfwall_of_sideDist_lower_bound ω hω.isMetricConfig c w hw η C hη.le hη1.le hC0 hlow
  refine ⟨⌈C⌉₊, fun i n => ?_⟩
  have h1 := key i n
  have h2 : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
  linarith

end AhlbergHoffman.A2.Prescribed
