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
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.HalfwallDensityAux

/-!
# Both halfwall constants bounded at a site within `o(R)` of every point
Part II, Section 3.2 ("fix a deterministic M for which the event that this maximum is at most M has positive probability; by (2.2) the two staircase words can be started at a common c within o(R) of x, with both constants at most M").
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Both halfwall constants bounded at a site within `o(R)` of every point** (Part II, Section 3.2).
Almost surely, for every pair of period words `w₁, w₂` and rational `η ∈ (0, 1)` there is `M` such that for every `K` and
`ε > 0` and all large `N`, every `x` with `|x|_∞ ≤ K N` has a site `c` with `|c - x|_∞ ≤ ε N` at which the halfwall
inequality of `ae_halfwall` holds with the constant `M` for both words. -/
theorem ae_halfwall_density (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ (w₁ w₂ : List (ℤ × ℤ)), IsPeriodWord w₁ → IsPeriodWord w₂ → ∀ η : ℚ, 0 < η → η < 1 →
      ∃ M : ℕ, ∀ (K : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ x : ℤ × ℤ,
        max |(x.1 : ℝ)| |(x.2 : ℝ)| ≤ K * N →
          ∃ c : ℤ × ℤ, max |(c.1 : ℝ) - x.1| |(c.2 : ℝ) - x.2| ≤ ε * N ∧
            (∀ i n : ℕ, (1 - (η : ℝ)) * (passageTime ω (staircaseLine c w₁ (-(i : ℤ))) c : ℝ) - M ≤
              (passageTime ω (staircaseLine c w₁ (-(i : ℤ))) (staircaseLine c w₁ n) : ℝ) -
                passageTime ω c (staircaseLine c w₁ n)) ∧
            (∀ i n : ℕ, (1 - (η : ℝ)) * (passageTime ω (staircaseLine c w₂ (-(i : ℤ))) c : ℝ) - M ≤
              (passageTime ω (staircaseLine c w₂ (-(i : ℤ))) (staircaseLine c w₂ n) : ℝ) -
                passageTime ω c (staircaseLine c w₂ n)) := by
  have key : ∀ (w₁ w₂ : List (ℤ × ℤ)) (η : ℚ), ∀ᵐ ω ∂P, IsPeriodWord w₁ → IsPeriodWord w₂ →
      0 < η → η < 1 →
      ∃ M : ℕ, ∀ (K : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ x : ℤ × ℤ,
        max |(x.1 : ℝ)| |(x.2 : ℝ)| ≤ K * N →
          ∃ c : ℤ × ℤ, max |(c.1 : ℝ) - x.1| |(c.2 : ℝ) - x.2| ≤ ε * N ∧
            (∀ i n : ℕ, (1 - (η : ℝ)) * (passageTime ω (staircaseLine c w₁ (-(i : ℤ))) c : ℝ) - M ≤
              (passageTime ω (staircaseLine c w₁ (-(i : ℤ))) (staircaseLine c w₁ n) : ℝ) -
                passageTime ω c (staircaseLine c w₁ n)) ∧
            (∀ i n : ℕ, (1 - (η : ℝ)) * (passageTime ω (staircaseLine c w₂ (-(i : ℤ))) c : ℝ) - M ≤
              (passageTime ω (staircaseLine c w₂ (-(i : ℤ))) (staircaseLine c w₂ n) : ℝ) -
                passageTime ω c (staircaseLine c w₂ n)) := by
    intro w₁ w₂ η
    by_cases h : IsPeriodWord w₁ ∧ IsPeriodWord w₂ ∧ 0 < η ∧ η < 1
    · obtain ⟨h₁, h₂, h0, h1⟩ := h
      obtain ⟨M, hM⟩ := halfwallDensity_exists_pos P hP μ hμ h₁ h₂ h0 h1
      have hmeas : MeasurableSet (halfwallSet w₁ η M ∩ halfwallSet w₂ η M) :=
        (halfwallDensity_measurableSet w₁ η M).inter (halfwallDensity_measurableSet w₂ η M)
      filter_upwards [ae_exists_mem_near_of_measure_pos P hP hmeas hM] with ω hω
      intro _ _ _ _
      refine ⟨M, fun K ε hε => ?_⟩
      filter_upwards [hω K ε hε] with N hN x hx
      obtain ⟨v, hv, hd⟩ := hN x hx
      exact ⟨v, hd, (halfwallDensity_latticeShift_mem_iff v ω w₁ η M).1 hv.1,
        (halfwallDensity_latticeShift_mem_iff v ω w₂ η M).1 hv.2⟩
    · exact Filter.Eventually.of_forall fun ω h₁ h₂ h0 h1 => (h ⟨h₁, h₂, h0, h1⟩).elim
  filter_upwards [ae_all_iff.2 fun w₁ => ae_all_iff.2 fun w₂ => ae_all_iff.2 fun η =>
    key w₁ w₂ η] with ω hω w₁ w₂ h₁ h₂ η h0 h1
  exact hω w₁ w₂ η h₁ h₂ h0 h1

end AhlbergHoffman.A2.Prescribed
