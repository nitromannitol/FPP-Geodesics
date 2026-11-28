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
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.BoundarySwitch
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.StaircaseLine
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.WallLowerBoundAux

/-!
# Lower bound for the side distance
Part II, Section 3.1 (D(a,h) >= T(x,h) + (1-eta) T(a,x) - C_eta(x) for a < x <= h).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Lower bound for the side distance** (Part II, Section 3.1). On a configuration with rooted
shape, let the excess on a closed side of the staircase through `x` be sublinear in the sense that for every `ε > 0`
there is `C` with `D(w_{-k}, x) + D(x, h) - D(w_{-k}, h) ≤ ε k + C` for all `k` and all boundary vertices `h = ℓ n`,
`n ≥ 0`. Then for every `η > 0` there is `C` such that `D(a, h) ≥ T(x, h) + (1 - η) T(a, x) - C` for all boundary
vertices `a = ℓ(-i)`, `h = ℓ n`, `i, n ≥ 0`. -/
theorem sideDist_lower_bound (μ : PlaneNorm) (ω : Config) (hω : IsShapeConfig μ ω) (x : ℤ × ℤ)
    (w : List (ℤ × ℤ)) (hw : IsPeriodWord w) (S : Set (ℤ × ℤ))
    (hS : S = closedLeftSide (staircaseLine x w) ∨ S = closedRightSide (staircaseLine x w))
    (hE : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ k n : ℕ,
      (sideDist ω S (staircaseLine x w (-(k : ℤ) * (w.length : ℤ))) (staircaseLine x w 0)).toReal +
          (sideDist ω S (staircaseLine x w 0) (staircaseLine x w n)).toReal -
          (sideDist ω S (staircaseLine x w (-(k : ℤ) * (w.length : ℤ)))
            (staircaseLine x w n)).toReal ≤ ε * k + C)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, ∀ i n : ℕ, (passageTime ω (staircaseLine x w 0) (staircaseLine x w n) : ℝ) +
        (1 - η) * (passageTime ω (staircaseLine x w (-(i : ℤ))) (staircaseLine x w 0) : ℝ) - C ≤
      (sideDist ω S (staircaseLine x w (-(i : ℤ))) (staircaseLine x w n)).toReal := by
  set ℓ : ℤ → ℤ × ℤ := staircaseLine x w with hℓdef
  obtain ⟨hline, hl1, -, -⟩ := staircaseLine_isLine x w hw
  have hmetric : IsMetricConfig ω := hω.isMetricConfig
  have hℓ0 : ℓ 0 = x := staircaseLine_zero x w
  have hrange : Set.range ℓ ⊆ S := by
    rcases hS with rfl | rfl
    · exact range_subset_closedLeftSide _
    · exact range_subset_closedRightSide _
  have hL : (1 : ℤ) ≤ (w.length : ℤ) := by
    exact_mod_cast List.length_pos_iff.mpr hw.ne_nil
  -- linear growth of `T(ℓ(-i), x)`
  obtain ⟨c₁, c₂, hc₁, hlin⟩ := wallLowerBound_exists_linear_lower μ ω hω x
    (fun i : ℕ => ℓ (-(i : ℤ))) (fun i => by
      have h := hl1 0 (-(i : ℤ))
      rw [staircaseLine_zero] at h
      have h2 : |-(i : ℤ) - 0| = i := by simp
      rw [h2] at h
      exact h)
  obtain ⟨C, hC⟩ := hE (η * c₁) (mul_pos hη hc₁)
  refine ⟨C + η * c₂, fun i n => ?_⟩
  -- finiteness of the side distances between line vertices
  have hfin : ∀ {m n : ℤ}, m ≤ n → sideDist ω S (ℓ m) (ℓ n) ≠ ⊤ := fun hmn =>
    wallLowerBound_sideDist_lt_top ω hline hrange hmn
  have hTD : ∀ {m n : ℤ}, m ≤ n →
      (passageTime ω (ℓ m) (ℓ n) : ℝ) ≤ (sideDist ω S (ℓ m) (ℓ n)).toReal := by
    intro m n hmn
    have h := ENNReal.toReal_mono (hfin hmn) (passageTime_le_sideDist ω S (ℓ m) (ℓ n))
    simpa using h
  have hab : -(i : ℤ) * (w.length : ℤ) ≤ -(i : ℤ) := by
    have : (0 : ℤ) ≤ i := Int.natCast_nonneg i
    nlinarith
  have hbc : -(i : ℤ) ≤ 0 := by omega
  have hcd : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  have hfp := sideDist_four_point ω hmetric x w hw S hS hab hbc hcd
  have hfin_ad : sideDist ω S (ℓ (-(i : ℤ) * (w.length : ℤ))) (ℓ n) ≠ ⊤ := hfin (hab.trans (hbc.trans hcd))
  have hfin_bc : sideDist ω S (ℓ (-(i : ℤ))) (ℓ 0) ≠ ⊤ := hfin hbc
  have hfin_ac : sideDist ω S (ℓ (-(i : ℤ) * (w.length : ℤ))) (ℓ 0) ≠ ⊤ := hfin (hab.trans hbc)
  have hfin_bd : sideDist ω S (ℓ (-(i : ℤ))) (ℓ n) ≠ ⊤ := hfin (hbc.trans hcd)
  have hfp' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin_ac, hfin_bd⟩) hfp
  rw [ENNReal.toReal_add hfin_ad hfin_bc, ENNReal.toReal_add hfin_ac hfin_bd] at hfp'
  have hex := hC i n
  have hT1 := hTD hcd
  have hT2 := hTD hbc
  have hlin' : c₁ * i - c₂ ≤ (passageTime ω (ℓ (-(i : ℤ))) (ℓ 0) : ℝ) := by
    rw [hℓ0]
    exact hlin i
  nlinarith

end AhlbergHoffman.A2.Prescribed
