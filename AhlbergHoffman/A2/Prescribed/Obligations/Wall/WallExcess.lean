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
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.WallExcessAuxGeometry

/-!
# Monotone increments, the variables `V_{i,m}` and the telescoped excess
Part II, Section 3.1 (b_i decreasing and |b_i| <= D_i; V_{i,m} <= 2 D_i decreasing to 0; telescoped excess bound).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Monotone increments, the variables `V_{i,m}` and the telescoped excess** (Part II, Section 3.1). On a metric configuration let `D` be the intrinsic distance of a closed side of the staircase
with period word `w` (indices are those of the staircase `ℓ = staircaseLine x w`, `L = w.length`, `w_i = ℓ(i L)`),
`b_i(n) = D(w_i, ℓ n) - D(w_{i+1}, ℓ n)` for `n ≥ (i+1) L`, `X_i` its infimum and `V_{i,m} = b_i(w_{i+m}) - X_i`.
Then `b_i` decreases and `|b_i| ≤ D_i = D(w_i, w_{i+1})`; for `m ≥ 1`, `0 ≤ V_{i,m} ≤ 2 D_i` and `V_{i,m}` decreases
to `0` as `m → ∞`; and for `1 ≤ m ≤ k` and every boundary vertex `h = ℓ n`, `n ≥ 0`, the excess
`D(w_{-k}, x) + D(x, h) - D(w_{-k}, h)` is at most `Σ_{i=-k}^{-m} V_{i,m} + 2 Σ_{i=-m+1}^{-1} D_i`. -/
theorem wall_excess_bounds (ω : Config) (hω : IsMetricConfig ω) (x : ℤ × ℤ) (w : List (ℤ × ℤ))
    (hw : IsPeriodWord w) (S : Set (ℤ × ℤ))
    (hS : S = closedLeftSide (staircaseLine x w) ∨ S = closedRightSide (staircaseLine x w))
    (D : ℤ → ℤ → ℝ)
    (hD : ∀ m n : ℤ, D m n = (sideDist ω S (staircaseLine x w m) (staircaseLine x w n)).toReal)
    (X : ℤ → ℝ)
    (hX : ∀ i : ℤ, IsGLB {t : ℝ | ∃ n : ℤ, (i + 1) * (w.length : ℤ) ≤ n ∧
        t = D (i * (w.length : ℤ)) n - D ((i + 1) * (w.length : ℤ)) n} (X i))
    (V : ℤ → ℕ → ℝ)
    (hV : ∀ (i : ℤ) (m : ℕ), V i m = D (i * (w.length : ℤ)) ((i + m) * (w.length : ℤ)) -
        D ((i + 1) * (w.length : ℤ)) ((i + m) * (w.length : ℤ)) - X i) :
    (∀ (i n n' : ℤ), (i + 1) * (w.length : ℤ) ≤ n → n ≤ n' →
        D (i * (w.length : ℤ)) n' - D ((i + 1) * (w.length : ℤ)) n' ≤
          D (i * (w.length : ℤ)) n - D ((i + 1) * (w.length : ℤ)) n) ∧
      (∀ (i n : ℤ), (i + 1) * (w.length : ℤ) ≤ n →
        |D (i * (w.length : ℤ)) n - D ((i + 1) * (w.length : ℤ)) n| ≤
          D (i * (w.length : ℤ)) ((i + 1) * (w.length : ℤ))) ∧
      (∀ (i : ℤ) (m : ℕ), 1 ≤ m →
        0 ≤ V i m ∧ V i m ≤ 2 * D (i * (w.length : ℤ)) ((i + 1) * (w.length : ℤ))) ∧
      (∀ (i : ℤ) (m : ℕ), 1 ≤ m → V i (m + 1) ≤ V i m) ∧
      (∀ i : ℤ, Tendsto (fun m : ℕ => V i m) atTop (𝓝 0)) ∧
      ∀ (k m : ℕ), 1 ≤ m → m ≤ k → ∀ n : ℤ, 0 ≤ n →
        D (-(k : ℤ) * (w.length : ℤ)) 0 + D 0 n - D (-(k : ℤ) * (w.length : ℤ)) n ≤
          (∑ i ∈ Finset.Icc (-(k : ℤ)) (-(m : ℤ)), V i m) +
            2 * ∑ i ∈ Finset.Icc (-(m : ℤ) + 1) (-1),
              D (i * (w.length : ℤ)) ((i + 1) * (w.length : ℤ)) := by
  have hL : 0 < (w.length : ℤ) := by
    exact_mod_cast List.length_pos_iff.mpr hw.ne_nil
  obtain ⟨hsymm, htri, hself, hfour⟩ := wallExcess_realDist_props hω hw hS D hD
  exact wallExcess_abstract D (w.length : ℤ) hL hsymm htri hself hfour X hX V hV

end AhlbergHoffman.A2.Prescribed
