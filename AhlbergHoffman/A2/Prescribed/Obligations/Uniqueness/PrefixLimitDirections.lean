/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection

/-!
# Prefix limits along directions converging to `u`
Part III, Section 5.2 ("each finite prefix of G_r(x) thus occurs on ordinary paths to arbitrarily large terminals arbitrarily close in angle to u, so G_r(x) is in D_x({u})").
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Prefix limits along directions converging to `u`** (Part III, Section 5.2). If a path `g` is a
prefix limit of the geodesics from `x` to terminals tending to `{w n}` for every `n`, and `w n → u`, then `g` is a prefix limit of
the geodesics from `x` to terminals tending to `{u}`. -/
theorem mem_prefixLimitSet_of_tendsto_directions (ω : Config) (x : ℤ × ℤ) (w : ℕ → Plane)
    (u : Plane) (hw : Tendsto w atTop (𝓝 u)) (g : ℕ → ℤ × ℤ)
    (hg : ∀ n, g ∈ prefixLimitSet ω x {w n}) : g ∈ prefixLimitSet ω x {u} := by
  rw [mem_prefixLimitSet_iff]
  intro m j
  have hpos : (0 : ℝ) < 1 / (2 * ((j : ℝ) + 1)) := by positivity
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hw _ hpos).exists
  obtain ⟨z, hz, p, hp, hlen, hpre⟩ := mem_prefixLimitSet_iff.mp (hg n) m (3 * j + 1)
  obtain ⟨hz1, hz2⟩ := hz
  refine ⟨z, ⟨?_, ?_⟩, p, hp, hlen, hpre⟩
  · have : ((j + 1 : ℕ) : ℤ) ≤ ((3 * j + 1 + 1 : ℕ) : ℤ) := by push_cast; omega
    exact lt_of_le_of_lt this hz1
  · rw [Metric.infDist_singleton]
    have h3 : 1 / (((3 * j + 1 + 1 : ℕ) : ℝ)) ≤ 1 / (2 * ((j : ℝ) + 1)) := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    rw [Metric.infDist_singleton] at hz2
    have h4 : dist (unitDir z) u < 1 / (2 * ((j : ℝ) + 1)) + 1 / (2 * ((j : ℝ) + 1)) :=
      lt_of_le_of_lt (dist_triangle _ (w n) _)
        (add_lt_add (lt_of_lt_of_le hz2 h3) (by simpa [dist_comm] using hn))
    have h5 : 1 / (2 * ((j : ℝ) + 1)) + 1 / (2 * ((j : ℝ) + 1)) = 1 / (((j + 1 : ℕ) : ℝ)) := by
      push_cast
      field_simp
      ring
    rwa [h5] at h4

end AhlbergHoffman.A2.Prescribed
