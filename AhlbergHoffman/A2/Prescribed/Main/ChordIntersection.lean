/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Main.Slopes
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.A2.PartC.LineCountAux
public import AhlbergHoffman.A2.PartC.LineCountAux.Window
public import AhlbergHoffman.A2.PartC.LineCountAux.LowerBoundCount
public import AhlbergHoffman.A2.PartC.LineCountAux.LowerBoundMoment
public import AhlbergHoffman.A2.Core
public import Mathlib.Analysis.Convex.Segment
public import AhlbergHoffman.A2.Prescribed.Main.MidpointDecay

/-!
# Proof of `AhlbergHoffman.A2.geodesic_chord_intersection`

The statement is the same as that of `AhlbergHoffman/A2/Surface/Main/ChordIntersection.lean`. The proof assembles the lemmas of this development.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology
open AhlbergHoffman.A2.PartC

namespace AhlbergHoffman.A2.Prescribed.Main

/-- **Corollary 1.2 (a)**. Under A2, `E|Geo(0, v) ∩ [0, v]| = o(|v|)` as
`|v| → ∞`. -/
theorem geodesic_chord_intersection (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    Tendsto (fun v : ℤ × ℤ => (∫⁻ ω, (({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧
        z ∈ p.support) ∧ toPlane z ∈ segment ℝ 0 (toPlane v)}.encard : ℕ∞) : ℝ≥0∞) ∂P) /
        ENNReal.ofReal ‖toPlane v‖) cofinite (𝓝 0) :=
  by
  have hwindowOne : Tendsto (fun v : ℤ × ℤ =>
      (∫⁻ ω, (({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧
        z ∈ p.support) ∧ (∃ t : ℝ, toPlane z = t • toPlane v) ∧
        |(z.1 : ℝ)| ≤ ‖toPlane v‖ ∧ |(z.2 : ℝ)| ≤ ‖toPlane v‖}.encard : ℕ∞) : ℝ≥0∞) ∂P) /
        ENNReal.ofReal ‖toPlane v‖) cofinite (𝓝 0) := by
    simpa using
      (tendsto_line_window_intersection_of_uniform P hP 1
        ((midpoint_decay P hP).2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hwindowOne
    (fun _ => zero_le) ?_
  intro v
  apply ENNReal.div_le_div_right
  apply lintegral_mono
  intro ω
  change ((({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧ z ∈ p.support) ∧
    toPlane z ∈ segment ℝ 0 (toPlane v)}.encard : ℕ∞) : ℝ≥0∞)) ≤
    ((({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧ z ∈ p.support) ∧
      (∃ t : ℝ, toPlane z = t • toPlane v) ∧
      |(z.1 : ℝ)| ≤ ‖toPlane v‖ ∧ |(z.2 : ℝ)| ≤ ‖toPlane v‖}.encard : ℕ∞) : ℝ≥0∞))
  have hsubset :
      {z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧ z ∈ p.support) ∧
        toPlane z ∈ segment ℝ 0 (toPlane v)} ⊆
      {z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧ z ∈ p.support) ∧
        (∃ t : ℝ, toPlane z = t • toPlane v) ∧
        |(z.1 : ℝ)| ≤ ‖toPlane v‖ ∧ |(z.2 : ℝ)| ≤ ‖toPlane v‖} := by
    intro z hz
    rcases hz with ⟨hgeo, hsegment⟩
    rw [segment_eq_image] at hsegment
    rcases hsegment with ⟨t, ht, hzt⟩
    rcases ht with ⟨ht0, ht1⟩
    have hplane : toPlane z = t • toPlane v := by
      simpa using hzt.symm
    have htabs : |t| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hfst : (z.1 : ℝ) = t * (v.1 : ℝ) := by
      have h := congrArg (fun x : Plane => x 0) hplane
      simpa [Shape.toPlane_apply_zero, PiLp.smul_apply] using h
    have hsnd : (z.2 : ℝ) = t * (v.2 : ℝ) := by
      have h := congrArg (fun x : Plane => x 1) hplane
      simpa [Shape.toPlane_apply_one, PiLp.smul_apply] using h
    refine ⟨hgeo, ⟨t, hplane⟩, ?_, ?_⟩
    · calc
        |(z.1 : ℝ)| = |t| * |(v.1 : ℝ)| := by rw [hfst, abs_mul]
        _ ≤ 1 * |(v.1 : ℝ)| := mul_le_mul_of_nonneg_right htabs (abs_nonneg _)
        _ = |(v.1 : ℝ)| := one_mul _
        _ ≤ ‖toPlane v‖ := Shape.abs_fst_le_norm_toPlane v
    · calc
        |(z.2 : ℝ)| = |t| * |(v.2 : ℝ)| := by rw [hsnd, abs_mul]
        _ ≤ 1 * |(v.2 : ℝ)| := mul_le_mul_of_nonneg_right htabs (abs_nonneg _)
        _ = |(v.2 : ℝ)| := one_mul _
        _ ≤ ‖toPlane v‖ := Shape.abs_snd_le_norm_toPlane v
  exact_mod_cast Set.encard_mono hsubset

end AhlbergHoffman.A2.Prescribed.Main
