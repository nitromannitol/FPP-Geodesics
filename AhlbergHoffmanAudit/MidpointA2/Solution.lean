/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffmanAudit.MidpointA2.SolutionDefs
public import AhlbergHoffman.A2.Surface.Main.MidpointDecay
public import AhlbergHoffman.A2.Surface.Main.ChordIntersection
public import AhlbergHoffman.A2.Surface.Main.LineWindowIntersection
public import AhlbergHoffman.A2.Surface.Main.LineIntersectionOfLowerBound
public import AhlbergHoffman.A2.Surface.Main.LineIntersectionInProbability
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Release.ShapeLimit

/-!
# Solution: midpoint decay and the geodesics on straight lines under A2

The theorems of the MidpointA2 challenge, proved from the library. The definitions are an exact
copy of the challenge's, in the module `SolutionDefs`. The lattice, the weights, passage times,
geodesics, the shifts and symmetries, the time constant and the clauses of A2 coincide with the
library's (`AhlbergHoffman.grid`, `AhlbergHoffman.A2.latticeShift`,
`AhlbergHoffman.A2.AssumptionA2`, ...), by definition.

* Under A2 the library's shape norm `μ` (`AhlbergHoffman.A2.exists_isShapeNorm_of_assumptionA2`)
  equals the time constant on `ℤ²`. Since `μ(v) ≤ C |v|` (`AhlbergHoffman.Convex.exists_le_mul_norm`)
  and `|⌊n x⌋ − n x| ≤ 2` (`AhlbergHoffman.Release.norm_toPlane_floorPt_sub_le`),
  `|μ(⌊n x⌋) / n − μ(x)| ≤ 2 C / n`, so `shapeNorm P = μ`.

With these, the first five theorems are the library's `AhlbergHoffman.A2.midpoint_decay`,
`AhlbergHoffman.A2.geodesic_chord_intersection`,
`AhlbergHoffman.A2.geodesic_line_window_intersection`,
`AhlbergHoffman.A2.geodesic_line_intersection_of_lowerBound` and
`AhlbergHoffman.A2.geodesic_line_intersection_tendsto_probability`, and the companions come from
the library's shape norm.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffmanA2

namespace Bridge

/-- The shifts are the library's. -/
theorem latticeShift_eq : latticeShift = AhlbergHoffman.A2.latticeShift := rfl

/-- The configuration maps of the quarter turn and the reflection are the library's. -/
theorem rotateConfig_eq : rotateConfig = AhlbergHoffman.A2.rotateConfig := rfl

theorem reflectConfig_eq : reflectConfig = AhlbergHoffman.A2.reflectConfig := rfl

/-- Assumption A2 is the library's. -/
theorem assumptionA2 {P : Measure Config} (hP : AssumptionA2 P) :
    AhlbergHoffman.A2.AssumptionA2 P :=
  ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.1,
    hP.2.2.2.2.2.2.2⟩

/-- Under A2, `shapeNorm P` is the library's shape norm `μ`, which extends the time constant and is
the limit of `μ(⌊n x⌋) / n`. -/
theorem exists_shapeNorm {P : Measure Config} [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    ∃ μ : AhlbergHoffman.PlaneNorm, AhlbergHoffman.IsShapeNorm P μ ∧
      (∀ z : ℤ × ℤ, μ.1 (toPlane z) = timeConstant P z) ∧
      (∀ x : Plane, Tendsto (fun n : ℕ => timeConstant P (floorPt ((n : ℝ) • x)) / n) atTop
        (𝓝 (μ.1 x))) ∧
      shapeNorm P = ⇑μ.1 := by
  obtain ⟨μ, hμ, hagree, -⟩ :=
    @AhlbergHoffman.A2.exists_isShapeNorm_of_assumptionA2 P ‹_› (assumptionA2 hP)
  obtain ⟨C, hC0, hC⟩ := AhlbergHoffman.Convex.exists_le_mul_norm μ.1
  have hlim : ∀ x : Plane, Tendsto (fun n : ℕ => timeConstant P (floorPt ((n : ℝ) • x)) / n)
      atTop (𝓝 (μ.1 x)) := by
    intro x
    have hbound : ∀ n : ℕ, 0 < n →
        |timeConstant P (floorPt ((n : ℝ) • x)) / n - μ.1 x| ≤ 2 * C / n := by
      intro n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 : timeConstant P (floorPt ((n : ℝ) • x)) =
          μ.1 (toPlane (floorPt ((n : ℝ) • x))) := (hagree _).symm
      have h2 : μ.1 ((n : ℝ) • x) = n * μ.1 x := by
        rw [map_smul_eq_mul, Real.norm_natCast]
      have h3 : |μ.1 (toPlane (floorPt ((n : ℝ) • x))) - μ.1 ((n : ℝ) • x)| ≤ 2 * C := by
        calc |μ.1 (toPlane (floorPt ((n : ℝ) • x))) - μ.1 ((n : ℝ) • x)|
            ≤ μ.1 (toPlane (floorPt ((n : ℝ) • x)) - (n : ℝ) • x) := abs_sub_map_le_sub μ.1 _ _
          _ ≤ C * ‖toPlane (floorPt ((n : ℝ) • x)) - (n : ℝ) • x‖ := hC _
          _ ≤ C * 2 := mul_le_mul_of_nonneg_left
              (AhlbergHoffman.Release.norm_toPlane_floorPt_sub_le ((n : ℝ) • x)) hC0
          _ = 2 * C := mul_comm _ _
      have h4 : timeConstant P (floorPt ((n : ℝ) • x)) / n - μ.1 x =
          (μ.1 (toPlane (floorPt ((n : ℝ) • x))) - μ.1 ((n : ℝ) • x)) / n := by
        rw [h1, h2]
        field_simp
      rw [h4, abs_div, abs_of_pos hn']
      exact div_le_div_of_nonneg_right h3 hn'.le
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
      (tendsto_const_div_atTop_nhds_zero_nat (2 * C))
    exact (eventually_gt_atTop 0).mono fun n hn => by
      rw [Real.norm_eq_abs]
      exact hbound n hn
  exact ⟨μ, hμ, hagree, hlim, funext fun x => (hlim x).limUnder_eq⟩

end Bridge

/-! ## The theorems -/

/-- **Theorem 2.1 of Ahlberg and Hoffman under A2.** Under A2, if
`min(‖u_k‖_∞, ‖v_k‖_∞) → ∞`, the probability that some geodesic from `u_k` to `v_k` passes through
the origin tends to `0`; equivalently, the supremum of this probability over the pairs `u, v` with
`min(‖u‖_∞, ‖v‖_∞) ≥ R` tends to `0` as `R → ∞`. -/
theorem midpoint_decay (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    (∀ u v : ℕ → ℤ × ℤ,
      Tendsto (fun k => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|)) atTop atTop →
      Tendsto (fun k => P {ω | ∃ p : grid.Walk (u k) (v k), IsGeodesic ω p ∧
        (0 : ℤ × ℤ) ∈ p.support}) atTop (𝓝 0)) ∧
    Tendsto (fun R : ℕ => ⨆ (u : ℤ × ℤ) (v : ℤ × ℤ)
        (_ : (R : ℤ) ≤ min (max |u.1| |u.2|) (max |v.1| |v.2|)),
        P {ω | ∃ p : grid.Walk u v, IsGeodesic ω p ∧ (0 : ℤ × ℤ) ∈ p.support}) atTop (𝓝 0) := by
  have hprob : IsProbabilityMeasure P := ‹_›
  exact @AhlbergHoffman.A2.midpoint_decay P hprob (Bridge.assumptionA2 hP)

/-- **The chord.** Under A2, the expected number of vertices
of the geodesics from `0` to `v` on the chord `[0, v]` is `o(|v|)` as `|v| → ∞`. -/
theorem geodesic_chord_intersection (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    Tendsto (fun v : ℤ × ℤ => (∫⁻ ω, (({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧
        z ∈ p.support) ∧ toPlane z ∈ segment ℝ 0 (toPlane v)}.encard : ℕ∞) : ℝ≥0∞) ∂P) /
        ENNReal.ofReal ‖toPlane v‖) cofinite (𝓝 0) := by
  have hprob : IsProbabilityMeasure P := ‹_›
  exact @AhlbergHoffman.A2.geodesic_chord_intersection P hprob (Bridge.assumptionA2 hP)

/-- **Windows of the line.** Under A2, for every
fixed `M`, the expected number of vertices of the geodesics from `0` to `v` on the line
`L_{0,v} = ℝ v` within the box `[-M|v|, M|v|]²` is `o(|v|)` as `|v| → ∞`. -/
theorem geodesic_line_window_intersection (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (M : ℝ) :
    Tendsto (fun v : ℤ × ℤ => (∫⁻ ω, (({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧
        z ∈ p.support) ∧ (∃ t : ℝ, toPlane z = t • toPlane v) ∧
        |(z.1 : ℝ)| ≤ M * ‖toPlane v‖ ∧ |(z.2 : ℝ)| ≤ M * ‖toPlane v‖}.encard : ℕ∞) : ℝ≥0∞) ∂P) /
        ENNReal.ofReal ‖toPlane v‖) cofinite (𝓝 0) := by
  have hprob : IsProbabilityMeasure P := ‹_›
  exact @AhlbergHoffman.A2.geodesic_line_window_intersection P hprob (Bridge.assumptionA2 hP) M

/-- **The whole line under a positive lower bound.** Under A2, if every weight is almost surely at
least a constant `a₀ > 0`, the expected number
of vertices of the geodesics from `0` to `v` on the line `L_{0,v} = ℝ v` is `o(|v|)` as
`|v| → ∞`. -/
theorem geodesic_line_intersection_of_lowerBound (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (a₀ : ℝ) (ha₀ : 0 < a₀) (hlow : ∀ e : Edge, P {ω | a₀ ≤ (ω e : ℝ)} = 1) :
    Tendsto (fun v : ℤ × ℤ => (∫⁻ ω, (({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧
        z ∈ p.support) ∧ ∃ t : ℝ, toPlane z = t • toPlane v}.encard : ℕ∞) : ℝ≥0∞) ∂P) /
        ENNReal.ofReal ‖toPlane v‖) cofinite (𝓝 0) := by
  have hprob : IsProbabilityMeasure P := ‹_›
  exact @AhlbergHoffman.A2.geodesic_line_intersection_of_lowerBound P hprob
    (Bridge.assumptionA2 hP) a₀ ha₀ hlow

/-- **The whole line, in probability.** Under A2, the number
of vertices of the geodesics from `0` to `v` on the line `L_{0,v} = ℝ v`, divided by `|v|`, tends
to `0` in probability as `|v| → ∞`: for every `ε > 0` the probability that it exceeds `ε` tends to
`0`. -/
theorem geodesic_line_intersection_tendsto_probability (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun v : ℤ × ℤ => P {ω | ENNReal.ofReal (ε * ‖toPlane v‖) <
        (({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧ z ∈ p.support) ∧
          ∃ t : ℝ, toPlane z = t • toPlane v}.encard : ℕ∞) : ℝ≥0∞)}) cofinite (𝓝 0) := by
  have hprob : IsProbabilityMeasure P := ‹_›
  exact @AhlbergHoffman.A2.geodesic_line_intersection_tendsto_probability P hprob
    (Bridge.assumptionA2 hP) ε hε

/-! ## Companions -/

/-- Under A2, the limit defining `shapeNorm P x` exists, for every `x ∈ ℝ²`. -/
theorem tendsto_timeConstant_floorPt_div (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (x : Plane) :
    Tendsto (fun n : ℕ => timeConstant P (floorPt ((n : ℝ) • x)) / n) atTop
      (𝓝 (shapeNorm P x)) := by
  obtain ⟨μ, -, -, hlim, heq⟩ := Bridge.exists_shapeNorm hP
  rw [heq]
  exact hlim x

/-- Under A2, the shape norm extends the time constant. -/
theorem shapeNorm_toPlane (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (z : ℤ × ℤ) : shapeNorm P (toPlane z) = timeConstant P z := by
  obtain ⟨μ, -, hagree, -, heq⟩ := Bridge.exists_shapeNorm hP
  rw [heq]
  exact hagree z

/-- Under A2, the shape norm is a norm on `ℝ²`: a seminorm that vanishes only at `0`. -/
theorem shapeNorm_isNorm (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    ∃ ν : Seminorm ℝ Plane, (∀ x, ν x = shapeNorm P x) ∧ ∀ x, ν x = 0 → x = 0 := by
  obtain ⟨μ, -, -, -, heq⟩ := Bridge.exists_shapeNorm hP
  exact ⟨μ.1, fun x => (congrFun heq x).symm, μ.2⟩

/-- **The shape theorem** under A2, from the library. -/
theorem shape_theorem (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun z : ℤ × ℤ =>
      |(passageTime ω 0 z : ℝ) - shapeNorm P (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0) := by
  obtain ⟨μ, hμ, -, -, heq⟩ := Bridge.exists_shapeNorm hP
  rw [heq]
  exact hμ

end AhlbergHoffmanA2
