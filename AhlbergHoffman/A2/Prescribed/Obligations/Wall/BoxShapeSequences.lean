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
public import AhlbergHoffman.A2.Statements.Main.MovingRoots
public import AhlbergHoffman.A2.PartA.References.MeanAux
public import AhlbergHoffman.Infra.Shape.Norm
public import AhlbergHoffman.Infra.Shape.Cylinder

/-!
# Box shape along sample-dependent sequences
Part II, Section 2 and (2.3) (eq:boxshape), used along sample-dependent sequences at Part II, Section 3.2.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Box shape along sample-dependent sequences** (Part II, (2.3) and Sections 2 and 3.2). Almost surely,
for every scale sequence `R_n → ∞` and all sequences of sites `a_n, b_n` of size `O(R_n)`,
`(T(a_n, b_n) - μ(b_n - a_n)) / R_n → 0`. -/
theorem ae_passageTime_sub_norm_tendsto (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ (R : ℕ → ℝ) (C : ℝ) (a b : ℕ → ℤ × ℤ), Tendsto R atTop atTop →
      (∀ n, ‖toPlane (a n)‖ ≤ C * R n) → (∀ n, ‖toPlane (b n)‖ ≤ C * R n) →
        Tendsto (fun n => ((passageTime ω (a n) (b n) : ℝ) - μ.1 (toPlane (b n - a n))) / R n)
          atTop (𝓝 0) := by
  filter_upwards [AhlbergHoffman.A2.ae_moving_roots_of_assumptionA2 P hP] with ω hω
  intro R C a b hR ha hb
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hR1 : ∀ᶠ n in atTop, 1 ≤ R n := hR.eventually_ge_atTop 1
  have hN : Tendsto (fun n => ⌈R n⌉₊) atTop atTop := tendsto_nat_ceil_atTop.comp hR
  have hmove := hN.eventually (hω |C| (ε / 4) (by positivity))
  filter_upwards [hR1, hmove] with n h1 h2
  have hRpos : 0 < R n := by linarith
  have hceil : R n ≤ (⌈R n⌉₊ : ℝ) := Nat.le_ceil _
  have hceil2 : (⌈R n⌉₊ : ℝ) < R n + 1 := Nat.ceil_lt_add_one hRpos.le
  have hbound : ∀ z : ℤ × ℤ, ‖toPlane z‖ ≤ C * R n →
      |(z.1 : ℝ)| ≤ |C| * (⌈R n⌉₊ : ℝ) ∧ |(z.2 : ℝ)| ≤ |C| * (⌈R n⌉₊ : ℝ) := by
    intro z hz
    have hz' : ‖toPlane z‖ ≤ |C| * (⌈R n⌉₊ : ℝ) :=
      hz.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) hRpos.le).trans
        (mul_le_mul_of_nonneg_left hceil (abs_nonneg C)))
    exact ⟨(Shape.abs_fst_le_norm_toPlane z).trans hz',
      (Shape.abs_snd_le_norm_toPlane z).trans hz'⟩
  have hdiff := h2 (a n) (b n) (hbound _ (ha n)) (hbound _ (hb n))
  have hclose : |(passageTime ω (a n) (b n) : ℝ) - μ.1 (toPlane (b n - a n))| ≤
      ε / 4 * (⌈R n⌉₊ : ℝ) := by
    by_cases hz : b n - a n = 0
    · have hab : b n = a n := sub_eq_zero.mp hz
      rw [hz, hab, Shape.passageTime_self, Shape.toPlane_zero, map_zero, NNReal.coe_zero,
        sub_zero, abs_zero]
      positivity
    · rw [← AhlbergHoffman.A2.PartA.timeConstant_eq_shapeNorm_of_isShapeNorm P hP μ hμ hz]
      exact hdiff
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hRpos, div_lt_iff₀ hRpos]
  nlinarith [mul_pos hε hRpos]

end AhlbergHoffman.A2.Prescribed
