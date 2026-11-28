/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Ordinary.Main.Differentiability
public import AhlbergHoffman.Ordinary.Obligations.Differences.OriginExcess
public import AhlbergHoffman.Ordinary.Obligations.Differences.SecantBoundAuxLimit
public import AhlbergHoffman.R418.Metric.Box

/-!
# The first secant

Source: Part I, Section 7 (first secant: limsup Δ_z(0,y)/R ≤ μ(Au+v) - Aμ(u), then A → ∞ and differentiability at u).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The first secant** (Part I, Section 7). Under the broader law, almost surely, for every unit `u`, every
`R n → ∞`, every `y n` with `y n / R n → v`, and every terminals `z n` with `|z n| / R n → ∞` and `ẑ n → u`, for every
`ε > 0` and all large `n`: `T(0, z n) - T(y n, z n) ≤ (Dμ(u) v + ε) R n`. -/
theorem ae_eventually_sub_le_fderiv_mul (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ u : Plane, ‖u‖ = 1 → ∀ R : ℕ → ℕ, Tendsto R atTop atTop → ∀ (y z : ℕ → ℤ × ℤ) (v : Plane),
      Tendsto (fun n => (R n : ℝ)⁻¹ • toPlane (y n)) atTop (𝓝 v) →
      Tendsto (fun n => ‖toPlane (z n)‖ / R n) atTop atTop → Tendsto (fun n => unitDir (z n)) atTop (𝓝 u) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        (passageTime ω 0 (z n) : ℝ) - passageTime ω (y n) (z n) ≤ (fderiv ℝ (⇑μ.1) u v + ε) * R n := by
  obtain ⟨F, hF, hPF⟩ := hP.exists_isIIDWeights
  have hbox : ∀ᵐ ω ∂P, ∀ C : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ x y : ℤ × ℤ,
      (Shape.supNorm x : ℝ) ≤ C * m → (Shape.supNorm y : ℝ) ≤ C * m →
        |(passageTime ω x y : ℝ) - μ.1 (toPlane y - toPlane x)| ≤ ε * m :=
    ae_all_iff.2 fun C => R418.ae_boxshape hPF hμ (C : ℝ)
  filter_upwards [hbox, ae_tendsto_passExcess_div_of_far_terminal P hP μ hμ] with ω hbox hexc u hu R hR y z v hy hz hzu
    ε hε
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  obtain ⟨A, hA1, hA⟩ := SecantBoundAux.exists_nat_sub_le_fderiv_add μ u v
    (Main.differentiableAt_of_broaderLaw P hP μ hμ u hu0) (ε / 2) (by positivity)
  filter_upwards [SecantBoundAux.eventually_sub_le_of_scale μ ω hbox hexc u hu R hR y z v hy hz hzu A hA1 (ε / 2)
    (by positivity)] with n hn
  refine hn.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  linarith

end AhlbergHoffman.Ordinary
