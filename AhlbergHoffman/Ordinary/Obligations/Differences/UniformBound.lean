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
public import AhlbergHoffman.Infra.Shape.Lattice
public import AhlbergHoffman.Ordinary.Obligations.Differences.DifferenceExistsBound
public import AhlbergHoffman.Ordinary.Obligations.Differences.UniformBoundAuxDensity
public import AhlbergHoffman.Ordinary.Obligations.Differences.UniformBoundAuxAssemble
public import AhlbergHoffman.R418.Metric.Box

/-!
# The uniform bound (7.4)

Source: Part I, Section 7 ((7.4): e_A(R) = o(R) uniformly over all terminals).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The uniform bound (7.4)** (Part I, Section 7). Under the broader law, almost surely, for every integer `A`
and every `ε > 0`, for all large `R` and all sites `a, b` in the box of half-width `A R` and every terminal `z`,
`|E_z(a, b)| ≤ ε R`, where `E_z(a, b) = T(a, z) − T(b, z) − μ(z − a) + μ(z − b)`. -/
theorem ae_differenceBound (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ A : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop, ∀ a b z : ℤ × ℤ,
      Shape.supNorm a ≤ A * R → Shape.supNorm b ≤ A * R →
      |(passageTime ω a z : ℝ) - passageTime ω b z - μ.1 (toPlane (z - a)) + μ.1 (toPlane (z - b))| ≤ ε * R := by
  obtain ⟨F, hF, hPF⟩ := hP.exists_isIIDWeights
  have hbox : ∀ᵐ ω ∂P, ∀ C : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ x y : ℤ × ℤ,
      (Shape.supNorm x : ℝ) ≤ C * m → (Shape.supNorm y : ℝ) ≤ C * m →
        |(passageTime ω x y : ℝ) - μ.1 (toPlane y - toPlane x)| ≤ ε * m :=
    ae_all_iff.2 fun C => R418.ae_boxshape hPF hμ (C : ℝ)
  have hgood : ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ω ∈ UniformBoundAux.goodSet μ ε K := by
    filter_upwards [ae_exists_difference_le P hP μ hμ] with ω hω ε hε
    obtain ⟨K, hK⟩ := hω ε hε
    exact ⟨K, hK⟩
  filter_upwards [hbox, UniformBoundAux.ae_density P hPF μ hgood] with ω hbox hdens A ε hε
  filter_upwards [UniformBoundAux.eventually_errTerm_le μ ω hbox hdens A ε hε] with R hR a b z ha hb
  have h1 := hR a b z ha hb
  have h2 := hR b a z hb ha
  rw [UniformBoundAux.errTerm_swap] at h2
  unfold UniformBoundAux.errTerm at h1 h2
  rw [abs_le]
  constructor <;> linarith

end AhlbergHoffman.Ordinary
