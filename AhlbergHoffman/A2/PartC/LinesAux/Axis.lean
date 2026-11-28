/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.PartC.Defs
public import AhlbergHoffman.A2.PartC.BranchAuxPacking
public import AhlbergHoffman.A2.PartC.MarkAux
public import AhlbergHoffman.Statements.IsBigeodesic
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import AhlbergHoffman.A2.PartC.LinesAux.Axis.Separation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Disjoint bigeodesics with straight velocities are parallel

This is the common-axis step in the proof that a stationary extension carries no disjoint
bigeodesics. The deterministic proof compares winding numbers above and below a path with
opposite velocities. The velocity estimates and planar argument are proved in `LinesAux/Axis/`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC

/-- Disjoint bigeodesics whose ends have opposite nonzero straight velocities share an axis. -/
theorem exists_smul_eq_of_disjoint_bigeodesics {ω : Config} (hω : IsMetricConfig ω)
    {ℓ₁ ℓ₂ : ℤ → ℤ × ℤ} (h₁ : IsBigeodesic ω ℓ₁) (h₂ : IsBigeodesic ω ℓ₂)
    (hdisj : Disjoint (range ℓ₁) (range ℓ₂)) {V₁ V₂ : Plane} (hV₁ : V₁ ≠ 0)
    (h₁f : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ₁ n)) atTop (𝓝 V₁))
    (h₁b : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ₁ (-(n : ℤ)))) atTop (𝓝 (-V₁)))
    (h₂f : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ₂ n)) atTop (𝓝 V₂))
    (h₂b : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ₂ (-(n : ℤ)))) atTop (𝓝 (-V₂))) :
    ∃ c : ℝ, V₂ = c • V₁ := by
  have h₁adj := (Glue.isLine_planar hω.1 h₁).adj
  have h₂adj := (Glue.isLine_planar hω.1 h₂).adj
  by_cases hx : V₁ 0 = 0
  · have hy : V₁ 1 ≠ 0 := by
      intro hy
      apply hV₁
      ext i
      fin_cases i
      · exact hx
      · exact hy
    have hx₂ : V₂ 0 = 0 := by
      by_contra hx₂
      have hs := Axis.slope_eq_of_disjoint_velocities h₂adj h₁adj hdisj.symm hx₂
        h₂f h₂b h₁f h₁b
      rw [hx, mul_zero] at hs
      exact hy hs
    refine ⟨V₂ 1 / V₁ 1, ?_⟩
    ext i
    fin_cases i
    · change V₂ 0 = (V₂ 1 / V₁ 1) * V₁ 0
      rw [hx, hx₂, mul_zero]
    · exact (div_mul_cancel₀ _ hy).symm
  · have hs := Axis.slope_eq_of_disjoint_velocities h₁adj h₂adj hdisj hx
      h₁f h₁b h₂f h₂b
    refine ⟨V₂ 0 / V₁ 0, ?_⟩
    ext i
    fin_cases i
    · exact (div_mul_cancel₀ _ hx).symm
    · change V₂ 1 = (V₂ 0 / V₁ 0) * V₁ 1
      rw [hs]
      ring

end AhlbergHoffman.A2.PartC
