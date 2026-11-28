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
public import AhlbergHoffman.Ordinary.Obligations.BothArms.GradientAlongLineAuxGeometry

/-!
# The gradients along a line tend to its slope

Source: Part I, Sections 12 and 13 ((12.1): all lines of slope in the interior of J₀ have both arms satisfying Dμ(σ(q_{σj} - o)) ∈ J₀ for some n₀; the slope is the limit of the gradients at the outgoing vertices).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The gradients along a line tend to its slope** (Part I, Sections 12 and 13). Let `μ` be a norm that is
differentiable away from the origin, `q` an injective path and `ρ` a supporting form such that the accumulation
directions of the forward arm lie in the contact of `ρ` and those of the backward arm in the contact of `-ρ`. Then
for every neighbourhood `V` of `ρ` there is `n₀` such that for all `j ≥ n₀` the derivatives of `μ` at `q j - q 0` and
at `-(q (-j) - q 0)` lie in `V`. -/
theorem eventually_fderiv_mem_of_directions (μ : PlaneNorm) (hdiff : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ μ.1 x)
    (q : ℤ → ℤ × ℤ) (hq : Function.Injective q) (ρ : Plane →L[ℝ] ℝ) (hρ : IsSupporting μ ρ)
    (hdp : dir (fun j : ℕ => q j) ⊆ contactArc μ ρ) (hdm : dir (fun j : ℕ => q (-(j : ℤ))) ⊆ contactArc μ (-ρ))
    (V : Set (Plane →L[ℝ] ℝ)) (hV : V ∈ 𝓝 ρ) :
    ∃ n₀ : ℕ, ∀ j : ℕ, n₀ ≤ j → fderiv ℝ (⇑μ.1) (toPlane (q j - q 0)) ∈ V ∧
      fderiv ℝ (⇑μ.1) (-toPlane (q (-(j : ℤ)) - q 0)) ∈ V := by
  have hcp : Tendsto (fun j : ℕ => q j) atTop cofinite :=
    GradientAlongLineAux.tendsto_cofinite_of_injective (hq.comp Nat.cast_injective)
  have hcm : Tendsto (fun j : ℕ => q (-(j : ℤ))) atTop cofinite :=
    GradientAlongLineAux.tendsto_cofinite_of_injective
      (hq.comp (neg_injective.comp Nat.cast_injective))
  have hp := GradientAlongLineAux.tendsto_fderiv_sub μ hdiff hρ hcp hdp (q 0)
  have hm := GradientAlongLineAux.tendsto_fderiv_neg_sub μ hdiff hρ hcm hdm (q 0)
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hp.eventually hV)
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 (hm.eventually hV)
  exact ⟨max n₁ n₂, fun j hj => ⟨hn₁ j (le_trans (le_max_left _ _) hj), hn₂ j (le_trans (le_max_right _ _) hj)⟩⟩

end AhlbergHoffman.Ordinary
