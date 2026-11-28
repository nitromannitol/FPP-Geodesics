/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.R418.Basic.Plane
public import AhlbergHoffman.R418.Basic.Geodesic
public import AhlbergHoffman.R418.Rayb.Busemann
public import AhlbergHoffman.Infra.Shape.Theorem

/-!
# Helper lemmas for B2-opposite-arm-outside-cone

Along the backward arm `k ↦ q (-k)` of an injective bigeodesic `q`, the passage time to the forward arm
splits at `q 0` (`oppositeArmCone_passageTime_add`), so the Busemann function of the forward arm satisfies
`B(q 0, q (-k)) ≤ 0` (`oppositeArmCone_busemann_le_zero`). With asymptotic linearity this gives an affine
upper bound `ρ(q (-k)) ≤ ε ‖q (-k)‖ + c` for every `ε > 0` (`oppositeArmCone_rho_le`), and the backward arm
escapes every finite set (`oppositeArmCone_tendsto_norm`).
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- Passage times add along a bigeodesic through `q 0`: `T(q(-k), q m) = T(q(-k), q 0) + T(q 0, q m)`. -/
theorem oppositeArmCone_passageTime_add {ω : Config} {q : ℤ → ℤ × ℤ} (hbi : IsBigeodesic ω q)
    (k m : ℕ) :
    (passageTime ω (q (-(k : ℤ))) (q m) : ℝ) =
      passageTime ω (q (-(k : ℤ))) (q 0) + passageTime ω (q 0) (q m) := by
  have hr : (fun j : ℕ => q (-(k : ℤ) + j)) ∈ rays ω (q (-(k : ℤ))) :=
    ⟨by simp, hbi (-(k : ℤ))⟩
  have h := R418.passageTime_ray_add hr (i := 0) (j := k) (k := k + m) (Nat.zero_le k)
    (Nat.le_add_right k m)
  have e1 : -(k : ℤ) + ((0 : ℕ) : ℤ) = -(k : ℤ) := by simp
  have e2 : -(k : ℤ) + (k : ℤ) = 0 := by simp
  have e3 : -(k : ℤ) + ((k + m : ℕ) : ℤ) = (m : ℤ) := by push_cast; ring
  simpa only [e1, e2, e3] using h

/-- Calibration on the opposite arm: `B(q 0, q (-k)) ≤ 0` for the Busemann function of the forward arm. -/
theorem oppositeArmCone_busemann_le_zero {ω : Config} {q : ℤ → ℤ × ℤ} (hbi : IsBigeodesic ω q)
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω (fun k : ℕ => q k) B) (k : ℕ) :
    B (q 0) (q (-(k : ℤ))) ≤ 0 := by
  refine le_of_tendsto (hB (q 0) (q (-(k : ℤ)))) (Eventually.of_forall fun m => ?_)
  have h := oppositeArmCone_passageTime_add hbi k m
  have h0 : (0 : ℝ) ≤ passageTime ω (q (-(k : ℤ))) (q 0) := NNReal.coe_nonneg _
  linarith

/-- The backward arm of an injective path escapes every finite set, so its norm tends to infinity. -/
theorem oppositeArmCone_tendsto_norm {q : ℤ → ℤ × ℤ} (hinj : Function.Injective q) :
    Tendsto (fun k : ℕ => ‖toPlane (q (-(k : ℤ)))‖) atTop atTop := by
  have hf : Function.Injective (fun k : ℕ => q (-(k : ℤ))) := fun a b hab => by
    have := hinj hab
    exact_mod_cast neg_injective this
  have h1 : Tendsto (fun k : ℕ => q (-(k : ℤ))) atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact hf.tendsto_cofinite
  exact Shape.tendsto_norm_toPlane_cofinite.comp h1

/-- An affine upper bound for `ρ` along the backward arm: for every `ε > 0` there is `c` with
`ρ(q (-k)) ≤ ε ‖q (-k)‖ + c` for all `k`. -/
theorem oppositeArmCone_rho_le {ω : Config} {q : ℤ → ℤ × ℤ} (hbi : IsBigeodesic ω q)
    {ρ : Plane →L[ℝ] ℝ} (hlin : BusemannLinearTo ω (fun k : ℕ => q k) ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, ∀ k : ℕ, ρ (toPlane (q (-(k : ℤ)))) ≤ ε * ‖toPlane (q (-(k : ℤ)))‖ + c := by
  obtain ⟨B, hB, hlim⟩ := hlin
  obtain ⟨K, -, hK⟩ := R418.exists_bound_of_tendsto (f := fun z => B 0 z - ρ (toPlane z)) hlim hε
  refine ⟨K + B 0 (q 0), fun k => ?_⟩
  have h1 := hK (q (-(k : ℤ)))
  have h2 := oppositeArmCone_busemann_le_zero hbi hB k
  have h3 := R418.isBusemann_add hB 0 (q 0) (q (-(k : ℤ)))
  have h4 := (abs_le.1 h1).1
  linarith

end AhlbergHoffman.A2.EndBoundary
