/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Basic.Extension
public import AhlbergHoffman.Statements.BusemannLinearTo

/-!
# Dominated covariant cocycles

A cocycle on a stationary extension `(Ω, Q, τ, π)` is a random function `b ω x y` of pairs of
lattice points. The `cshape` lemma, the `rayb` lemma and the existence proposition (`R418/Exist`) use cocycles that are
measurable, covariant under the action (`b (τ z ω) x y = b ω (x + z) (y + z)`, the convention of
`Infra/MassTransport`), and almost surely additive and dominated by the passage time of the
environment `π ω`.

* `AhlbergHoffman.R418.AsympLinearTo`: `f(z) = ρ(z) + o(|z|)` along the lattice (the asymptotics
  of `BusemannLinearTo`);
* `AhlbergHoffman.R418.IsDominatedCocycle`: the predicate.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.R418

/-- `f(z) = ρ(z) + o(|z|)` as `|z| → ∞` along the lattice, in the form used by
`BusemannLinearTo`. -/
def AsympLinearTo (f : ℤ × ℤ → ℝ) (ρ : Plane →L[ℝ] ℝ) : Prop :=
  Tendsto (fun y : ℤ × ℤ => |f y - ρ (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0)

theorem busemannLinearTo_iff {ω : Config} {g : ℕ → ℤ × ℤ} {ρ : Plane →L[ℝ] ℝ} :
    BusemannLinearTo ω g ρ ↔ ∃ B, IsBusemann ω g B ∧ AsympLinearTo (B 0) ρ :=
  Iff.rfl

/-- **Dominated additive covariant cocycle** on a stationary extension `(Ω, Q, τ, π)`:
`ω ↦ b ω x y` is measurable; `b (τ z ω) x y = b ω (x + z) (y + z)` for every `ω`; and almost
surely `b` is additive and `|b x y| ≤ T(x, y)` for the environment `π ω`. -/
structure IsDominatedCocycle {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (τ : ℤ × ℤ → Ω → Ω) (π : Ω → Config) (b : Ω → ℤ × ℤ → ℤ × ℤ → ℝ) : Prop where
  measurable : ∀ x y, Measurable fun ω => b ω x y
  covariant : ∀ ω z x y, b (τ z ω) x y = b ω (x + z) (y + z)
  ae_additive : ∀ᵐ ω ∂Q, ∀ x y w, b ω x w = b ω x y + b ω y w
  ae_abs_le : ∀ᵐ ω ∂Q, ∀ x y, |b ω x y| ≤ (passageTime (π ω) x y : ℝ)

namespace IsDominatedCocycle

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config}
  {b : Ω → ℤ × ℤ → ℤ × ℤ → ℝ}

theorem ae_self (hb : IsDominatedCocycle Q τ π b) : ∀ᵐ ω ∂Q, ∀ x, b ω x x = 0 := by
  filter_upwards [hb.ae_additive] with ω h x
  have := h x x x
  linarith

theorem ae_antisymm (hb : IsDominatedCocycle Q τ π b) :
    ∀ᵐ ω ∂Q, ∀ x y, b ω y x = -b ω x y := by
  filter_upwards [hb.ae_additive, hb.ae_self] with ω h h0 x y
  have := h x y x
  rw [h0 x] at this
  linarith

end IsDominatedCocycle

end AhlbergHoffman.R418
