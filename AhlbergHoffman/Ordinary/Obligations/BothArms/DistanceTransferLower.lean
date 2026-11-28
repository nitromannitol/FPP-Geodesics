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
import AhlbergHoffman.Ordinary.Obligations.BothArms.DistanceTransferLowerAuxGeometry

/-!
# Passage times agree in the lower half-plane (11.1a, reflected)

Source: Part I, (11.1a) and Section 11 (reflection gives the corresponding assertion in H⁻ for -U, since strict depth eventually puts every path below the row of height zero).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Passage times agree in the lower half-plane (11.1a, reflected)** (Part I, (11.1a) and Section 11). Let two configurations
agree on every edge with both endpoints in `{y₂ ≤ -1}`, both have simple geodesics between any two sites, and both
satisfy the lower confinement for the set `U` of terminal directions. Then for every `ε > 0` there is `R₀` such that for
every site `x` with `|x| ≥ R₀` and `x₂ ≤ -ε |x|`, the passage times from `x` to all sufficiently late terminals `z → U`
agree. -/
theorem passageTime_eq_of_confinement_lower (ω ω' : Config) (U : Set Plane)
    (hagree : ∀ e : Edge, (∀ v ∈ (e : Sym2 (ℤ × ℤ)), v.2 ≤ -1) → ω' e = ω e)
    (hsimple : ∀ x y : ℤ × ℤ, ∃ p : grid.Walk x y, p.IsPath ∧ IsGeodesic ω p)
    (hsimple' : ∀ x y : ℤ × ℤ, ∃ p : grid.Walk x y, p.IsPath ∧ IsGeodesic ω' p)
    (hconf : (∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a : ℤ × ℤ, ‖toPlane a‖ ≤ R → ∀ᶠ z in toContact U,
      ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω p → ∀ w ∈ p.support, a.2 ≤ w.2 →
        ‖toPlane (w - a)‖ ≤ ε * R))
    (hconf' : (∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a : ℤ × ℤ, ‖toPlane a‖ ≤ R → ∀ᶠ z in toContact U,
      ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω' p → ∀ w ∈ p.support, a.2 ≤ w.2 →
        ‖toPlane (w - a)‖ ≤ ε * R))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ x : ℤ × ℤ, R₀ ≤ ‖toPlane x‖ → (x.2 : ℝ) ≤ -(ε * ‖toPlane x‖) →
      ∀ᶠ z in toContact U, passageTime ω x z = passageTime ω' x z := by
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (hconf (ε / 2) (half_pos hε))
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 (hconf' (ε / 2) (half_pos hε))
  refine ⟨max (max R₁ R₂) 1, fun x hxR hx => ?_⟩
  have hR : 0 < ‖toPlane x‖ := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hxR)
  have h1 := hR₁ ‖toPlane x‖ ((le_max_left _ _).trans ((le_max_left _ _).trans hxR)) x le_rfl
  have h2 := hR₂ ‖toPlane x‖ ((le_max_right _ _).trans ((le_max_left _ _).trans hxR)) x le_rfl
  filter_upwards [h1, h2] with z hz hz'
  obtain ⟨p, hpp, hp⟩ := hsimple x z
  obtain ⟨p', hpp', hp'⟩ := hsimple' x z
  refine le_antisymm ?_ ?_
  · exact DistanceTransferLowerAux.passageTime_le_of_confined (fun e he => (hagree e he).symm) p' hp'
      (DistanceTransferLowerAux.support_snd_le_neg_one hε hR hx p' (hz' p' hpp' hp'))
  · exact DistanceTransferLowerAux.passageTime_le_of_confined hagree p hp
      (DistanceTransferLowerAux.support_snd_le_neg_one hε hR hx p (hz p hpp hp))

end AhlbergHoffman.Ordinary
