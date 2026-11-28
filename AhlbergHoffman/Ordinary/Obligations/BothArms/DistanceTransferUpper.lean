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
public import AhlbergHoffman.Ordinary.Obligations.BothArms.DistanceTransferUpperAuxGeometry

/-!
# Passage times agree in the upper half-plane (11.1a)

Source: Part I, Section 11 ((11.1a): for large x with x₂ ≥ ε|x| and late z → U the minimizers from x stay in H⁺ in both environments, so T_ω(x, z) = T_{ω⁺}(x, z)).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Passage times agree in the upper half-plane (11.1a)** (Part I, Section 11). Let two configurations agree on
every edge with both endpoints in `{y₂ ≥ 0}`, both have simple geodesics between any two sites, and both satisfy the
confinement (8.0) for the set `U` of terminal directions. Then for every `ε > 0` there is `R₀` such that for every site
`x` with `|x| ≥ R₀` and `x₂ ≥ ε |x|`, the passage times from `x` to all sufficiently late terminals `z → U` agree. -/
theorem passageTime_eq_of_confinement_upper (ω ω' : Config) (U : Set Plane)
    (hagree : ∀ e : Edge, (∀ v ∈ (e : Sym2 (ℤ × ℤ)), 0 ≤ v.2) → ω' e = ω e)
    (hsimple : ∀ x y : ℤ × ℤ, ∃ p : grid.Walk x y, p.IsPath ∧ IsGeodesic ω p)
    (hsimple' : ∀ x y : ℤ × ℤ, ∃ p : grid.Walk x y, p.IsPath ∧ IsGeodesic ω' p)
    (hconf : (∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a : ℤ × ℤ, ‖toPlane a‖ ≤ R → ∀ᶠ z in toContact U,
      ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω p → ∀ w ∈ p.support, w.2 ≤ a.2 →
        ‖toPlane (w - a)‖ ≤ ε * R))
    (hconf' : (∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a : ℤ × ℤ, ‖toPlane a‖ ≤ R → ∀ᶠ z in toContact U,
      ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω' p → ∀ w ∈ p.support, w.2 ≤ a.2 →
        ‖toPlane (w - a)‖ ≤ ε * R))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ x : ℤ × ℤ, R₀ ≤ ‖toPlane x‖ → ε * ‖toPlane x‖ ≤ (x.2 : ℝ) →
      ∀ᶠ z in toContact U, passageTime ω x z = passageTime ω' x z := by
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1
    ((hconf (ε / 2) (half_pos hε)).and (hconf' (ε / 2) (half_pos hε)))
  refine ⟨R₀, fun x hx hxε => ?_⟩
  obtain ⟨h1, h2⟩ := hR₀ ‖toPlane x‖ hx
  filter_upwards [h1 x le_rfl, h2 x le_rfl] with z hz hz'
  obtain ⟨p, hp, hpg⟩ := hsimple x z
  obtain ⟨p', hp', hpg'⟩ := hsimple' x z
  refine le_antisymm ?_ ?_
  · exact DistanceTransferUpperAux.passageTime_le_of_geodesic_support_nonneg
      (fun e he => (hagree e he).symm) p' hpg' fun w hw =>
        DistanceTransferUpperAux.nonneg_snd_of_confined hxε hε (hz' p' hp' hpg' w hw)
  · exact DistanceTransferUpperAux.passageTime_le_of_geodesic_support_nonneg hagree p hpg
      fun w hw => DistanceTransferUpperAux.nonneg_snd_of_confined hxε hε (hz p hp hpg w hw)

end AhlbergHoffman.Ordinary
