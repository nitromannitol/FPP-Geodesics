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
public import AhlbergHoffman.Ordinary.Obligations.BothArms.DistanceTransferUpper
public import AhlbergHoffman.Ordinary.Obligations.BothArms.WidthTransferAuxGeometry
public import AhlbergHoffman.Ordinary.Obligations.BothArms.WidthTransferAuxLimits

/-!
# Width transfer: assembly

Source: Part I, Section 11 (two physical ordinary limits P, Q differing at a pair: take the two calibrated rays from sites of strictly ordered h-values, deep visits, and keep the original terminal sequences; (11.1a) preserves both distances, so ω⁺ has positive ordinary width at r).

With `h w = P(y, w) - Q(y, w)` one has `h(x) - h(y) = -(P - Q)(x, y)`, so after exchanging the names of `x` and
`y` we may assume `h(x) > h(y) = 0`. The calibrated rays from `x` (for `P`) and from `y` (for `Q`) satisfy
`h(g_i) ≥ h(x) > h(y) ≥ h(g'_j)` by (8.1a); deep visits `g_i`, `g'_j` lie in the range of (11.1a); there
`P(g_i, g'_j) ≠ Q(g_i, g'_j)`, and (11.1a) turns the two limits of `ω` into two limits of `ω'`.
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.WidthTransferAux

open AhlbergHoffman AhlbergHoffman.Ordinary

/-- The width-transfer assembly when `h(x) > h(y)`, i.e. `Q(y, x) < P(y, x)`. -/
theorem exists_limsup_ne_liminf_of_lt (ω ω' : Config) (U : Set Plane)
    (hagree : ∀ e : Edge, (∀ v ∈ (e : Sym2 (ℤ × ℤ)), 0 ≤ v.2) → ω' e = ω e)
    (hsimple : ∀ x y : ℤ × ℤ, ∃ p : grid.Walk x y, p.IsPath ∧ IsGeodesic ω p)
    (hsimple' : ∀ x y : ℤ × ℤ, ∃ p : grid.Walk x y, p.IsPath ∧ IsGeodesic ω' p)
    (hconf : (∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a : ℤ × ℤ, ‖toPlane a‖ ≤ R → ∀ᶠ z in toContact U,
      ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω p → ∀ w ∈ p.support, w.2 ≤ a.2 →
        ‖toPlane (w - a)‖ ≤ ε * R))
    (hconf' : (∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a : ℤ × ℤ, ‖toPlane a‖ ≤ R → ∀ᶠ z in toContact U,
      ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω' p → ∀ w ∈ p.support, w.2 ≤ a.2 →
        ‖toPlane (w - a)‖ ≤ ε * R))
    (K : Set Plane) (hKc : IsCompact K) (hKU : K ⊆ U) (hK1 : ∀ u ∈ K, ‖u‖ = 1 ∧ 0 < u 1)
    (hcal : ∀ Pl : ℤ × ℤ → ℤ × ℤ → ℝ, IsContactLimit ω K Pl → ∀ x : ℤ × ℤ,
      ∃ g : ℕ → ℤ × ℤ, Function.Injective g ∧ dir g ⊆ K ∧
        ∀ (K' : Set Plane) (Ql : ℤ × ℤ → ℤ × ℤ → ℝ), IsContactLimit ω K' Ql → ∀ (o : ℤ × ℤ) (i : ℕ),
          Pl o x - Ql o x ≤ Pl o (g i) - Ql o (g i))
    (Pl Ql : ℤ × ℤ → ℤ × ℤ → ℝ) (hPl : IsContactLimit ω K Pl) (hQl : IsContactLimit ω K Ql) (x y : ℤ × ℤ)
    (hlt : Ql y x < Pl y x) :
    ∃ x' y' : ℤ × ℤ,
      Filter.limsup (fun z : ℤ × ℤ => (passageTime ω' x' z : ℝ) - passageTime ω' y' z) (toContact K) ≠
        Filter.liminf (fun z : ℤ × ℤ => (passageTime ω' x' z : ℝ) - passageTime ω' y' z) (toContact K) := by
  -- the two calibrated rays and (8.1a)
  obtain ⟨g, hginj, hgdir, hg⟩ := hcal Pl hPl x
  obtain ⟨g', hg'inj, hg'dir, hg'⟩ := hcal Ql hQl y
  -- deep visits, in the range of (11.1a)
  obtain ⟨c, hc0, hc⟩ := exists_pos_le_snd hKc fun u hu => (hK1 u hu).2
  obtain ⟨R₀, hR₀⟩ := passageTime_eq_of_confinement_upper ω ω' U hagree hsimple hsimple' hconf hconf'
    (c / 2) (half_pos hc0)
  obtain ⟨i, hi⟩ := (eventually_deep hginj hgdir hc (half_lt_self hc0) R₀).exists
  obtain ⟨j, hj⟩ := (eventually_deep hg'inj hg'dir hc (half_lt_self hc0) R₀).exists
  refine ⟨g i, g' j, limsup_ne_liminf_of_agree ω ω' hPl hQl ?_ ?_⟩
  · -- the h-values of the two visits are strictly ordered
    have h1 := hg K Ql hQl y i
    have h2 := hg' K Pl hPl y j
    have e1 := hPl.add y (g i) (g' j)
    have e2 := hQl.add y (g i) (g' j)
    have e3 := hPl.self y
    have e4 := hQl.self y
    intro heq
    linarith
  · exact ((hR₀ (g i) hi.1 hi.2).filter_mono (toContact_mono hKU)).and
      ((hR₀ (g' j) hj.1 hj.2).filter_mono (toContact_mono hKU))

/-- The width-transfer theorem (Part I, Section 11): the statement of
`AhlbergHoffman.Ordinary.exists_limsup_ne_liminf_of_contactLimit_ne`, proved by exchanging the names of `x` and `y`
so that `h(x) > h(y)`. -/
theorem exists_limsup_ne_liminf (ω ω' : Config) (U : Set Plane)
    (hagree : ∀ e : Edge, (∀ v ∈ (e : Sym2 (ℤ × ℤ)), 0 ≤ v.2) → ω' e = ω e)
    (hsimple : ∀ x y : ℤ × ℤ, ∃ p : grid.Walk x y, p.IsPath ∧ IsGeodesic ω p)
    (hsimple' : ∀ x y : ℤ × ℤ, ∃ p : grid.Walk x y, p.IsPath ∧ IsGeodesic ω' p)
    (hconf : (∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a : ℤ × ℤ, ‖toPlane a‖ ≤ R → ∀ᶠ z in toContact U,
      ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω p → ∀ w ∈ p.support, w.2 ≤ a.2 →
        ‖toPlane (w - a)‖ ≤ ε * R))
    (hconf' : (∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a : ℤ × ℤ, ‖toPlane a‖ ≤ R → ∀ᶠ z in toContact U,
      ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω' p → ∀ w ∈ p.support, w.2 ≤ a.2 →
        ‖toPlane (w - a)‖ ≤ ε * R))
    (K : Set Plane) (hKc : IsCompact K) (hKU : K ⊆ U) (hK1 : ∀ u ∈ K, ‖u‖ = 1 ∧ 0 < u 1)
    (hcal : ∀ Pl : ℤ × ℤ → ℤ × ℤ → ℝ, IsContactLimit ω K Pl → ∀ x : ℤ × ℤ,
      ∃ g : ℕ → ℤ × ℤ, Function.Injective g ∧ dir g ⊆ K ∧
        ∀ (K' : Set Plane) (Ql : ℤ × ℤ → ℤ × ℤ → ℝ), IsContactLimit ω K' Ql → ∀ (o : ℤ × ℤ) (i : ℕ),
          Pl o x - Ql o x ≤ Pl o (g i) - Ql o (g i))
    (Pl Ql : ℤ × ℤ → ℤ × ℤ → ℝ) (hPl : IsContactLimit ω K Pl) (hQl : IsContactLimit ω K Ql) (x y : ℤ × ℤ)
    (hxy : Pl x y ≠ Ql x y) :
    ∃ x' y' : ℤ × ℤ,
      Filter.limsup (fun z : ℤ × ℤ => (passageTime ω' x' z : ℝ) - passageTime ω' y' z) (toContact K) ≠
        Filter.liminf (fun z : ℤ × ℤ => (passageTime ω' x' z : ℝ) - passageTime ω' y' z) (toContact K) := by
  have e1 := hPl.add y x y
  have e2 := hQl.add y x y
  have e3 := hPl.self y
  have e4 := hQl.self y
  rcases lt_or_gt_of_ne hxy with h | h
  · exact exists_limsup_ne_liminf_of_lt ω ω' U hagree hsimple hsimple' hconf hconf' K hKc hKU hK1 hcal Pl Ql hPl hQl x y
      (by linarith)
  · -- `Q x y < P x y`: exchange the names of `x` and `y`
    exact exists_limsup_ne_liminf_of_lt ω ω' U hagree hsimple hsimple' hconf hconf' K hKc hKU hK1 hcal Pl Ql hPl hQl y x h

end AhlbergHoffman.Ordinary.WidthTransferAux
