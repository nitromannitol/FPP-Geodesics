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
public import AhlbergHoffman.Ordinary.Obligations.BothArms.WidthTransferAuxMain

/-!
# Positive width transfers to the completion

Source: Part I, Section 11 (two physical ordinary limits P, Q differing at a pair: take the two calibrated rays from sites of strictly ordered h-values, deep visits, and keep the original terminal sequences; (11.1a) preserves both distances, so ω⁺ has positive ordinary width at r).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Positive width transfers to the completion** (Part I, Section 11). Let `ω'` agree with `ω` in `{y₂ ≥ 0}`, both
having simple geodesics and the confinement (8.0) for `U`. Let `K ⊆ U` be a compact set of unit vectors in the open
upper half-plane at which `ω` has calibrated rays (the conclusion of the calibration lemma) and let `Pl`, `Ql` be two
ordinary limits of `ω` at `K` that differ at a pair. Then at some pair the limsup and liminf, along `z → K`, of the
differences `T_{ω'}(x', z) - T_{ω'}(y', z)` of `ω'` differ. -/
theorem exists_limsup_ne_liminf_of_contactLimit_ne (ω ω' : Config) (U : Set Plane)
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
  exact WidthTransferAux.exists_limsup_ne_liminf ω ω' U hagree hsimple hsimple' hconf hconf' K hKc hKU hK1 hcal
    Pl Ql hPl hQl x y hxy

end AhlbergHoffman.Ordinary
