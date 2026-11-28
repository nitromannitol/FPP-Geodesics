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
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.OneEdgeFormulaAux

/-!
# One-edge decrease formula (9.1a)

Source: Part I, Section 9 ((9.1a): the passage time after a decrease of one edge).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **One-edge decrease formula (9.1a)** (Part I, Section 9). If the weight of the edge `e = {u, v}` is lowered to
`s ≤ ω e`, then for all sites `b, z` the new passage time is
`min {T(b, z), T(b, u) + s + T(v, z), T(b, v) + s + T(u, z)}` in terms of the old passage times. -/
theorem passageTime_update_eq_min (ω : Config) (e : Edge) (u v : ℤ × ℤ) (he : (e : Sym2 (ℤ × ℤ)) = s(u, v))
    (s : ℝ≥0) (hs : s ≤ ω e) (b z : ℤ × ℤ) :
    (passageTime (Function.update ω e s) b z : ℝ) =
      min (passageTime ω b z : ℝ) (min ((passageTime ω b u : ℝ) + s + passageTime ω v z)
        ((passageTime ω b v : ℝ) + s + passageTime ω u z)) := by
  have hmono : ∀ f, Function.update ω e s f ≤ ω f := by
    intro f
    by_cases hf : f = e
    · subst f
      simpa only [Function.update_self] using hs
    · rw [Function.update_of_ne hf]
  have hT (x y : ℤ × ℤ) :
      (passageTime (Function.update ω e s) x y : ℝ) ≤ passageTime ω x y := by
    exact_mod_cast R418.Trap.passageTime_mono hmono x y
  have hadj : grid.Adj u v := by
    have h := e.property
    rw [he] at h
    exact h
  have hedge : (passageTime (Function.update ω e s) u v : ℝ) ≤ s := by
    have hid : (⟨s(u, v), hadj⟩ : Edge) = e := Subtype.ext he.symm
    have h := OneEdgeFormulaAux.passageTime_edge (Function.update ω e s) hadj
    rw [hid, Function.update_self] at h
    exact_mod_cast h
  have hedge' : (passageTime (Function.update ω e s) v u : ℝ) ≤ s := by
    rw [Shape.passageTime_symm _ v u]
    exact hedge
  have htri (x y w : ℤ × ℤ) :
      (passageTime (Function.update ω e s) x w : ℝ) ≤
        passageTime (Function.update ω e s) x y +
          (passageTime (Function.update ω e s) y w : ℝ) := by
    exact_mod_cast Shape.passageTime_triangle (Function.update ω e s) x y w
  apply le_antisymm
  · refine le_min (hT b z) (le_min ?_ ?_)
    · have h1 := htri b u z
      have h2 := htri u v z
      have h3 := hT b u
      have h4 := hT v z
      linarith only [h1, h2, h3, h4, hedge]
    · have h1 := htri b v z
      have h2 := htri v u z
      have h3 := hT b v
      have h4 := hT u z
      linarith only [h1, h2, h3, h4, hedge']
  · let M : ℝ := min (passageTime ω b z : ℝ)
      (min ((passageTime ω b u : ℝ) + s + passageTime ω v z)
        ((passageTime ω b v : ℝ) + s + passageTime ω u z))
    have hwalk (p : grid.Walk b z) : M ≤ walkCost (Function.update ω e s) p := by
      have h1 := OneEdgeFormulaAux.min_le_walkCost_update ω e u v he s p.bypass
        p.bypass_isPath.edges_nodup
      have h2 : (walkCost (Function.update ω e s) p.bypass : ℝ) ≤
          walkCost (Function.update ω e s) p := by
        exact_mod_cast Bigeo.Part1.walkCost_bypass_le (Function.update ω e s) p
      exact h1.trans h2
    let : Nonempty (grid.Walk b z) := R418.Exist.nonempty_walk b z
    have hbound : M.toNNReal ≤ passageTime (Function.update ω e s) b z :=
      le_ciInf fun p => Real.toNNReal_le_iff_le_coe.mpr (hwalk p)
    exact Real.toNNReal_le_iff_le_coe.mp hbound

end AhlbergHoffman.Ordinary
