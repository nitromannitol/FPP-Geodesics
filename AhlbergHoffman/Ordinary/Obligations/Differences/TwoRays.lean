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
public import Mathlib.Data.EReal.Basic
public import AhlbergHoffman.Ordinary.Obligations.Differences.TwoRaysAuxGeometry

/-!
# The excess between two rays from one root (7.7)

Source: Part I, Section 7 ((7.7): the excess between two rays from one root).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The excess between two rays from one root (7.7)** (Part I, Section 7). For rays `g, h` from a common site
`w` with Busemann functions `B_g, B_h`, the excess `L_w(g_n, h_m)` tends, as `min(n, m) → ∞`, to the (possibly
infinite) supremum over `y` of `(B_g + B_h)(w, y)`. -/
theorem tendsto_passExcess_rays (ω : Config) (w : ℤ × ℤ) (g h : ℕ → ℤ × ℤ) (hg : g ∈ rays ω w)
    (hh : h ∈ rays ω w) (Bg Bh : ℤ × ℤ → ℤ × ℤ → ℝ) (hBg : IsBusemann ω g Bg) (hBh : IsBusemann ω h Bh) :
    Tendsto (fun p : ℕ × ℕ => ((passExcess ω w (g p.1) (h p.2) : ℝ) : EReal)) atTop
      (𝓝 (⨆ y : ℤ × ℤ, ((Bg w y + Bh w y : ℝ) : EReal))) := by
  classical
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · -- lower bound: the triangle inequality through a fixed `y`
    obtain ⟨y, hy⟩ := lt_iSup_iff.1 ha
    obtain ⟨r, har, hry⟩ := EReal.lt_iff_exists_real_btwn.1 hy
    have hry' : r < Bg w y + Bh w y := by exact_mod_cast hry
    have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
      rw [← Filter.prod_atTop_atTop_eq]
      exact tendsto_fst
    have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
      rw [← Filter.prod_atTop_atTop_eq]
      exact tendsto_snd
    have hlim : Tendsto (fun p : ℕ × ℕ =>
        TwoRaysAux.passDiff ω (g p.1) w y + TwoRaysAux.passDiff ω (h p.2) w y) atTop
        (𝓝 (Bg w y + Bh w y)) :=
      ((hBg w y).comp hfst).add ((hBh w y).comp hsnd)
    filter_upwards [hlim.eventually (lt_mem_nhds hry')] with p hp
    have hle := TwoRaysAux.passDiff_add_le_passExcess ω w (g p.1) (h p.2) y
    exact lt_of_lt_of_le har (EReal.coe_le_coe_iff.2 (hp.le.trans hle))
  · -- upper bound: `L_w(g_n, h_m) ≤ (B_g + B_h)(w, g_n)` for every `n, m`
    refine Eventually.of_forall fun p => lt_of_le_of_lt ?_ hb
    exact (EReal.coe_le_coe_iff.2
      (TwoRaysAux.passExcess_le_busemann_sum hg hh hBg hBh p.1 p.2)).trans
      (le_iSup (fun y : ℤ × ℤ => ((Bg w y + Bh w y : ℝ) : EReal)) (g p.1))

end AhlbergHoffman.Ordinary
