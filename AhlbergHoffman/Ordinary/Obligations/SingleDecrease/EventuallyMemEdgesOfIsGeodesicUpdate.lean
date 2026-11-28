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
public import AhlbergHoffman.R413.Chunk.Path
import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.EventuallyMemEdgesOfIsGeodesicUpdateAuxGeometry

/-!
# A strong decrease of a late edge of the Busemann ray forces it on all new geodesics

Source: Part I, Section 9 ((9.2) limiting excess along the ray; lowering a late heavy edge by more than δ forces it on all new geodesics from the roots).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **A strong decrease of a late edge of the Busemann ray forces it on all new geodesics** (Part I, Section 9,
(9.2)). Let `B` be the limit of the differences `T(x, z) − T(y, z)` as `z → K` and suppose `B` is the Busemann function
of a ray `g`. For every finite set `X` of roots and `δ > 0` there is `i₁` such that for every `i ≥ i₁`, if the weight of
the `i`-th edge of `g` is lowered to `s` with `s + δ` below the old weight, then for every `b ∈ X` and all late terminals
`z → K`, every geodesic walk from `b` to `z` in the lowered configuration uses that edge. -/
theorem eventually_mem_edges_of_isGeodesic_update (ω : Config) (K : Set Plane) (B : ℤ × ℤ → ℤ × ℤ → ℝ)
    (hB : ∀ x y, Tendsto (fun z => (passageTime ω x z : ℝ) - passageTime ω y z) (toContact K) (𝓝 (B x y)))
    (g : ℕ → ℤ × ℤ) (hg : IsRay ω g) (hgB : IsBusemann ω g B) (X : Finset (ℤ × ℤ)) (δ : ℝ≥0) (hδ : 0 < δ) :
    ∃ i₁ : ℕ, ∀ i : ℕ, i₁ ≤ i → ∀ s : ℝ≥0, s + δ < ω (R413.toEdge (g i) (g (i + 1))) →
      ∀ b ∈ X, ∀ᶠ z in toContact K, ∀ p : grid.Walk b z,
        IsGeodesic (Function.update ω (R413.toEdge (g i) (g (i + 1))) s) p →
          ((R413.toEdge (g i) (g (i + 1)) : Edge) : Sym2 (ℤ × ℤ)) ∈ p.edges := by
  classical
  have hev : ∀ᶠ i in atTop, ∀ b ∈ X,
      (passageTime ω b (g i) : ℝ) - passageTime ω (g 0) (g i) - B b (g 0) < δ := by
    rw [Filter.eventually_all_finset]
    intro b _
    have h := (hgB b (g 0)).sub_const (B b (g 0))
    exact h.eventually (gt_mem_nhds (by simpa using hδ))
  obtain ⟨i₁, hi₁⟩ := eventually_atTop.1 hev
  refine ⟨i₁, fun i hi s hs b hb => ?_⟩
  have hex := EventuallyMemEdgesOfIsGeodesicUpdateAux.excess_eq hg hgB i b
  have hlt := hi₁ i hi b hb
  have hslt : (s : ℝ) + δ < ω (R413.toEdge (g i) (g (i + 1))) := by exact_mod_cast hs
  have hB' : B (g (i + 1)) b < δ - passageTime ω b (g i) - ω (R413.toEdge (g i) (g (i + 1))) := by
    linarith
  filter_upwards [(hB (g (i + 1)) b).eventually (gt_mem_nhds hB')] with z hz p hp
  refine EventuallyMemEdgesOfIsGeodesicUpdateAux.mem_edges_of_lt (hg.1 i) (s := s) (le_self_add.trans hs.le) ?_ p hp
  linarith

end AhlbergHoffman.Ordinary
