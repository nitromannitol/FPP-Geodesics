/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCoalescingFamily
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Prescribed.Core.DeletedDistance
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.EndTranslateAux

/-!
# Translating an end along a lattice shift
Part III, Section 2 (lem:collection: "translate with the initial prefix because the terminal filter is translation-cofinal").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- **Translating an end along a lattice shift** (Part III, Section 2). If `H` is an end represented at every
vertex for the shifted weights `θ_x ω`, then `y ↦ x + H(y - x)` is an end represented at every vertex for `ω`; a Busemann function
`B` of `H 0` for `θ_x ω` becomes the Busemann function `B(· - x, · - x)` of the translated ray for `ω`; and if a translation
invariant filter `F` carries terminals `ζ_k` along which the geodesics from every start converge in prefixes to `H`, the terminals
`ζ_k + x` do the same for the translate and `ω`. -/
theorem isRepresentedEnd_translate (ω : Config) (x : ℤ × ℤ) (H : ℤ × ℤ → ℕ → ℤ × ℤ)
    (hH : IsRepresentedEnd (latticeShift x ω) H) :
    IsRepresentedEnd ω (fun y k => x + H (y - x) k) ∧
      (∀ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann (latticeShift x ω) (H 0) B →
        IsBusemann ω (fun k => x + H 0 k) (fun y y' => B (y - x) (y' - x))) ∧
      ∀ (F : Filter (ℤ × ℤ)), (∀ w : ℤ × ℤ, Filter.map (fun z : ℤ × ℤ => z + w) F = F) →
        ∀ ζ : ℕ → ℤ × ℤ, Tendsto ζ atTop F →
        (∀ (y : ℤ × ℤ) (m : ℕ), ∀ᶠ k in atTop, ∃ p : grid.Walk y (ζ k),
          IsGeodesic (latticeShift x ω) p ∧ m < p.length ∧ ∀ l ≤ m, p.getVert l = H y l) →
        Tendsto (fun k => ζ k + x) atTop F ∧
          ∀ (y : ℤ × ℤ) (m : ℕ), ∀ᶠ k in atTop, ∃ p : grid.Walk y (ζ k + x), IsGeodesic ω p ∧
            m < p.length ∧ ∀ l ≤ m, p.getVert l = x + H (y - x) l := by
  refine ⟨⟨fun y => endTranslate_mem_rays x ω y (H (y - x)) (hH.1 (y - x)), ?_⟩, ?_, ?_⟩
  · intro y y'
    obtain ⟨i, j, h⟩ := hH.2 (y - x) (y' - x)
    exact ⟨i, j, fun k => congrArg (fun z => x + z) (h k)⟩
  · intro B hB y y'
    have h := hB (y - x) (y' - x)
    simp only [passageTime_latticeShift, sub_add_cancel] at h
    simpa only [add_comm] using h
  · intro F hF ζ hζ hgeo
    have hx : Tendsto (fun z : ℤ × ℤ => z + x) F F := (hF x).le
    refine ⟨hx.comp hζ, ?_⟩
    intro y m
    filter_upwards [hgeo (y - x) m] with k ⟨p, hp, hm, hl⟩
    obtain ⟨q, hq, hql, hqv⟩ := endTranslate_walk_shift x ω p hp (sub_add_cancel y x)
    exact ⟨q, hq, hql ▸ hm, fun l hl' => by rw [hqv, hl l hl', add_comm]⟩

end AhlbergHoffman.A2.Prescribed
