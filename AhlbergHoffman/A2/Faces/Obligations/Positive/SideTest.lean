/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Infra.Planar.LineWinding
public import AhlbergHoffman.Infra.Planar.TreeOrder
public import AhlbergHoffman.Infra.Planar.Cocycle
public import AhlbergHoffman.A2.Faces.Obligations.Positive.SideTestAuxGeometry

/-!
# The side test
Part III, Section 3 (lem:variation#side-test: the late tails of two other ends are on the same side of the joined line exactly when the ends are in the same cyclic interval; a half-line is allowed as an additional arc); Part II, Section 4; Part IV, Section 4.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **The side test** (Part III, Section 3). Let `Rm, Rp` be two distinct geodesic rays from a common
root on a metric configuration, and `h` a lattice ray meeting them only finitely often. Then the late vertices of `h`
lie on the left of the line through `Rm` (backwards) and `Rp` exactly when the ends `Rm, Rp, h` are in
counterclockwise order. -/
theorem eventually_isLeftOf_iff_endsCCW (ω : Config) (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {Rm Rp : ℕ → ℤ × ℤ} (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x) (hne : Rm ≠ Rp)
    (h : ℕ → ℤ × ℤ) (hh : Planar.IsRay Planar.squareLattice h)
    (hfin : (range h ∩ (range Rm ∪ range Rp)).Finite) :
    (∀ᶠ k in atTop, Planar.IsLeftOf (Planar.lineOfRays Rm Rp) (h k)) ↔ EndsCCW Rm Rp h := by
  have ha := Glue.isRay_planar hω.1 hRm.2
  have hb := Glue.isRay_planar hω.1 hRp.2
  have h0 : Rm 0 = Rp 0 := hRm.1.trans hRp.1.symm
  have hab := Glue.treeLike_of_mem_rays hω.2.2 hRm hRp
  obtain ⟨g, hg, hg0, hag, hgb, hc⟩ :=
    Prescribed.sideTest_root_tail ha hb hh hab h0.symm hfin
  have hout : ∀ᶠ n in atTop, h n ∉ range Rm ∪ range Rp := by
    filter_upwards [hh.tendsto_cofinite hfin.compl_mem_cofinite] with n hn
    exact fun hz => hn ⟨⟨n, rfl⟩, hz⟩
  have hgout : ∀ᶠ n in atTop, g n ∉ range Rm ∪ range Rp :=
    (Prescribed.sideTest_eventually_coalesce hc
      (fun z => z ∉ range Rm ∪ range Rp)).mpr hout
  obtain ⟨n₀, hn₀⟩ := hgout.exists
  have hag' : Rm ≠ g := fun he => hn₀ (Or.inl ⟨n₀, congrFun he n₀⟩)
  have hgb' : g ≠ Rp := fun he => hn₀ (Or.inr ⟨n₀, (congrFun he n₀).symm⟩)
  have horder := PartA.endsCCW_iff_treeSBtw ha hg hb hg0 h0.symm hag hgb hab hne hag' hgb'
  have htotal : EndsCCW Rm Rp g ∨ EndsCCW Rm g Rp :=
    PartA.endsCCW_or_endsCCW_of_finite_intersections ha hb hg
      (PartA.finite_inter_of_treeLike_ne hab h0 hne)
      (PartA.finite_inter_of_treeLike_ne (PartA.treeLike_symm hgb)
        (hg0.trans h0).symm hgb'.symm)
      (PartA.finite_inter_of_treeLike_ne hag hg0.symm hag')
  have hline := Planar.isLine_lineOfRays ha hb h0 hab hne
  have hpoint (n : ℕ) (hn : g n ∉ range Rm ∪ range Rp) :
      Planar.IsLeftOf (Planar.lineOfRays Rm Rp) (g n) ↔ EndsCCW Rm Rp g := by
    have hright := Prescribed.sideTest_treeSBtw_iff_isRightOf hω hRm hRp hg hg0 hag hgb hne hn
    constructor
    · intro hl
      rcases htotal with ho | ho
      · exact ho
      · exact False.elim (PartC.not_isLeftOf_and_isRightOf_lineOfRays hω hRm hRp hne
          (g n) ⟨hl, hright.mp (horder.mp ho)⟩)
    · intro ho
      rcases Planar.isLeftOf_or_isRightOf hline
          (fun hz => hn (Planar.range_lineOfRays_subset Rm Rp hz)) with hl | hr
      · exact hl
      · exact False.elim (ho.not_swap (horder.mpr (hright.mpr hr)))
  have hevent : (∀ᶠ n in atTop, Planar.IsLeftOf (Planar.lineOfRays Rm Rp) (g n)) ↔
      EndsCCW Rm Rp g := by
    constructor
    · intro hl
      obtain ⟨n, hn, hn'⟩ := (hgout.and hl).exists
      exact (hpoint n hn).mp hn'
    · intro ho
      filter_upwards [hgout] with n hn
      exact (hpoint n hn).mpr ho
  have hends : EndsCCW Rm Rp g ↔ EndsCCW Rm Rp h := by
    have he := PartA.endsCCW_congr_coalesce_planar hg hh hc (h := Rm) (k := Rp)
    exact ⟨fun ho => (he.mp ho.rotate.rotate).rotate,
      fun ho => (he.mpr ho.rotate.rotate).rotate⟩
  exact (Prescribed.sideTest_eventually_coalesce hc
    (Planar.IsLeftOf (Planar.lineOfRays Rm Rp))).symm.trans (hevent.trans hends)

end AhlbergHoffman.A2.Faces
