/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Selector.SingleEdgeMeasurableAux
public import AhlbergHoffman.A2.PartD.Route.CutCylinder.Closed
public import AhlbergHoffman.A2.PartD.Route.CutCylinder.Convex
public import AhlbergHoffman.A2.PartD.Route.Psi.CutOrder
public import AhlbergHoffman.A2.PartD.Route.EndOrderMeasurable

/-! # Cylinder extrema and intersections with rooted intervals -/

@[expose] public section
open MeasureTheory Set
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamGraphAux

/-- Coalescence of measurable paths is measurable. -/
theorem measurableSet_coalesce_maps {α : Type*} [MeasurableSpace α] {g h : α → Ray}
    (hg : Measurable g) (hh : Measurable h) : MeasurableSet {p | Coalesce (g p) (h p)} := by
  exact PartD.measurableSet_coalesce.preimage (hg.prodMk hh)

/-- Cyclic comparison of measurable paths is measurable. -/
theorem measurableSet_endsCCW_maps {α : Type*} [MeasurableSpace α] {E g h : α → Ray}
    (hE : Measurable E) (hg : Measurable g) (hh : Measurable h) :
    MeasurableSet {p | EndsCCW (E p) (g p) (h p)} := by
  have hm := PartD.measurableSet_endsCCW.preimage (hE.prodMk (hg.prodMk hh))
  simpa only [Set.preimage_ofPred_eq] using hm

/-- End comparisons of measurable paths are measurable. -/
theorem measurableSet_endsLE {α : Type*} [MeasurableSpace α] {E g h : α → Ray}
    (hE : Measurable E) (hg : Measurable g) (hh : Measurable h) :
    MeasurableSet {p | PartD.EndsLE (E p) (g p) (h p)} := by
  exact (measurableSet_coalesce_maps hg hh).union
    ((measurableSet_coalesce_maps hg hE).union (measurableSet_endsCCW_maps hE hg hh))

/-- Both cylinder endpoints can be selected measurably, using the planar code. -/
theorem exists_measurable_cylExtrema (v : Vertex) (p : List Vertex) :
    ∃ a b : Config → Ray, Measurable a ∧ Measurable b ∧
      ∀ ω, IsMetricConfig ω → ∀ E ∈ rays ω v,
        p ≠ PartD.pathPrefix E p.length → (PartD.cyl ω v p).Nonempty →
          a ω ∈ PartD.cyl ω v p ∧ b ω ∈ PartD.cyl ω v p ∧
          (∀ g ∈ PartD.cyl ω v p, PartD.EndsLE E (a ω) g) ∧
          (∀ g ∈ PartD.cyl ω v p, PartD.EndsLE E g (b ω)) := by
  obtain ⟨a, ham, ha⟩ := SelectorAux.exists_measurable_cylMin v p
  obtain ⟨b, hbm, hb⟩ := PartB.Transfer.exists_measurable_cylinder_extremum true v
    (SelectorAux.prefixSeed v p) p.length
  refine ⟨a, b, ham, hbm, fun ω hω E hE hne hn => ?_⟩
  obtain ⟨g, hg⟩ := hn
  obtain ⟨hbr, hbp, hmax⟩ := hb ω hω
    ⟨g, hg.1, (SelectorAux.agree_seed_iff hg.1).mpr hg⟩
  have hbc := (SelectorAux.agree_seed_iff hbr).mp hbp
  obtain ⟨hac, hmin⟩ := ha ω hω E hE hne ⟨g, hg⟩
  refine ⟨hac, hbc, hmin, fun g hg => ?_⟩
  exact (PartD.cutCylinder_endsLE_iff_rayCode_le hω hE hne hg hbc).mpr
    (by simpa only [ite_true] using hmax g hg.1 ((SelectorAux.agree_seed_iff hg.1).mpr hg))

/-- The end order is total on rooted rays. -/
theorem endsLE_total {ω : Config} (hω : IsMetricConfig ω) {v : Vertex} {E a b : Ray}
    (hE : E ∈ rays ω v) (ha : a ∈ rays ω v) (hb : b ∈ rays ω v) :
    PartD.EndsLE E a b ∨ PartD.EndsLE E b a := by
  have rooted {g : Ray} (hg : g ∈ rays ω v) : g ∈ rays ω (g 0) := by
    simpa only [hg.1] using hg
  exact (PartD.endsLE_or_endsLT hω (rooted hE) (rooted ha) (rooted hb)).imp_right
    PartD.EndsLT.endsLE

/-- Nonemptiness of two closed intervals is decided by their endpoints. -/
theorem cyl_interval_nonempty_iff {ω : Config} (hω : IsMetricConfig ω) {v : Vertex}
    {E L U a b : Ray} {p : List Vertex} (hE : E ∈ rays ω v)
    (hL : L ∈ rays ω v)
    (hne : p ≠ PartD.pathPrefix E p.length)
    (ha : a ∈ PartD.cyl ω v p) (hb : b ∈ PartD.cyl ω v p)
    (hmin : ∀ g ∈ PartD.cyl ω v p, PartD.EndsLE E a g)
    (hmax : ∀ g ∈ PartD.cyl ω v p, PartD.EndsLE E g b) :
    (PartD.cyl ω v p ∩ {g | g ∈ rays ω v ∧ PartD.EndsLE E L g ∧ PartD.EndsLE E g U}).Nonempty ↔
      PartD.EndsLE E L U ∧ PartD.EndsLE E a U ∧ PartD.EndsLE E L b := by
  constructor
  · rintro ⟨g, hc, hr, hLg, hgU⟩
    exact ⟨hLg.trans hgU, (hmin g hc).trans hgU, hLg.trans (hmax g hc)⟩
  · rintro ⟨hLU, haU, hLb⟩
    rcases endsLE_total hω hE hL ha.1 with hLa | haL
    · exact ⟨a, ha, ha.1, hLa, haU⟩
    · exact ⟨L, PartD.mem_cyl_of_endsLE_proof hω hE hne ha hb hL haL hLb,
        hL, PartD.endsLE_of_coalesce ⟨0, 0, fun _ => rfl⟩, hLU⟩

/-- The smaller endpoint of an intersection is either its lower bound or the cylinder minimum. -/
theorem cyl_interval_min {ω : Config} (hω : IsMetricConfig ω) {v : Vertex}
    {E L U a : Ray} {p : List Vertex} (hE : E ∈ rays ω v) (hL : L ∈ rays ω v)
    (hne : p ≠ PartD.pathPrefix E p.length) (ha : a ∈ PartD.cyl ω v p)
    (hmin : ∀ g ∈ PartD.cyl ω v p, PartD.EndsLE E a g)
    (hn : (PartD.cyl ω v p ∩ {g | g ∈ rays ω v ∧ PartD.EndsLE E L g ∧ PartD.EndsLE E g U}).Nonempty) :
    let S := PartD.cyl ω v p ∩ {g | g ∈ rays ω v ∧ PartD.EndsLE E L g ∧ PartD.EndsLE E g U}
    ∃ m ∈ S, (m = L ∨ m = a) ∧ ∀ g ∈ S, PartD.EndsLE E m g := by
  obtain ⟨g, hg, hgr, hLg, hgU⟩ := hn
  rcases endsLE_total hω hE hL ha.1 with hLa | haL
  · exact ⟨a, ⟨ha, ha.1, hLa, (hmin g hg).trans hgU⟩, Or.inr rfl,
      fun g hg => hmin g hg.1⟩
  · exact ⟨L, ⟨PartD.mem_cyl_of_endsLE_proof hω hE hne ha hg hL haL hLg,
        hL, PartD.endsLE_of_coalesce ⟨0, 0, fun _ => rfl⟩, hLg.trans hgU⟩,
      Or.inl rfl, fun g hg => hg.2.2.1⟩

/-- Lower endpoint after intersecting two ordered intervals. -/
noncomputable def intervalLower (E L a : Ray) : Ray := by
  classical
  exact if PartD.EndsLE E L a then a else L

/-- Upper endpoint after intersecting two ordered intervals. -/
noncomputable def intervalUpper (E b U : Ray) : Ray := by
  classical
  exact if PartD.EndsLE E b U then b else U

/-- Explicit extrema of the cylinder intersected with a rooted interval. -/
theorem cyl_interval_extrema {ω : Config} (hω : IsMetricConfig ω) {v : Vertex}
    {E L U a b : Ray} {p : List Vertex} (hE : E ∈ rays ω v)
    (hL : L ∈ rays ω v) (hU : U ∈ rays ω v)
    (hne : p ≠ PartD.pathPrefix E p.length)
    (ha : a ∈ PartD.cyl ω v p) (hb : b ∈ PartD.cyl ω v p)
    (hmin : ∀ g ∈ PartD.cyl ω v p, PartD.EndsLE E a g)
    (hmax : ∀ g ∈ PartD.cyl ω v p, PartD.EndsLE E g b)
    (hn : (PartD.cyl ω v p ∩ {g | g ∈ rays ω v ∧ PartD.EndsLE E L g ∧ PartD.EndsLE E g U}).Nonempty) :
    let S := PartD.cyl ω v p ∩ {g | g ∈ rays ω v ∧ PartD.EndsLE E L g ∧ PartD.EndsLE E g U}
    (intervalLower E L a) ∈ S ∧
    (∀ g ∈ S, PartD.EndsLE E (intervalLower E L a) g) ∧
    (intervalUpper E b U) ∈ S ∧
    (∀ g ∈ S, PartD.EndsLE E g (intervalUpper E b U)) := by
  classical
  dsimp only [intervalLower, intervalUpper]
  obtain ⟨g, hg, hgr, hLg, hgU⟩ := hn
  constructor
  · split_ifs with hLa
    · exact ⟨ha, ha.1, hLa, (hmin g hg).trans hgU⟩
    · have haL := (endsLE_total hω hE hL ha.1).resolve_left hLa
      exact ⟨PartD.mem_cyl_of_endsLE_proof hω hE hne ha hg hL haL hLg,
        hL, PartD.endsLE_of_coalesce ⟨0, 0, fun _ => rfl⟩, hLg.trans hgU⟩
  constructor
  · intro g hg
    split_ifs
    · exact hmin g hg.1
    · exact hg.2.2.1
  constructor
  · split_ifs with hbU
    · exact ⟨hb, hb.1, hLg.trans (hmax g hg), hbU⟩
    · have hUb := (endsLE_total hω hE hb.1 hU).resolve_left hbU
      exact ⟨PartD.mem_cyl_of_endsLE_proof hω hE hne hg hb hU hgU hUb,
        hU, hLg.trans hgU, PartD.endsLE_of_coalesce ⟨0, 0, fun _ => rfl⟩⟩
  · intro g hg
    split_ifs
    · exact hmax g hg.1
    · exact hg.2.2.2

/-- A cut-avoiding cylinder intersected with any rooted end interval is compact. -/
theorem isCompact_cyl_interval {ω : Config} (hω : IsMetricConfig ω) {v : Vertex}
    {E L U : Ray} {p : List Vertex} (hE : E ∈ rays ω v)
    (hL : L ∈ rays ω v) (hU : U ∈ rays ω v)
    (hne : p ≠ PartD.pathPrefix E p.length) :
    IsCompact (PartD.cyl ω v p ∩
      {g | g ∈ rays ω v ∧ PartD.EndsLE E L g ∧ PartD.EndsLE E g U}) := by
  classical
  let S := PartD.cyl ω v p ∩
    {g | g ∈ rays ω v ∧ PartD.EndsLE E L g ∧ PartD.EndsLE E g U}
  by_cases hn : S.Nonempty
  · obtain ⟨g, hg⟩ := hn
    obtain ⟨a, b, ham, hbm, hext⟩ := exists_measurable_cylExtrema v p
    obtain ⟨ha, hb, hmin, hmax⟩ := hext ω hω E hE hne ⟨g, hg.1⟩
    obtain ⟨hm, hmn, hM, hMx⟩ := cyl_interval_extrema hω hE hL hU hne ha hb hmin hmax ⟨g, hg⟩
    let m := intervalLower E L (a ω)
    let M := intervalUpper E (b ω) U
    have hmM := hmn M hM
    have hmE : m ≠ E := by
      intro he
      have hm' : E ∈ PartD.cyl ω v p := he ▸ hm.1
      apply hne
      apply List.ext_getElem
      · simp only [PartD.length_pathPrefix]
      · intro i hi hj
        exact (hm'.2 i hi).symm.trans (PartD.getElem_pathPrefix E p.length i hj).symm
    have heq : S = {g | g ∈ rays ω v ∧ PartD.EndsLE E m g ∧ PartD.EndsLE E g M} := by
      ext g
      constructor
      · intro hg
        exact ⟨hg.1.1, hmn g hg, hMx g hg⟩
      · rintro ⟨hgr, hmg, hgM⟩
        exact ⟨PartD.mem_cyl_of_endsLE_proof hω hE hne hm.1 hM.1 hgr hmg hgM,
          hgr, hm.2.2.1.trans hmg, hgM.trans hM.2.2.2⟩
    change IsCompact S
    rw [heq]
    exact (PartA.isCompact_rays ω v).of_isClosed_subset
      (PartD.isClosed_rootedInterval_proof hω hE hm.1.1 hM.1.1 hmM hmE) (fun _ hg => hg.1)
  · have he : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    change IsCompact S
    rw [he]
    exact isCompact_empty

end VarParamGraphAux
end AhlbergHoffman.A2.PartF
