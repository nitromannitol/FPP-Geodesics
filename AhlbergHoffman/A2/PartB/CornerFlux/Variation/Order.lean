/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Common
public import AhlbergHoffman.A2.PartA.EndOrderAuxMain
public import AhlbergHoffman.A2.PartA.NonAlternationAuxOrder
public import AhlbergHoffman.A2.PartA.EndCongrAux

/-! # The strict end order cut at the left canonical end -/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartB.CornerFlux

private theorem argCCW_cut_trans {E a b c : ℂ}
    (hab : ArgCCW E a b) (hbc : ArgCCW E b c) : ArgCCW E a c := by
  refine ⟨hab.1, hab.2.1, hbc.2.2.1, ?_⟩
  rcases hab.2.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hbc.2.2.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    first
    | (left; constructor <;> linarith only [h1, h2, h3, h4])
    | (right; left; constructor <;> linarith only [h1, h2, h3, h4])
    | (right; right; constructor <;> linarith only [h1, h2, h3, h4])

/-- Strict comparisons in the chart cut at `E` are transitive. -/
theorem endsCCW_cut_trans {E a b c : Ray}
    (hab : EndsCCW E a b) (hbc : EndsCCW E b c) : EndsCCW E a c := by
  filter_upwards [hab, hbc] with n hn hn'
  obtain ⟨iE, ia, ib, hE, ha, hb, ho⟩ := hn
  obtain ⟨jE, jb, ic, hE', hb', hc, ho'⟩ := hn'
  obtain rfl := hE.unique hE'
  obtain rfl := hb.unique hb'
  exact ⟨iE, ia, ic, hE, ha, hc, argCCW_cut_trans ho ho'⟩

private theorem argCCW_cut_between {E a b H : ℂ}
    (ha : ArgCCW E a H) (hb : ArgCCW E b H) (hab : ArgCCW a b H) : ArgCCW E a b := by
  refine ⟨ha.1, ha.2.1, hb.2.1, ?_⟩
  rcases ha.2.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hb.2.2.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases hab.2.2.2 with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
    first
    | (left; constructor <;> linarith only [h1, h2, h3, h4, h5, h6])
    | (right; left; constructor <;> linarith only [h1, h2, h3, h4, h5, h6])
    | (right; right; constructor <;> linarith only [h1, h2, h3, h4, h5, h6])

/-- Comparing two interior ends using their common upper boundary gives the
same order as the chart cut at their common lower boundary. -/
theorem endsCCW_cut_between {E a b H : Ray}
    (ha : EndsCCW E a H) (hb : EndsCCW E b H) (hab : EndsCCW a b H) : EndsCCW E a b := by
  filter_upwards [ha, hb, hab] with n hn hn' hn''
  obtain ⟨iE, ia, iH, hE, ha, hH, ho⟩ := hn
  obtain ⟨jE, ib, jH, hE', hb, hH', ho'⟩ := hn'
  obtain ⟨ja, jb, kH, ha', hb', hH'', ho''⟩ := hn''
  obtain rfl := hE.unique hE'
  obtain rfl := hH.unique hH'
  obtain rfl := hH.unique hH''
  obtain rfl := ha.unique ha'
  obtain rfl := hb.unique hb'
  exact ⟨iE, ia, ib, hE, ha, hb, argCCW_cut_between ho ho' ho''⟩

/-- Canonical coalescence identifies the rooted and origin boundary ends. -/
theorem interior_global_order {ω : Config} {Ga Gb : Config → Vertex → Ray}
    (hca : ∀ x y, Coalesce (Ga ω x) (Ga ω y))
    (hcb : ∀ x y, Coalesce (Gb ω x) (Gb ω y))
    {x : Vertex} {g : Ray} (hg : Interior Ga Gb ω x g) :
    EndsCCW (Ga ω 0) g (Gb ω 0) := by
  have ha := (PartA.endsCCW_congr_coalesce_aux (hca x 0)).mp hg.2
  exact ((PartA.endsCCW_congr_coalesce_aux (hcb x 0)).mp ha.rotate.rotate).rotate

/-- Two geodesic ends away from the cut either coalesce or are strictly
ordered in one of the two directions in the cut chart. -/
theorem coalesce_or_cut_order {ω : Config} (hω : IsMetricConfig ω)
    {E a b : Ray} (hE : E ∈ rays ω (E 0))
    (ha : a ∈ rays ω (a 0)) (hb : b ∈ rays ω (b 0))
    (hnca : ¬ Coalesce E a) (hncb : ¬ Coalesce E b) :
    Coalesce a b ∨ EndsCCW E a b ∨ EndsCCW E b a := by
  by_cases hab : Coalesce a b
  · exact Or.inl hab
  · exact Or.inr (PartA.endsCCW_or_endsCCW_of_finite_intersections
      (Glue.isRay_planar hω.1 hE.2) (Glue.isRay_planar hω.1 ha.2)
      (Glue.isRay_planar hω.1 hb.2)
      (PartA.finite_range_inter_of_not_coalesce hω hE ha hnca)
      (PartA.finite_range_inter_of_not_coalesce hω ha hb hab)
      (PartA.finite_range_inter_of_not_coalesce hω hE hb hncb))

/-- Coalescing representatives give identical comparisons with the cut. -/
theorem cut_order_congr_coalesce {E a b a' b' : Ray}
    (ha : Coalesce a a') (hb : Coalesce b b') :
    EndsCCW E a b ↔ EndsCCW E a' b' := by
  have h₁ : EndsCCW E a b ↔ EndsCCW E a' b := by
    constructor
    · intro h
      exact ((PartA.endsCCW_congr_coalesce_aux ha).mp h.rotate).rotate.rotate
    · intro h
      exact ((PartA.endsCCW_congr_coalesce_aux ha).mpr h.rotate).rotate.rotate
  have h₂ : EndsCCW E a' b ↔ EndsCCW E a' b' := by
    constructor
    · intro h
      exact ((PartA.endsCCW_congr_coalesce_aux hb).mp h.rotate.rotate).rotate
    · intro h
      exact ((PartA.endsCCW_congr_coalesce_aux hb).mpr h.rotate.rotate).rotate
  exact h₁.trans h₂

end AhlbergHoffman.A2.PartB.CornerFlux
