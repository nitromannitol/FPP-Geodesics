/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.TwoRoutes

/-! # Measurability, locality and defects of the two selected physical routes

The comparison route is a
function only of its two side records and its three corner records. The
saved route is used as an old competitor, without an output calibration.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace AhlbergHoffman.Strict.Roads

open R415.P1

local instance twoRoutesPropertiesCountableSIPath : Countable SIPath := countable_siPath
local instance twoRoutesPropertiesMeasurableSIPath : MeasurableSpace SIPath := ⊤
local instance twoRoutesPropertiesMeasurableOptionSIPath : MeasurableSpace (Option SIPath) := ⊤
local instance twoRoutesPropertiesMeasurableOptionVertex : MeasurableSpace (Option (ℤ × ℤ)) := ⊤

theorem routeFromCorners_spec {p q : SIPath} {X Y Z : Option (ℤ × ℤ)} {w : SIPath}
    (h : routeFromCorners p q X Y Z = some w) :
    ∃ (x y z : ℤ × ℤ) (r : grid.Walk x z),
      X = some x ∧ Y = some y ∧ Z = some z ∧ routeVia p q x y z = some r ∧ w = ⟨x, z, r⟩ := by
  obtain ⟨x, hx, hy⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y, hy, hz⟩ := Option.bind_eq_some_iff.mp hy
  obtain ⟨z, hz, hw⟩ := Option.bind_eq_some_iff.mp hz
  obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp hw
  exact ⟨x, y, z, r, hx, hy, hz, hr, he.symm⟩

theorem measurable_routeFromCorners {α : Type*} [MeasurableSpace α]
    {p q : α → SIPath} {x y z : α → Option (ℤ × ℤ)}
    (hp : Measurable p) (hq : Measurable q)
    (hx : Measurable x) (hy : Measurable y) (hz : Measurable z) :
    Measurable (fun a => routeFromCorners (p a) (q a) (x a) (y a) (z a)) := by
  exact (measurable_of_countable
    (fun a : (SIPath × SIPath) × (Option (ℤ × ℤ) × Option (ℤ × ℤ) × Option (ℤ × ℤ)) =>
      routeFromCorners a.1.1 a.1.2 a.2.1 a.2.2.1 a.2.2.2)).comp
    ((hp.prodMk hq).prodMk (hx.prodMk (hy.prodMk hz)))

theorem measurable_roadCorner {α : Type*} [MeasurableSpace α]
    {R S : α → ParametrizedWalk} (hR : Measurable R) (hS : Measurable S)
    {r : ℝ} (hr : 0 < r) (col row : ℝ) :
    Measurable (fun q => roadCorner (R q) (S q) r col row) := by
  apply measurable_cornerVertex (by linarith only [hr]) (by linarith only [hr])
  · exact (measurable_roadRecord _ _ (by linarith only [hr])).comp hR
  · exact (measurable_roadRecord _ _ (by linarith only [hr])).comp hS

theorem measurable_secondRoadRoute {α : Type*} [MeasurableSpace α]
    {bottom right left top : α → ParametrizedWalk}
    (hb : Measurable bottom) (hr : Measurable right) (hl : Measurable left) (ht : Measurable top)
    {r : ℝ} (hpos : 0 < r) :
    Measurable (fun q => secondRoadRoute (bottom q) (right q) (left q) (top q) r) := by
  apply measurable_routeFromCorners
  · exact measurable_recordWalk (by norm_num) ((measurable_roadRecord _ _ (by norm_num)).comp hl)
  · exact measurable_recordWalk (by norm_num) ((measurable_roadRecord _ _ (by norm_num)).comp ht)
  · exact measurable_roadCorner hb hl hpos 0 0
  · exact measurable_roadCorner ht hl hpos 0 200
  · exact measurable_roadCorner ht hr hpos 200 200

theorem roadRoutes_same_endpoints {bottom right left top : ParametrizedWalk} {r : ℝ}
    {p q : SIPath} (hp : firstRoadRoute bottom right left top r = some p)
    (hq : secondRoadRoute bottom right left top r = some q) :
    p.start = q.start ∧ p.finish = q.finish := by
  obtain ⟨x, y, z, s, hx, _, hz, _, rfl⟩ := routeFromCorners_spec hp
  obtain ⟨x', y', z', t, hx', _, hz', _, rfl⟩ := routeFromCorners_spec hq
  exact ⟨Option.some.inj (hx.symm.trans hx'), Option.some.inj (hz.symm.trans hz')⟩

theorem routeFromCorners_defect_le
    {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} {ω : Config}
    (hB : ∀ u v (huv : grid.Adj u v), B ω 0 v - B ω 0 u ≤ (ω ⟨s(u, v), huv⟩ : ℝ))
    {p q : SIPath} {X Y Z : Option (ℤ × ℤ)} {w : SIPath}
    (hw : routeFromCorners p q X Y Z = some w) :
    walkDefect B ω w.walk ≤ walkDefect B ω p.walk + walkDefect B ω q.walk := by
  obtain ⟨x, y, z, s, _, _, _, hs, rfl⟩ := routeFromCorners_spec hw
  exact routeVia_defect_le hB hs

theorem secondRoadRoute_eq_of_records_eq {bottom right left top bottom' right' left' top' : ParametrizedWalk}
    {r : ℝ}
    (hl : roadRecord left (-1/2) (200+1/2) (by norm_num) =
      roadRecord left' (-1/2) (200+1/2) (by norm_num))
    (ht : roadRecord top (-1/2) (200+1/2) (by norm_num) =
      roadRecord top' (-1/2) (200+1/2) (by norm_num))
    (hx : roadCorner bottom left r 0 0 = roadCorner bottom' left' r 0 0)
    (hw : roadCorner top left r 0 200 = roadCorner top' left' r 0 200)
    (hz : roadCorner top right r 200 200 = roadCorner top' right' r 200 200) :
    secondRoadRoute bottom right left top r = secondRoadRoute bottom' right' left' top' r := by
  unfold secondRoadRoute
  rw [recordWalk_eq_of_record_eq (by norm_num) hl, recordWalk_eq_of_record_eq (by norm_num) ht,
    hx, hw, hz]

end AhlbergHoffman.Strict.Roads
