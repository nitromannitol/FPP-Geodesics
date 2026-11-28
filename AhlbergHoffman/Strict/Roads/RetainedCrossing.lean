/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.OccurrenceSubwalks
public import AhlbergHoffman.Strict.Roads.ClockAtVertex
public import AhlbergHoffman.Strict.Roads.RectangleRules
public import AhlbergHoffman.Strict.MI.MetricGraph.Walks

/-! # The central crossing is retained by the old first route

Loop deletion takes place only
after the complete central occurrence interval is inside the selected
bottom side. Its darts remain an ordered sublist of the old competitor.
-/

@[expose] public noncomputable section

open MeasureTheory SimpleGraph List

namespace AhlbergHoffman.Strict.Roads

open R415.P1

local instance retainedCrossingCountableSIPath : Countable SIPath := countable_siPath
local instance retainedCrossingMeasurableSIPath : MeasurableSpace SIPath := ⊤

def centralCrossing (R : ParametrizedWalk) : SIPath :=
  let p := recordWalk R 99 101
  ⟨p.start, p.finish, p.walk.bypass⟩

theorem measurable_centralCrossing {α : Type*} [MeasurableSpace α]
    {R : α → ParametrizedWalk} (hR : Measurable R) : Measurable (fun q => centralCrossing (R q)) :=
  (measurable_of_countable (fun p : SIPath => (⟨p.start, p.finish, p.walk.bypass⟩ : SIPath))).comp
    (measurable_recordWalk (by norm_num) ((measurable_roadRecord _ _ (by norm_num)).comp hR))

theorem centralCrossing_isPath (R : ParametrizedWalk) : (centralCrossing R).walk.IsPath :=
  SimpleGraph.Walk.bypass_isPath _

theorem central_record_isSubwalk_of_sideSegment {μ : PlaneNorm} {f : FlatFace μ}
    (g : RoadGeometry f) (R : ParametrizedWalk) {n r : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1/100)
    (hR : ∀ u : ℝ, ‖g.frame ((1/n) • walkPoint R u - R.1.2 u • directionA g)‖ ≤ r)
    (hstep : ∀ k : ℤ, R.1.2 (k+1) - R.1.2 k ≤ 3*r)
    {x y : ℤ × ℤ}
    (hx : x ∈ (recordWalk R (0-4*r) (0+4*r)).walk.support)
    (hy : y ∈ (recordWalk R (200-4*r) (200+4*r)).walk.support)
    {s : grid.Walk x y}
    (hs : sideSegment (recordWalk R (-1/2) (200+1/2)) x y = some s) :
    (recordWalk R 99 101).walk.IsSubwalk s := by
  let a := ⌊cutParameter R (-1/2)⌋
  let m := (⌈lastParameter R (200+1/2)⌉ - a).toNat
  have hsub : s.IsSubwalk (occurrenceWalk R a m) := sideSegment_isSubwalk hs
  obtain ⟨j, _, hj⟩ := occurrenceSubwalk_parameters R a m hsub
  have hA : g.frame (directionA g) 0 = 1 := by rw [frame_directionA]; norm_num
  have htrack : ∀ u : ℝ, ‖g.frame ((1/n) • walkPoint R u - (0+R.1.2 u • directionA g))‖ ≤ r := by
    simpa only [zero_add] using hR
  have hxj : R.1.1 (a+j) = x := by
    have hh := hj 0 (Nat.zero_le _)
    simpa only [Walk.getVert_zero, Nat.cast_zero, add_zero] using hh.symm
  have hyj : R.1.1 (a+j+s.length) = y := by
    have hh := hj s.length le_rfl
    simpa only [Walk.getVert_length] using hh.symm
  have hcx := (clock_bounds_of_corner_vertex R g.frame _ 0 hr 0 hA htrack hstep hx hxj).2
  have hcy := (clock_bounds_of_corner_vertex R g.frame _ 0 hr 0 hA htrack hstep hy hyj).1
  have hstart : a+j ≤ ⌊cutParameter R 99⌋ := by
    apply Int.le_floor.mpr
    apply ((lt_cutParameter_iff R 99 _).mpr ?_).le
    linarith only [hcx, hr1]
  have hend : ⌈lastParameter R 101⌉ ≤ a+j+s.length := by
    apply Int.ceil_le.mpr
    apply ((lastParameter_lt_iff R 101 _).mpr ?_).le
    linarith only [hcy, hr1]
  have hfc : ⌊cutParameter R 99⌋ ≤ ⌈lastParameter R 101⌉ :=
    (Int.floor_mono (cutParameter_le_lastParameter R (by norm_num))).trans (Int.floor_le_ceil _)
  have hN : ⌊cutParameter R 99⌋ + ((⌈lastParameter R 101⌉ - ⌊cutParameter R 99⌋).toNat : ℤ) =
      ⌈lastParameter R 101⌉ := by
    have hh := Int.toNat_of_nonneg (show 0 ≤ ⌈lastParameter R 101⌉ - ⌊cutParameter R 99⌋ by omega)
    omega
  apply occurrenceWalk_isSubwalk_of_getVert R s (a+j) hj _ _ hstart
  omega

theorem centralCrossing_retained_in_firstRoute {μ : PlaneNorm} {f : FlatFace μ}
    (g : RoadGeometry f) (bottom right left top : ParametrizedWalk) {n r : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1/100)
    (hbottom : ∀ u : ℝ, ‖g.frame ((1/n) • walkPoint bottom u - bottom.1.2 u • directionA g)‖ ≤ r)
    (hstep : ∀ k : ℤ, bottom.1.2 (k+1) - bottom.1.2 k ≤ 3*r)
    {p : SIPath} (hp : firstRoadRoute bottom right left top r = some p) :
    (centralCrossing bottom).walk.darts <+ p.walk.darts := by
  obtain ⟨x, y, z, p', hx, hy, _, hVia, rfl⟩ := routeFromCorners_spec hp
  have hx' := (firstCommonVertex_spec hx).1
  have hy' := (firstCommonVertex_spec hy).1
  obtain ⟨s, t, hs, _, rfl⟩ := routeVia_spec hVia
  have hinner := central_record_isSubwalk_of_sideSegment g bottom hr hr1 hbottom hstep hx' hy' hs
  change (centralCrossing bottom).walk.darts <+ (s.append t).darts
  rw [Walk.darts_append]
  exact ((recordWalk bottom 99 101).walk.darts_bypass_sublist_darts.trans
    hinner.darts_isInfix.sublist).trans (List.sublist_append_left _ _)

end AhlbergHoffman.Strict.Roads
