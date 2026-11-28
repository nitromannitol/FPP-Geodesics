/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.ComparisonInvariant

/-! # The comparison route traverses no edited edge

Tracking puts each actual left or
top occurrence in a tube separated from the region. This controls physical
cost as well as the rule's input support.
-/

@[expose] public noncomputable section

open SimpleGraph

namespace AhlbergHoffman.Strict.Roads

open R415.P1

theorem recordWalk_dart_occurrence (R : ParametrizedWalk) (a b : ℝ)
    {d : grid.Dart} (hd : d ∈ (recordWalk R a b).walk.darts) :
    ∃ i : ℤ, (⟨d.edge, d.edge_mem⟩ : Edge) = ⟨s(R.1.1 i, R.1.1 (i+1)), R.2.1 i⟩ := by
  have hh : d.toProd ∈ (windowWalk R (cutParameter R a) (lastParameter R b)).darts.map Dart.toProd :=
    List.mem_map.mpr ⟨d, hd, rfl⟩
  rw [windowWalk_darts] at hh
  obtain ⟨j, _, hj⟩ := List.mem_map.mp hh
  refine ⟨⌊cutParameter R a⌋ + j, ?_⟩
  apply Subtype.ext
  exact congrArg (fun xy : (ℤ × ℤ) × (ℤ × ℤ) => s(xy.1,xy.2)) hj.symm

theorem occurrenceEdge_mem_tube {n : ℕ+} (frame : Plane ≃L[ℝ] (Fin 2 → ℝ))
    (R : ParametrizedWalk) (d : Plane) {r : ℝ} (hr : r ≤ 10)
    (hR : ∀ u : ℝ, ‖frame ((1/(n : ℝ)) • walkPoint R u - R.1.2 u • d)‖ ≤ r) (i : ℤ) :
    (⟨s(R.1.1 i, R.1.1 (i+1)), R.2.1 i⟩ : Edge) ∈
      nominalTubeEdges n frame d (R.1.2 i) (R.1.2 i) := by
  refine ⟨R.1.1 i, R.1.1 (i+1), rfl, ⟨0, ?_⟩⟩
  refine ⟨R.1.2 i, ⟨le_rfl, le_rfl⟩, ?_⟩
  change ‖frame ((1/(n : ℝ)) • ((1-(0 : ℝ)) • toPlane (R.1.1 i) +
    (0 : ℝ) • toPlane (R.1.1 (i+1))) - R.1.2 i • d)‖ ≤ 10
  simpa only [sub_zero, one_smul, zero_smul, add_zero, walkPoint_int]
    using (hR i).trans hr

theorem routeFromCorners_darts_subset {p q : SIPath} {X Y Z : Option (ℤ × ℤ)} {w : SIPath}
    (hw : routeFromCorners p q X Y Z = some w) :
    ∀ d ∈ w.walk.darts, d ∈ p.walk.darts ∨ d ∈ q.walk.darts := by
  obtain ⟨x, y, z, s, _, _, _, hVia, rfl⟩ := routeFromCorners_spec hw
  obtain ⟨s, t, hs, ht, rfl⟩ := routeVia_spec hVia
  intro d hd
  change d ∈ (s.append t).darts at hd
  rw [Walk.darts_append] at hd
  rcases List.mem_append.mp hd with hd | hd
  · exact Or.inl ((sideSegment_isSubwalk hs).darts_subset hd)
  · exact Or.inr ((sideSegment_isSubwalk ht).darts_subset hd)

theorem secondRoadRoute_edges_outside_region {μ : PlaneNorm} {f : FlatFace μ}
    (g : RoadGeometry f) {n : ℕ+} (za zb : ℤ × ℤ)
    (hza : toPlane za = (n : ℝ) • directionA g) (hzb : toPlane zb = (n : ℝ) • directionB g)
    (bottom right left rawTop : ParametrizedWalk)
    (hleft : ∀ u : ℝ, ‖g.frame ((1/(n : ℝ)) • walkPoint left u - left.1.2 u • directionB g)‖ ≤ (g.s : ℝ)/1000)
    (htop : ∀ u : ℝ, ‖g.frame ((1/(n : ℝ)) • walkPoint rawTop u - rawTop.1.2 u • directionA g)‖ ≤ (g.s : ℝ)/1000)
    {p : SIPath}
    (hp : secondRoadRoute bottom right left (translateRoad rawTop ((200 : ℤ) • zb))
      ((g.s : ℝ)/1000) = some p) :
    ∀ d ∈ p.walk.darts, (⟨d.edge, d.edge_mem⟩ : Edge) ∉ siRegionEdges (rectangleRegion g n za) := by
  have hr : (g.s : ℝ)/1000 ≤ 10 := by have hs := (road_s_bounds g).2; linarith only [hs]
  intro d hd he
  rcases routeFromCorners_darts_subset hp d hd with hdl | hdt
  · obtain ⟨i, hi⟩ := recordWalk_dart_occurrence left _ _ hdl
    rw [hi] at he
    exact rectangleRegion_left_excludes g n za hza he
      (occurrenceEdge_mem_tube g.frame left _ hr hleft i)
  · obtain ⟨i, hi⟩ := recordWalk_dart_occurrence (translateRoad rawTop ((200 : ℤ) • zb)) _ _ hdt
    have heq : (⟨d.edge, d.edge_mem⟩ : Edge) = Bridge.edgeShift ((200 : ℤ) • zb)
        ⟨s(rawTop.1.1 i, rawTop.1.1 (i+1)), rawTop.2.1 i⟩ := by
      rw [hi]
      apply Subtype.ext
      rfl
    rw [heq] at he
    exact rectangleRegion_top_excludes g n za hza zb hzb he
      (occurrenceEdge_mem_tube g.frame rawTop _ hr htop i)

theorem walkCost_eq_of_dart_weights_eq {u v : ℤ × ℤ} (p : grid.Walk u v)
    {ω ω' : Config} (hω : ∀ d ∈ p.darts, ω ⟨d.edge, d.edge_mem⟩ = ω' ⟨d.edge, d.edge_mem⟩) :
    walkCost ω p = walkCost ω' p := by
  unfold walkCost
  congr 1
  exact List.map_congr_left hω

end AhlbergHoffman.Strict.Roads
