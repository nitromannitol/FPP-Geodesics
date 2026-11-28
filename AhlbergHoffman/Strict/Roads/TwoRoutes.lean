/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.WindowRoutes
public import AhlbergHoffman.Strict.R415.P1.Coding.Translation

/-! # The two finite routes around the four crossing corners

The four actual tracked roads produce
two forward physical walks with common endpoints. The second selector uses
only the three corner records and the left and top side records.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace AhlbergHoffman.Strict.Roads

open R415.P1

def routeFromCorners (p q : SIPath) (x y z : Option (ℤ × ℤ)) : Option SIPath :=
  x.bind (fun x => y.bind (fun y => z.bind (fun z =>
    (routeVia p q x y z).map (fun r => ⟨x, z, r⟩))))

theorem routeFromCorners_some (p q : SIPath) (x y z : ℤ × ℤ) :
    routeFromCorners p q (some x) (some y) (some z) =
      (routeVia p q x y z).map (fun r => ⟨x, z, r⟩) := rfl

def roadCorner (R S : ParametrizedWalk) (r col row : ℝ) : Option (ℤ × ℤ) :=
  cornerVertex R S (col - 4*r) (col + 4*r) (row - 4*r) (row + 4*r)

def firstRoadRoute (bottom right left top : ParametrizedWalk) (r : ℝ) : Option SIPath :=
  routeFromCorners (recordWalk bottom (-1/2) (200+1/2))
    (recordWalk right (-1/2) (200+1/2))
    (roadCorner bottom left r 0 0) (roadCorner bottom right r 200 0)
    (roadCorner top right r 200 200)

def secondRoadRoute (bottom right left top : ParametrizedWalk) (r : ℝ) : Option SIPath :=
  routeFromCorners (recordWalk left (-1/2) (200+1/2))
    (recordWalk top (-1/2) (200+1/2))
    (roadCorner bottom left r 0 0) (roadCorner top left r 0 200)
    (roadCorner top right r 200 200)

theorem exists_routeFromCorners_between_windows (R S : ParametrizedWalk)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1/100)
    (hR : ∀ i : ℤ, R.1.2 (i+1) - R.1.2 i ≤ 3*r)
    (hS : ∀ i : ℤ, S.1.2 (i+1) - S.1.2 i ≤ 3*r)
    {x y z : ℤ × ℤ}
    (hx : x ∈ (recordWalk R (0-4*r) (0+4*r)).walk.support)
    (hyR : y ∈ (recordWalk R (200-4*r) (200+4*r)).walk.support)
    (hyS : y ∈ (recordWalk S (0-4*r) (0+4*r)).walk.support)
    (hz : z ∈ (recordWalk S (200-4*r) (200+4*r)).walk.support) :
    ∃ p : SIPath, routeFromCorners (recordWalk R (-1/2) (200+1/2))
      (recordWalk S (-1/2) (200+1/2)) (some x) (some y) (some z) = some p := by
  have ha : 0-4*r ≤ 0+4*r := by linarith only [hr]
  have hb : 200-4*r ≤ 200+4*r := by linarith only [hr]
  have ho : (0+4*r) + 3*r < (200-4*r) - 3*r := by linarith only [hr1]
  have hlo : -1/2 ≤ 0-4*r := by linarith only [hr1]
  have hhi : 200+4*r ≤ 200+1/2 := by linarith only [hr1]
  obtain ⟨s, hs⟩ := sideSegment_exists_between_windows R ha hb hR ho hlo hhi hx hyR
  obtain ⟨t, ht⟩ := sideSegment_exists_between_windows S ha hb hS ho hlo hhi hyS hz
  refine ⟨⟨x, z, s.append t⟩, ?_⟩
  simp only [routeFromCorners_some, routeVia, hs, ht, Option.bind_some, Option.map_some]

theorem exists_twoRoadRoutes {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f)
    (bottom right left top : ParametrizedWalk) {n r : ℝ}
    (hn : 0 < n) (hr : 0 ≤ r) (hr1 : r ≤ 1/100)
    (hscale : ‖g.frame.toContinuousLinearMap‖ / n ≤ r)
    (hbottom : ∀ u : ℝ, ‖g.frame ((1/n) • walkPoint bottom u -
      ((0 : ℝ) • directionB g + bottom.1.2 u • directionA g))‖ ≤ r)
    (hright : ∀ u : ℝ, ‖g.frame ((1/n) • walkPoint right u -
      ((200 : ℝ) • directionA g + right.1.2 u • directionB g))‖ ≤ r)
    (hleft : ∀ u : ℝ, ‖g.frame ((1/n) • walkPoint left u -
      ((0 : ℝ) • directionA g + left.1.2 u • directionB g))‖ ≤ r)
    (htop : ∀ u : ℝ, ‖g.frame ((1/n) • walkPoint top u -
      ((200 : ℝ) • directionB g + top.1.2 u • directionA g))‖ ≤ r) :
    (∃ p, firstRoadRoute bottom right left top r = some p) ∧
      (∃ q, secondRoadRoute bottom right left top r = some q) := by
  obtain ⟨x, hx⟩ := exists_cornerVertex g bottom left hn hr 0 0 hbottom hleft
  obtain ⟨y, hy⟩ := exists_cornerVertex g bottom right hn hr 200 0 hbottom hright
  obtain ⟨z, hz⟩ := exists_cornerVertex g top right hn hr 200 200 htop hright
  obtain ⟨w, hw⟩ := exists_cornerVertex g top left hn hr 0 200 htop hleft
  have hx' := firstCommonVertex_spec hx
  have hy' := firstCommonVertex_spec hy
  have hz' := firstCommonVertex_spec hz
  have hw' := firstCommonVertex_spec hw
  have hA : g.frame (directionA g) 0 = 1 := by rw [frame_directionA]; norm_num
  have hB : g.frame (directionB g) 1 = 1 := by rw [frame_directionB]; norm_num
  have hsR (R : ParametrizedWalk) (d offset : Plane) (c : Fin 2)
      (hd : g.frame d c = 1)
      (hR : ∀ u : ℝ, ‖g.frame ((1/n) • walkPoint R u - (offset + R.1.2 u • d))‖ ≤ r) :
      ∀ i : ℤ, R.1.2 (i+1) - R.1.2 i ≤ 3*r := by
    intro i
    have hh := clock_step_le_of_tracking R g.frame d offset hn c hd hR i
    linarith only [hh, hscale]
  constructor
  · unfold firstRoadRoute
    rw [show roadCorner bottom left r 0 0 = some x from hx,
      show roadCorner bottom right r 200 0 = some y from hy,
      show roadCorner top right r 200 200 = some z from hz]
    exact exists_routeFromCorners_between_windows bottom right hr hr1
      (hsR bottom _ _ 0 hA hbottom) (hsR right _ _ 1 hB hright) hx'.1 hy'.1 hy'.2 hz'.2
  · unfold secondRoadRoute
    rw [show roadCorner bottom left r 0 0 = some x from hx,
      show roadCorner top left r 0 200 = some w from hw,
      show roadCorner top right r 200 200 = some z from hz]
    exact exists_routeFromCorners_between_windows left top hr hr1
      (hsR left _ _ 1 hB hleft) (hsR top _ _ 0 hA htop) hx'.2 hw'.2 hw'.1 hz'.1

end AhlbergHoffman.Strict.Roads
