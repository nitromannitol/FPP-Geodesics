/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.OneCornerPocket
public import AhlbergHoffman.A2.PartF.Stmt.Chart
public import AhlbergHoffman.A2.PartC.MidpointAux.CornerGeometry

/-!
# At most one interior corner functional

Order two distinct interior supports by their
transverse coordinate, choose the extreme supports, and apply the two-interior-slope contradiction with
canonical data supplied by the existence of canonical families. The statement is conditional on those two inputs;
the ordering lemma is proved using the geometry of the support segment.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

namespace OneCornerPocketAux

/-- Increasing transverse coordinates give the three orders needed by the two-interior-slope contradiction. -/
theorem corner_interior_orders {μ : PlaneNorm} {p : Plane} (hp : μ.1 p = 1)
    {a b r s : Slope} (ha : a ∈ (supportSet μ p).extremePoints ℝ)
    (hb : b ∈ (supportSet μ p).extremePoints ℝ)
    (hmin : ∀ t ∈ supportSet μ p,
      PartC.cornerSupportParam p a ≤ PartC.cornerSupportParam p t)
    (hmax : ∀ t ∈ supportSet μ p,
      PartC.cornerSupportParam p t ≤ PartC.cornerSupportParam p b)
    (hr : r ∈ supportInterior μ p) (hs : s ∈ supportInterior μ p)
    (hlt : PartC.cornerSupportParam p r < PartC.cornerSupportParam p s) :
    SlopeCCW a r s ∧ SlopeCCW r s b ∧ SlopeCCW a s b := by
  have hrb := PartC.corner_supportInterior_param_between hp ha.1 hb.1 hmin hmax ha hb hr
  have hsb := PartC.corner_supportInterior_param_between hp ha.1 hb.1 hmin hmax ha hb hs
  have hp0 : p ≠ 0 := by
    intro he
    simp [he] at hp
  have horder {x y z : Slope} (hx : x ∈ supportSet μ p)
      (hy : y ∈ supportSet μ p) (hz : z ∈ supportSet μ p)
      (hxy : PartC.cornerSupportParam p x < PartC.cornerSupportParam p y)
      (hyz : PartC.cornerSupportParam p y < PartC.cornerSupportParam p z) :
      SlopeCCW x y z := by
    apply PartC.slopeCCW_of_positive_frame_ratios hp0
      (by rw [hx.2]; norm_num) (by rw [hy.2]; norm_num) (by rw [hz.2]; norm_num)
    · simpa only [PartC.cornerSupportParam, hx.2, hy.2, div_one] using hxy
    · simpa only [PartC.cornerSupportParam, hy.2, hz.2, div_one] using hyz
  exact ⟨horder ha.1 hr.1 hs.1 hrb.1 hlt,
    horder hr.1 hs.1 hb.1 hlt hsb.2,
    horder ha.1 hs.1 hb.1 hsb.1 hsb.2⟩

end OneCornerPocketAux

/-- The statement follows from the two-interior-slope contradiction and canonical existence. -/
theorem Route.F133 (hF132 : Stmt.F132) (hF202 : Stmt.F202) : Stmt.F133 := by
  intro P _ hP μ hμ p hp r hr s hs
  by_contra hne
  obtain ⟨C, hC⟩ := hF202 P hP
  obtain ⟨a, b, ha, hb, _, hbounds⟩ := PartC.exists_corner_support_extreme_endpoints hp
  have hparam : PartC.cornerSupportParam p r ≠ PartC.cornerSupportParam p s := by
    intro he
    exact hne (PartC.cornerSupportParam_injective hp.1 hr.2.1 hs.2.1 he)
  have hfalse {x y : Slope} (hx : x ∈ slopeSet P ∩ supportInterior μ p)
      (hy : y ∈ slopeSet P ∩ supportInterior μ p)
      (hlt : PartC.cornerSupportParam p x < PartC.cornerSupportParam p y) : False := by
    exact hF132 P hP hμ hC ⟨hp, rfl⟩ ha hb hx hy
      (OneCornerPocketAux.corner_interior_orders hp.1 ha hb
        (fun t ht => (hbounds t ht).1) (fun t ht => (hbounds t ht).2) hx.2 hy.2 hlt)
  rcases lt_or_gt_of_ne hparam with hlt | hgt
  · exact hfalse hr hs hlt
  · exact hfalse hs hr hgt

end AhlbergHoffman.A2.PartF
