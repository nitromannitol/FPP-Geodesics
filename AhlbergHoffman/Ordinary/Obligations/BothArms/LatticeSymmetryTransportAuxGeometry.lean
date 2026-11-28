/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsRay
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.RaySegment
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.WalkCost
public import AhlbergHoffman.Bridge.IsoWalk

/-!
# Relabelling the edges by a grid automorphism: costs, geodesics and rays

Auxiliary lemmas for `measurePreserving_comp_mapEdgeSet`. For an automorphism `σ` of the grid, the cost of a
walk `p` for the relabelled weights `ω ∘ σ.mapEdgeSet` is the cost for `ω` of the mapped walk `p.map σ.toHom`
(the darts of the mapped walk are the mapped darts). Hence passage times are transported, a walk is a geodesic
for the relabelled weights exactly when its image is a geodesic for `ω`, and the segments of the image of a path
are the images of its segments, so rays are transported both ways.
-/

public section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.Ordinary.LatticeSymmetryTransportAux

open AhlbergHoffman

/-- The cost of a walk for the relabelled weights is the cost of the mapped walk for the original weights. -/
lemma walkCost_comp_mapEdgeSet (ω : Config) (σ : grid ≃g grid) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    walkCost (ω ∘ σ.mapEdgeSet) p = walkCost ω (p.map σ.toHom) :=
  (Bridge.dartWeightSum_map σ (ωG := ω ∘ σ.mapEdgeSet) (ωH := ω) (fun _ => rfl) p).symm

/-- Passage times of the relabelled configuration are the passage times between the `σ`-images. -/
lemma passageTime_comp_mapEdgeSet (ω : Config) (σ : grid ≃g grid) (x y : ℤ × ℤ) :
    passageTime (ω ∘ σ.mapEdgeSet) x y = passageTime ω (σ x) (σ y) :=
  Bridge.iInf_dartWeightSum_map σ (ωG := ω ∘ σ.mapEdgeSet) (ωH := ω) (fun _ => rfl) x y

/-- A walk is a geodesic for the relabelled weights iff its `σ`-image is a geodesic for the original weights. -/
lemma isGeodesic_comp_mapEdgeSet_iff (ω : Config) (σ : grid ≃g grid) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    IsGeodesic (ω ∘ σ.mapEdgeSet) p ↔ IsGeodesic ω (p.map σ.toHom) := by
  unfold IsGeodesic
  rw [walkCost_comp_mapEdgeSet, passageTime_comp_mapEdgeSet]
  rfl

/-- The segments of the `σ`-image of a path are the `σ`-images of its segments. -/
lemma raySegment_comp (σ : grid ≃g grid) (g : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (g k) (g (k + 1)))
    (hg' : ∀ k, grid.Adj (σ (g k)) (σ (g (k + 1)))) (i n : ℕ) :
    raySegment (fun k => σ (g k)) hg' i n = (raySegment g hg i n).map σ.toHom := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [raySegment, ih, SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.map_append]
    rfl

/-- A path is a ray for the relabelled weights iff its `σ`-image is a ray for the original weights. -/
lemma isRay_comp_mapEdgeSet_iff (ω : Config) (σ : grid ≃g grid) (g : ℕ → ℤ × ℤ) :
    IsRay (ω ∘ σ.mapEdgeSet) g ↔ IsRay ω (fun k => σ (g k)) := by
  constructor
  · rintro ⟨hg, h⟩
    have hg' : ∀ k, grid.Adj (σ (g k)) (σ (g (k + 1))) := fun k => σ.map_adj_iff.2 (hg k)
    refine ⟨hg', fun i n => ?_⟩
    rw [raySegment_comp σ g hg hg']
    exact (isGeodesic_comp_mapEdgeSet_iff ω σ _).1 (h i n)
  · rintro ⟨hg', h⟩
    have hg : ∀ k, grid.Adj (g k) (g (k + 1)) := fun k => σ.map_adj_iff.1 (hg' k)
    refine ⟨hg, fun i n => ?_⟩
    rw [isGeodesic_comp_mapEdgeSet_iff, ← raySegment_comp σ g hg hg']
    exact h i n

end AhlbergHoffman.Ordinary.LatticeSymmetryTransportAux
