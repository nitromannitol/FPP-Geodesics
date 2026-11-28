/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.BracketAux.Shift
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Bridge.Shift

/-!
# Auxiliary lemmas for `latticeShift_line_iff`

Transport of rays, bigeodesics, block tests and occupation along the lattice translation
`x ↦ x + z`, built on the walk equivalence `Bridge.walkEquivOfIso (Bridge.shiftIso z)`.
-/

public section

namespace AhlbergHoffman.A2.EndBoundary

theorem lineShift_latticeShift_eq_comp (z : ℤ × ℤ) (ω : Config) :
    latticeShift z ω = ω ∘ Bridge.edgeShift z := by
  funext e
  apply congrArg ω
  apply Subtype.ext
  rfl

/-- The cost of a walk in `θ_z ω` is the cost of the translated walk in `ω`. -/
theorem lineShift_walkCost_eq (z : ℤ × ℤ) (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    walkCost (latticeShift z ω) p =
      walkCost ω (Bridge.walkEquivOfIso (Bridge.shiftIso z) u v p) := by
  rw [lineShift_latticeShift_eq_comp, Bridge.walkCost_comp_edgeShift]

/-- Translating the segments of a ray along `x ↦ x + z`. -/
theorem lineShift_map_raySegment (z : ℤ × ℤ) (g : ℕ → ℤ × ℤ)
    (hg : ∀ k, grid.Adj (g k) (g (k + 1)))
    (hg' : ∀ k, grid.Adj (g k + z) (g (k + 1) + z)) (i n : ℕ) :
    (raySegment g hg i n).map (Bridge.shiftIso z).toHom =
      raySegment (fun k => g k + z) hg' i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((raySegment g hg i n).concat (hg (i + n))).map (Bridge.shiftIso z).toHom =
      (raySegment (fun k => g k + z) hg' i n).concat (hg' (i + n))
    rw [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.map_append, ih]
    simp only [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.map_cons,
      SimpleGraph.Walk.map_nil]
    rfl

theorem lineShift_adj_iff (z : ℤ × ℤ) (a b : ℤ × ℤ) :
    grid.Adj (a + z) (b + z) ↔ grid.Adj a b :=
  (Bridge.shiftIso z).map_rel_iff

/-- A semi-infinite path is a ray of `θ_z ω` iff its translate is a ray of `ω`. -/
theorem lineShift_isRay_iff (z : ℤ × ℤ) (ω : Config) (g : ℕ → ℤ × ℤ) :
    IsRay (latticeShift z ω) g ↔ IsRay ω (fun k => g k + z) := by
  constructor
  · rintro ⟨hg, hgeo⟩
    have hg' : ∀ k, grid.Adj (g k + z) (g (k + 1) + z) := fun k =>
      (lineShift_adj_iff z _ _).2 (hg k)
    refine ⟨hg', fun i n => ?_⟩
    rw [← lineShift_map_raySegment z g hg hg' i n]
    exact (PartC.isGeodesic_latticeShift_iff z ω _).1 (hgeo i n)
  · rintro ⟨hg', hgeo⟩
    have hg : ∀ k, grid.Adj (g k) (g (k + 1)) := fun k =>
      (lineShift_adj_iff z _ _).1 (hg' k)
    refine ⟨hg, fun i n => ?_⟩
    rw [PartC.isGeodesic_latticeShift_iff]
    have h := hgeo i n
    rw [← lineShift_map_raySegment z g hg hg' i n] at h
    exact h

/-- A path is a bigeodesic of `θ_z ω` iff its translate is a bigeodesic of `ω`. -/
theorem lineShift_isBigeodesic_iff (z : ℤ × ℤ) (ω : Config) (g : ℤ → ℤ × ℤ) :
    IsBigeodesic (latticeShift z ω) g ↔ IsBigeodesic ω (fun j => g j + z) := by
  unfold IsBigeodesic
  refine forall_congr' fun i => ?_
  exact lineShift_isRay_iff z ω (fun k : ℕ => g (i + k))

/-- The segment costs of a line in `θ_z ω` are those of the translated line in `ω`. -/
theorem lineShift_lineSegmentCost_eq (z : ℤ × ℤ) (ω : Config) (q : ℤ → ℤ × ℤ)
    (hq : ∀ j : ℤ, grid.Adj (q j) (q (j + 1)))
    (hq' : ∀ j : ℤ, grid.Adj (q j + z) (q (j + 1) + z)) (i j : ℤ) :
    lineSegmentCost (latticeShift z ω) q hq i j =
      lineSegmentCost ω (fun j => q j + z) hq' i j := by
  unfold lineSegmentCost
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2

/-- Avoiding the vertices of a line segment is invariant under translation. -/
theorem lineShift_avoid_iff (z : ℤ × ℤ) (q : ℤ → ℤ × ℤ) (a b : ℤ) {u v : ℤ × ℤ}
    (P : grid.Walk u v) :
    (∀ w ∈ P.support, w ∉ q '' Set.Icc a b) ↔
      ∀ w ∈ (Bridge.walkEquivOfIso (Bridge.shiftIso z) u v P).support,
        w ∉ (fun j => q j + z) '' Set.Icc a b := by
  rw [Bridge.support_walkEquivOfIso]
  constructor
  · intro h w hw hwq
    obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hw
    obtain ⟨k, hk, hkw⟩ := hwq
    apply h w' hw'
    exact ⟨k, hk, add_right_cancel hkw⟩
  · intro h w hw hwq
    obtain ⟨k, hk, rfl⟩ := hwq
    exact h _ (List.mem_map.2 ⟨_, hw, rfl⟩) ⟨k, hk, rfl⟩

/-- The block test of a line in `θ_z ω` is the block test of its translate in `ω`. -/
theorem lineShift_blockTest_iff (z : ℤ × ℤ) (ω : Config) (q : ℤ → ℤ × ℤ)
    (hq : ∀ j : ℤ, grid.Adj (q j) (q (j + 1)))
    (hq' : ∀ j : ℤ, grid.Adj (q j + z) (q (j + 1) + z)) (a b : ℤ) (M : ℝ) :
    BlockTest (latticeShift z ω) q hq a b M ↔ BlockTest ω (fun j => q j + z) hq' a b M := by
  unfold BlockTest
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ =>
    forall_congr' fun _ => ?_
  refine (Bridge.walkEquivOfIso (Bridge.shiftIso z) (q i) (q j)).forall_congr fun P => ?_
  rw [lineShift_avoid_iff z q a b P, lineShift_lineSegmentCost_eq z ω q hq hq',
    lineShift_walkCost_eq]
  exact Iff.rfl

/-- A site is occupied in `θ_z ω` iff its translate is occupied in `ω`. -/
theorem lineShift_isOccupied_iff (z : ℤ × ℤ) (ω : Config) (o : ℤ × ℤ) :
    IsOccupied (latticeShift z ω) o ↔ IsOccupied ω (o + z) := by
  constructor
  · rintro ⟨g, hinj, hbi, k, hk⟩
    refine ⟨fun j => g j + z, fun i j h => hinj (add_right_cancel h),
      (lineShift_isBigeodesic_iff z ω g).1 hbi, k, ?_⟩
    simp [hk]
  · rintro ⟨g, hinj, hbi, k, hk⟩
    refine ⟨fun j => g j - z, fun i j h => hinj (sub_left_injective h), ?_, k, ?_⟩
    · rw [lineShift_isBigeodesic_iff]
      simpa only [sub_add_cancel] using hbi
    · simp [hk]

end AhlbergHoffman.A2.EndBoundary
