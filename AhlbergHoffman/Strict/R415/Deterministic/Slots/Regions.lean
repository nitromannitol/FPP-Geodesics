/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Digital
public import AhlbergHoffman.Strict.R415.Deterministic.Slots.PrimaryBands
public import AhlbergHoffman.Strict.Interfaces.SI
import AhlbergHoffman.R418.Basic.Plane

/-! # Bounded slot regions and total bounded slot versions

Road tracking is almost sure, whereas a slot's
input support must be bounded on every input. A slot therefore uses a bounded
vertex region around the nominal cut and a bounded edge region (the primary band
`|y| ≤ 3s` intersected with the slab interval `x ∈ [i - 1, i + 2]`). The total
version keeps the raw vertex when it lies in its region (otherwise the lattice
anchor `i z`) and the raw candidate when its endpoints match and all its edges pass
the edge test (otherwise the fixed lattice segment between the two vertices).

On every input the bounded paths use only edges of the slot's edge region, hence
only primitives in slabs at distance at most two. On the tracking event the
actual canonical cuts and both actual candidates pass all tests, so the bounded
versions coincide with them. The only scale requirement is a lattice padding
threshold depending on the frame and the widths; no law, road rule, cap or
failure tolerance enters.
-/

@[expose] public noncomputable section

open Set
open scoped Classical

namespace AhlbergHoffman.Strict.R415.Deterministic.Slots

/-! ### Slot regions -/

def frameCoordinate (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (i : Fin 2) : Plane →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp frame.toContinuousLinearMap

/-- Vertices near the nominal cut `i` of a baseline at transverse height zero. -/
def slotVertexRegion (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (n r : ℝ) (i : ℤ) : Set (ℤ × ℤ) :=
  {x | |frame ((1 / n) • toPlane x) 0 - i| ≤ 10 * r ∧
    |frame ((1 / n) • toPlane x) 1| ≤ 2 * r}

/-- The primary band intersected with the longitudinal slab interval `[i - 1, i + 2]`. -/
def slotEdgeRegion (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (n s : ℝ) (i : ℤ) : Set Edge :=
  retainedBand (frameCoordinate frame 1) n (-3 * s) (3 * s) ∩
    retainedBand (frameCoordinate frame 0) n ((i : ℝ) - 1) ((i : ℝ) + 2)

/-- A true lattice period `z` supplies the deterministic base point `i z` of region `i`. -/
theorem slot_anchor_mem (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (n r : ℝ) (hr : 0 ≤ r)
    (z : ℤ × ℤ) (hz : frame ((1 / n) • toPlane z) = Pi.single 0 1) (i : ℤ) :
    i • z ∈ slotVertexRegion frame n r i := by
  have he : frame ((1 / n) • toPlane (i • z)) = (i : ℝ) • Pi.single 0 1 := by
    rw [R418.toPlane_zsmul, smul_comm (1 / n), map_smul, hz]
  change |frame ((1 / n) • toPlane (i • z)) 0 - i| ≤ 10 * r ∧
    |frame ((1 / n) • toPlane (i • z)) 1| ≤ 2 * r
  rw [he]
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, sub_self, abs_zero,
    Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero]
  constructor <;> positivity

/-! ### The actual candidates in their regions -/

theorem network_tracking_coordinates {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f)
    (R : ParametrizedWalk) (n r : ℝ)
    (hR : ∀ u, ‖g.frame ((1 / n) • walkPoint R u - R.1.2 u • Roads.directionA g)‖ ≤ r)
    (u : ℝ) :
    |networkFrame g ((1 / n) • walkPoint R u) 0 - R.1.2 u| ≤ 2 * r ∧
      |networkFrame g ((1 / n) • walkPoint R u) 1| ≤ 2 * r := by
  have hn := (norm_networkFrame_le_two g _).trans
    (mul_le_mul_of_nonneg_left (hR u) (by norm_num))
  have hx := (norm_le_pi_norm (networkFrame g ((1 / n) • walkPoint R u -
    R.1.2 u • Roads.directionA g)) 0).trans hn
  have hy := (norm_le_pi_norm (networkFrame g ((1 / n) • walkPoint R u -
    R.1.2 u • Roads.directionA g)) 1).trans hn
  constructor
  · simpa only [map_sub, map_smul, networkFrame_directionA, Pi.sub_apply, Pi.smul_apply,
      Pi.single_eq_same, smul_eq_mul, mul_one, Real.norm_eq_abs] using hx
  · simpa only [map_sub, map_smul, networkFrame_directionA, Pi.sub_apply, Pi.smul_apply,
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_zero, sub_zero,
      Real.norm_eq_abs] using hy

theorem primary_cut_mem_slotVertexRegion {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f)
    (R : ParametrizedWalk) (n r : ℝ) (i a : ℤ)
    (hR : ‖g.frame ((1 / n) • walkPoint R a - R.1.2 a • Roads.directionA g)‖ ≤ r)
    (hclock : |R.1.2 a - i| ≤ 8 * r) :
    R.1.1 a ∈ slotVertexRegion (networkFrame g) n r i := by
  have hn := (norm_networkFrame_le_two g _).trans (mul_le_mul_of_nonneg_left hR (by norm_num))
  have hx := (norm_le_pi_norm (networkFrame g ((1 / n) • walkPoint R a -
    R.1.2 a • Roads.directionA g)) 0).trans hn
  have hy := (norm_le_pi_norm (networkFrame g ((1 / n) • walkPoint R a -
    R.1.2 a • Roads.directionA g)) 1).trans hn
  simp only [map_sub, map_smul, networkFrame_directionA, Pi.sub_apply, Pi.smul_apply,
    Pi.single_eq_same, smul_eq_mul, mul_one, Real.norm_eq_abs, P1.walkPoint_int] at hx
  simp only [map_sub, map_smul, networkFrame_directionA, Pi.sub_apply, Pi.smul_apply,
    Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_zero, sub_zero,
    Real.norm_eq_abs, P1.walkPoint_int] at hy
  have hx' : |networkFrame g ((1 / n) • toPlane (R.1.1 a)) 0 - R.1.2 a| ≤ 2 * r := by
    simpa only [map_smul, Pi.smul_apply, smul_eq_mul] using hx
  have hy' : |networkFrame g ((1 / n) • toPlane (R.1.1 a)) 1| ≤ 2 * r := by
    simpa only [map_smul, Pi.smul_apply, smul_eq_mul] using hy
  refine ⟨?_, hy'⟩
  have ht := abs_sub_le (networkFrame g ((1 / n) • toPlane (R.1.1 a)) 0) (R.1.2 a) i
  linarith only [ht, hx', hclock]

/-- Source tracking of the walls in the original frame gives their tracking in
vertical-wall coordinates with radius `4r`. -/
theorem sloped_wall_tracking {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f)
    (W : ℤ → ParametrizedWalk) (n r : ℝ) (offset : ℤ → ℝ)
    (hW : ∀ i u, ‖g.frame ((1 / n) • walkPoint (W i) u -
      ((i : ℝ) • (slopedFrame g).symm (Pi.single 0 1) + offset i • Roads.directionB g +
        (W i).1.2 u • Roads.directionB g))‖ ≤ r) :
    ∀ j u, |slopedFrame g ((1 / n) • walkPoint (W j) u) 0 - j| ≤ 4 * r ∧
      |slopedFrame g ((1 / n) • walkPoint (W j) u) 1 - (offset j + (W j).1.2 u)| ≤ 4 * r := by
  intro j
  apply vertical_tracking_of_norm (W j) (slopedFrame g) n j (offset j) (4 * r)
  intro u
  rw [slopedFrame_symm_vertical]
  exact (norm_slopedFrame_le_four g _).trans (mul_le_mul_of_nonneg_left (hW j u) (by norm_num))

/-! ### Total bounded versions -/

theorem siPath_ext {p q : SIPath} (hx : p.start = q.start)
    (hy : p.finish = q.finish) (hs : p.walk.support = q.walk.support) : p = q := by
  rcases p with ⟨x, y, p⟩
  rcases q with ⟨x', y', q⟩
  cases hx
  cases hy
  have he := SimpleGraph.Walk.support_injective hs
  cases he
  rfl

/-- The raw vertex if it lies in the region, otherwise the deterministic base point. -/
def boundedVertex (A : Set (ℤ × ℤ)) (d : A) (x : ℤ × ℤ) : A :=
  if hx : x ∈ A then ⟨x, hx⟩ else d

theorem boundedVertex_eq (A : Set (ℤ × ℤ)) (d : A) (x : ℤ × ℤ) (hx : x ∈ A) :
    (boundedVertex A d x).val = x := by
  simp only [boundedVertex, dite_eq_left hx]

/-- The raw path if its endpoints match and all its edges lie in `E`, otherwise the
fallback walk. -/
def boundedCandidate (E : Set Edge) (u v : ℤ × ℤ) (fallback : grid.Walk u v) (p : SIPath) :
    grid.Walk u v :=
  if ht : p.start = u ∧ p.finish = v ∧
      ∀ d ∈ p.walk.darts, (⟨d.edge, d.edge_mem⟩ : Edge) ∈ E then
    p.walk.copy ht.1 ht.2.1
  else fallback

theorem boundedCandidate_eq (E : Set Edge) (u v : ℤ × ℤ) (fallback : grid.Walk u v)
    (p : SIPath) (hu : p.start = u) (hv : p.finish = v)
    (hp : ∀ d ∈ p.walk.darts, (⟨d.edge, d.edge_mem⟩ : Edge) ∈ E) :
    (⟨u, v, boundedCandidate E u v fallback p⟩ : SIPath) = p := by
  apply siPath_ext hu.symm hv.symm
  simp only [boundedCandidate, dite_eq_left (show p.start = u ∧ p.finish = v ∧
    (∀ d ∈ p.walk.darts, (⟨d.edge, d.edge_mem⟩ : Edge) ∈ E) from ⟨hu, hv, hp⟩),
    SimpleGraph.Walk.support_copy]

section Bounded

variable (A : ℤ → Set (ℤ × ℤ)) (anchor : ∀ i, A i) (E : ℤ → Set Edge)
  (fallback : ∀ i, ∀ u : A i, ∀ v : A (i + 1), grid.Walk u.val v.val)

/-- The total slot vertex. -/
def boundedSlotVertex (v : ℤ → ℤ × ℤ) (i : ℤ) : A i := boundedVertex (A i) (anchor i) (v i)

/-- The total slot path between the total vertices of slots `i` and `i + 1`. -/
def boundedSlotPath (v : ℤ → ℤ × ℤ) (p : ℤ → SIPath) (i : ℤ) :
    grid.Walk (boundedSlotVertex A anchor v i).val (boundedSlotVertex A anchor v (i + 1)).val :=
  boundedCandidate (E i) _ _
    (fallback i (boundedSlotVertex A anchor v i) (boundedSlotVertex A anchor v (i + 1))) (p i)

/-- When the raw data pass the local tests, the total version is the raw data. -/
theorem boundedSlotPath_agrees (v : ℤ → ℤ × ℤ) (p : ℤ → SIPath) (i : ℤ)
    (hv₀ : v i ∈ A i) (hv₁ : v (i + 1) ∈ A (i + 1))
    (hp : (p i).start = v i ∧ (p i).finish = v (i + 1) ∧
      ∀ d ∈ (p i).walk.darts, (⟨d.edge, d.edge_mem⟩ : Edge) ∈ E i) :
    (boundedSlotVertex A anchor v i).val = v i ∧
      (boundedSlotVertex A anchor v (i + 1)).val = v (i + 1) ∧
      (⟨_, _, boundedSlotPath A anchor E fallback v p i⟩ : SIPath) = p i := by
  have h₀ := boundedVertex_eq (A i) (anchor i) (v i) hv₀
  have h₁ := boundedVertex_eq (A (i + 1)) (anchor (i + 1)) (v (i + 1)) hv₁
  refine ⟨h₀, h₁, ?_⟩
  exact boundedCandidate_eq (E i) _ _ _ (p i) (hp.1.trans h₀.symm) (hp.2.1.trans h₁.symm) hp.2.2

end Bounded

/-! ### The concrete local slots -/

end AhlbergHoffman.Strict.R415.Deterministic.Slots
