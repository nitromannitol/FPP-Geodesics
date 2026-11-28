/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.Curve
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Closed unit squares and winding numbers away from a walk

The jump relations identify the values of all closed unit squares containing a point outside
the walk. The locally finite closed-square cover then gives a continuous integer-valued function
on the complement of the walk.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartC

open AhlbergHoffman.Planar

/-- The closed unit square with lower-left corner `z`. -/
def closedSquare (z : ℤ × ℤ) : Set Plane :=
  {p | (z.1 : ℝ) ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ z.1 + 1 ∧
    (z.2 : ℝ) ≤ p.ofLp 1 ∧ p.ofLp 1 ≤ z.2 + 1}

/-- The square selected by taking the floor of both coordinates. -/
noncomputable def floorSquare (p : Plane) : ℤ × ℤ :=
  (⌊p.ofLp 0⌋, ⌊p.ofLp 1⌋)

theorem mem_closedSquare_floorSquare (p : Plane) : p ∈ closedSquare (floorSquare p) :=
  ⟨Int.floor_le _, (Int.lt_floor_add_one _).le,
    Int.floor_le _, (Int.lt_floor_add_one _).le⟩

theorem floorSquare_eq_of_mem_openSquare {p : Plane} {z : ℤ × ℤ}
    (hp : p ∈ openSquare z) : floorSquare p = z := by
  exact Prod.ext (Int.floor_eq_iff.mpr ⟨hp.1.le, hp.2.1⟩)
    (Int.floor_eq_iff.mpr ⟨hp.2.2.1.le, hp.2.2.2⟩)

theorem walkNet_eq_zero_of_mem_segment {u : ℤ × ℤ} (c : squareLattice.Walk u u)
    {a b : ℤ × ℤ} {p : Plane} (hp : p ∉ walkCurve c)
    (hab : p ∈ segment ℝ (toPlane a) (toPlane b)) : walkNet c a b = 0 := by
  unfold walkNet
  apply List.sum_eq_zero
  intro t ht
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
  have hforward : ¬ (d.fst = a ∧ d.snd = b) := by
    rintro ⟨ha, hb⟩
    apply hp
    exact Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨hd, by rwa [ha, hb]⟩⟩
  have hbackward : ¬ (d.fst = b ∧ d.snd = a) := by
    rintro ⟨hb, ha⟩
    apply hp
    exact Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨hd, by
      rwa [hb, ha, segment_symm]⟩⟩
  simp only [stepNet, ite_eq_right hforward, ite_eq_right hbackward, sub_self]

theorem winding_eq_right_of_mem_closedSquare {u : ℤ × ℤ}
    (c : squareLattice.Walk u u) {z : ℤ × ℤ} {p : Plane}
    (hp : p ∉ walkCurve c) (hz : p ∈ closedSquare z)
    (hz' : p ∈ closedSquare (z + (1, 0))) :
    winding c z = winding c (z + (1, 0)) := by
  have hseg : p ∈ segment ℝ (toPlane (z + (1, 0))) (toPlane (z + (1, 1))) := by
    apply (mem_segment_of_adj (by
      change (SimpleGraph.fromRel _).Adj _ _
      rw [← squareLattice_eq_fromRel]
      apply squareLattice_adj_iff.mpr
      right; left; simp)).mpr
    simp only [closedSquare, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add,
      Int.cast_add, Int.cast_one, add_zero] at hz hz'
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, Int.cast_one,
      add_zero, min_self, max_self, min_eq_left (by linarith : (z.2 : ℝ) ≤ z.2 + 1),
      max_eq_right (by linarith : (z.2 : ℝ) ≤ z.2 + 1)]
    exact ⟨⟨hz'.1, hz.2.1⟩, hz.2.2⟩
  have h := (isWindingPair_winding c).right z
  rw [walkNet_eq_zero_of_mem_segment c hp hseg] at h
  exact sub_eq_zero.mp h

theorem winding_eq_up_of_mem_closedSquare {u : ℤ × ℤ}
    (c : squareLattice.Walk u u) {z : ℤ × ℤ} {p : Plane}
    (hp : p ∉ walkCurve c) (hz : p ∈ closedSquare z)
    (hz' : p ∈ closedSquare (z + (0, 1))) :
    winding c z = winding c (z + (0, 1)) := by
  have hseg : p ∈ segment ℝ (toPlane (z + (1, 1))) (toPlane (z + (0, 1))) := by
    apply (mem_segment_of_adj (by
      change (SimpleGraph.fromRel _).Adj _ _
      rw [← squareLattice_eq_fromRel]
      apply squareLattice_adj_iff.mpr
      right; right; left; simp)).mpr
    simp only [closedSquare, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add,
      Int.cast_add, Int.cast_one, add_zero] at hz hz'
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, Int.cast_one,
      add_zero, min_self, max_self, min_eq_right (by linarith : (z.1 : ℝ) ≤ z.1 + 1),
      max_eq_left (by linarith : (z.1 : ℝ) ≤ z.1 + 1)]
    exact ⟨⟨hz.1, hz.2.1⟩, ⟨hz'.2.2.1, hz.2.2.2⟩⟩
  have h := (isWindingPair_winding c).up z
  rw [walkNet_eq_zero_of_mem_segment c hp hseg] at h
  exact sub_eq_zero.mp h

theorem winding_eq_of_mem_closedSquare_same_snd {u : ℤ × ℤ}
    (c : squareLattice.Walk u u) {a b k : ℤ} {p : Plane}
    (hp : p ∉ walkCurve c) (ha : p ∈ closedSquare (a, k))
    (hb : p ∈ closedSquare (b, k)) : winding c (a, k) = winding c (b, k) := by
  have hab : a ≤ b + 1 := by
    have h : (a : ℝ) ≤ (b : ℝ) + 1 := ha.1.trans hb.2.1
    exact_mod_cast h
  have hba : b ≤ a + 1 := by
    have h : (b : ℝ) ≤ (a : ℝ) + 1 := hb.1.trans ha.2.1
    exact_mod_cast h
  have hcases : a = b ∨ b = a + 1 ∨ a = b + 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · rfl
  · simpa only [Prod.mk_add_mk, add_zero] using
      winding_eq_right_of_mem_closedSquare c hp ha
        (by simpa only [Prod.mk_add_mk, add_zero] using hb)
  · symm
    simpa only [Prod.mk_add_mk, add_zero] using
      winding_eq_right_of_mem_closedSquare c hp hb
        (by simpa only [Prod.mk_add_mk, add_zero] using ha)

theorem winding_eq_of_mem_closedSquare_same_fst {u : ℤ × ℤ}
    (c : squareLattice.Walk u u) {a b k : ℤ} {p : Plane}
    (hp : p ∉ walkCurve c) (ha : p ∈ closedSquare (k, a))
    (hb : p ∈ closedSquare (k, b)) : winding c (k, a) = winding c (k, b) := by
  have hab : a ≤ b + 1 := by
    have h : (a : ℝ) ≤ (b : ℝ) + 1 := ha.2.2.1.trans hb.2.2.2
    exact_mod_cast h
  have hba : b ≤ a + 1 := by
    have h : (b : ℝ) ≤ (a : ℝ) + 1 := hb.2.2.1.trans ha.2.2.2
    exact_mod_cast h
  have hcases : a = b ∨ b = a + 1 ∨ a = b + 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · rfl
  · simpa only [Prod.mk_add_mk, add_zero] using
      winding_eq_up_of_mem_closedSquare c hp ha
        (by simpa only [Prod.mk_add_mk, add_zero] using hb)
  · symm
    simpa only [Prod.mk_add_mk, add_zero] using
      winding_eq_up_of_mem_closedSquare c hp hb
        (by simpa only [Prod.mk_add_mk, add_zero] using ha)

/-- All closed squares containing a point outside the walk have the same winding value. -/
theorem winding_eq_of_mem_closedSquare {u : ℤ × ℤ}
    (c : squareLattice.Walk u u) {z₁ z₂ : ℤ × ℤ} {p : Plane}
    (hp : p ∉ walkCurve c) (h₁ : p ∈ closedSquare z₁) (h₂ : p ∈ closedSquare z₂) :
    winding c z₁ = winding c z₂ := by
  have hm : p ∈ closedSquare (z₂.1, z₁.2) := ⟨h₂.1, h₂.2.1, h₁.2.2⟩
  exact (winding_eq_of_mem_closedSquare_same_snd c hp h₁ hm).trans
    (winding_eq_of_mem_closedSquare_same_fst c hp hm h₂)

theorem isClosed_closedSquare (z : ℤ × ℤ) : IsClosed (closedSquare z) := by
  have h0 : Continuous (fun p : Plane => p.ofLp 0) := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous (fun p : Plane => p.ofLp 1) := PiLp.continuous_apply 2 _ 1
  exact (isClosed_le continuous_const h0).inter
    ((isClosed_le h0 continuous_const).inter
      ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const)))

theorem locallyFinite_closedSquare : LocallyFinite closedSquare := by
  intro p
  let a : ℤ × ℤ := floorSquare p - (2, 2)
  let b : ℤ × ℤ := floorSquare p + (2, 2)
  let U : Set Plane := {q | (a.1 : ℝ) < q.ofLp 0 ∧ q.ofLp 0 < b.1 ∧
    (a.2 : ℝ) < q.ofLp 1 ∧ q.ofLp 1 < b.2}
  have h0 : Continuous (fun q : Plane => q.ofLp 0) := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous (fun q : Plane => q.ofLp 1) := PiLp.continuous_apply 2 _ 1
  have hopen : IsOpen U := (isOpen_lt continuous_const h0).inter
    ((isOpen_lt h0 continuous_const).inter
      ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)))
  have hmem : p ∈ U := by
    have h := mem_closedSquare_floorSquare p
    dsimp [U, a, b]
    push_cast
    exact ⟨by linarith [h.1], by linarith [h.2.1],
      by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
  refine ⟨U, hopen.mem_nhds hmem, (Set.finite_Icc a b).subset ?_⟩
  rintro z ⟨q, hz, hq⟩
  change a.1 < q.ofLp 0 ∧ q.ofLp 0 < b.1 ∧
    a.2 < q.ofLp 1 ∧ q.ofLp 1 < b.2 at hq
  have hza0 : a.1 ≤ z.1 := by
    have : (a.1 : ℝ) < z.1 + 1 := hq.1.trans_le hz.2.1
    have : a.1 < z.1 + 1 := by exact_mod_cast this
    omega
  have hzb0 : z.1 ≤ b.1 := by exact_mod_cast (hz.1.trans_lt hq.2.1).le
  have hza1 : a.2 ≤ z.2 := by
    have : (a.2 : ℝ) < z.2 + 1 := hq.2.2.1.trans_le hz.2.2.2
    have : a.2 < z.2 + 1 := by exact_mod_cast this
    omega
  have hzb1 : z.2 ≤ b.2 := by exact_mod_cast (hz.2.2.1.trans_lt hq.2.2.2).le
  exact ⟨⟨hza0, hza1⟩, hzb0, hzb1⟩

/-- The square-indexed winding function is continuous on the complement of the walk. -/
theorem continuousOn_winding_floorSquare {u : ℤ × ℤ} (c : squareLattice.Walk u u) :
    ContinuousOn (fun p => winding c (floorSquare p)) (walkCurve c)ᶜ := by
  rw [continuousOn_iff_continuous_domRestrict]
  let T : (ℤ × ℤ) → Set {p : Plane // p ∉ walkCurve c} :=
    fun z => Subtype.val ⁻¹' closedSquare z
  have hfin : LocallyFinite T := locallyFinite_closedSquare.preimage_continuous continuous_subtype_val
  apply hfin.continuous
  · ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨floorSquare p, mem_closedSquare_floorSquare p⟩
  · intro z
    exact (isClosed_closedSquare z).preimage continuous_subtype_val
  · intro z
    apply continuousOn_const.congr
    intro p hp
    exact winding_eq_of_mem_closedSquare c p.property
      (mem_closedSquare_floorSquare p) hp

end AhlbergHoffman.A2.PartC
