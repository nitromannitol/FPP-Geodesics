/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.Shape.Basic
public import AhlbergHoffman.A2.Shape.MomentsAux
public import AhlbergHoffman.Infra.Shape.Cylinder

/-!
# Boundary sites: the pathwise bound `W_j ≤` the cost of at most two edges

For an axial or diagonal normal, the site time `W_j = T_H(p_j, p_{j+1})` is bounded by the weights of one
edge (axial) or two edges through the vertex `p_j + (-n₂, 0)` (diagonal), and this bound is the translate
by `j τ` of the bound at `j = 0`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

open scoped Classical in
/-- The edge `{a, b}` when `a, b` are adjacent (a default edge otherwise). -/
noncomputable def edgeAt (a b : ℤ × ℤ) : Edge :=
  if h : grid.Adj a b then ⟨s(a, b), h⟩ else hEdge 0

/-- The intermediate vertex of the two-edge route between consecutive staircase peaks. -/
def midSite (n t : ℤ × ℤ) (j : ℤ) : ℤ × ℤ := bdrySite n t j + (-n.2, 0)

/-- The weights of the (one or two) edges of the route from `p_j` to `p_{j+1}`. -/
noncomputable def siteBound (ω : Config) (n t : ℤ × ℤ) (j : ℤ) : ℝ :=
  if n.1 ≠ 0 ∧ n.2 ≠ 0 then
    (ω (edgeAt (bdrySite n t j) (midSite n t j)) : ℝ) +
      ω (edgeAt (midSite n t j) (bdrySite n t (j + 1)))
  else (ω (edgeAt (bdrySite n t j) (bdrySite n t (j + 1))) : ℝ)

theorem edgeAt_add {a b : ℤ × ℤ} (h : grid.Adj a b) (z : ℤ × ℤ) :
    edgeAt (a + z) (b + z) = edgeTranslate z (edgeAt a b) := by
  have h' : grid.Adj (a + z) (b + z) := (gridTranslate z).map_adj_iff.2 h
  apply Subtype.ext
  simp [edgeAt, h, h', edgeTranslate, gridTranslate]

theorem bdrySite_add (n t : ℤ × ℤ) (j : ℤ) :
    bdrySite n t j = bdrySite n t 0 + j • tangent n := by
  refine Prod.ext ?_ ?_ <;> simp [bdrySite]

theorem bdrySite_succ_add (n t : ℤ × ℤ) (j : ℤ) :
    bdrySite n t (j + 1) = bdrySite n t 1 + j • tangent n := by
  refine Prod.ext ?_ ?_ <;> simp [bdrySite] <;> ring

theorem midSite_add (n t : ℤ × ℤ) (j : ℤ) :
    midSite n t j = midSite n t 0 + j • tangent n := by
  simp only [midSite]
  rw [bdrySite_add n t j]
  abel

private theorem defl1_cases {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n) :
    ∃ a b : ℤ, n = (a, b) ∧ (a = -1 ∨ a = 0 ∨ a = 1) ∧ (b = -1 ∨ b = 0 ∨ b = 1) ∧ (a ≠ 0 ∨ b ≠ 0) := by
  obtain ⟨h0, h1, h2⟩ := hn
  obtain ⟨a, b⟩ := n
  refine ⟨a, b, rfl, ?_, ?_, ?_⟩
  · simp only [abs_le] at h1; omega
  · simp only [abs_le] at h2; omega
  · by_contra h
    push Not at h
    exact h0 (by simp [h.1, h.2])

theorem bdry_adj_axial {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n) (hax : ¬ (n.1 ≠ 0 ∧ n.2 ≠ 0))
    (t : ℤ × ℤ) (j : ℤ) : grid.Adj (bdrySite n t j) (bdrySite n t (j + 1)) := by
  obtain ⟨a, b, rfl, ha, hb, hab⟩ := defl1_cases hn
  simp only [ne_eq, not_and, not_not] at hax
  simp only [bdrySite, tangent, grid, SimpleGraph.fromRel_adj]
  simp only [ne_eq] at *
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all [Prod.ext_iff] <;> omega

theorem bdry_adj_diag {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n) (hd : n.1 ≠ 0 ∧ n.2 ≠ 0)
    (t : ℤ × ℤ) (j : ℤ) :
    grid.Adj (bdrySite n t j) (midSite n t j) ∧ grid.Adj (midSite n t j) (bdrySite n t (j + 1)) := by
  obtain ⟨a, b, rfl, ha, hb, hab⟩ := defl1_cases hn
  simp only [bdrySite, midSite, tangent, grid, SimpleGraph.fromRel_adj]
  simp only [ne_eq] at hd
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all [Prod.ext_iff] <;> omega

theorem bdry_mem_axial {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n) (t : ℤ × ℤ) (j : ℤ) :
    bdrySite n t j ∈ fwdHalfPlane n t := by
  obtain ⟨a, b, rfl, ha, hb, hab⟩ := defl1_cases hn
  simp only [fwdHalfPlane, halfPlane, bdrySite, tangent, Set.mem_ofPred_eq]
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all <;> nlinarith

theorem mid_mem {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n) (t : ℤ × ℤ) (j : ℤ) :
    midSite n t j ∈ fwdHalfPlane n t := by
  obtain ⟨a, b, rfl, ha, hb, hab⟩ := defl1_cases hn
  simp only [fwdHalfPlane, halfPlane, midSite, bdrySite, tangent, Set.mem_ofPred_eq]
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all <;> nlinarith

theorem edgeAt_eq {a b : ℤ × ℤ} (h : grid.Adj a b) : edgeAt a b = ⟨s(a, b), h⟩ := by
  simp [edgeAt, h]

/-- `W_j ≤` the weights of the (one or two) edges of the route. -/
theorem siteTime_le_siteBound (ω : Config) {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n) (t : ℤ × ℤ) (j : ℤ) :
    siteTime ω n t j ≤ ENNReal.ofReal (siteBound ω n t j) := by
  unfold siteTime siteBound
  by_cases hd : n.1 ≠ 0 ∧ n.2 ≠ 0
  · obtain ⟨h1, h2⟩ := bdry_adj_diag hn hd t j
    rw [ite_eq_left hd]
    refine (passageTimeIn_le_walkCost (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
      SimpleGraph.Walk.nil)) ?_).trans ?_
    · intro z hz
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact bdry_mem_axial hn t j
      · exact mid_mem hn t j
      · exact bdry_mem_axial hn t (j + 1)
    · rw [Shape.walkCost_cons, Shape.walkCost_cons, Shape.walkCost_nil, add_zero, edgeAt_eq h1,
        edgeAt_eq h2, ENNReal.ofReal_add (by positivity) (by positivity)]
      simp [ENNReal.ofReal_coe_nnreal]
  · have h1 := bdry_adj_axial hn hd t j
    rw [ite_eq_right hd]
    refine (passageTimeIn_le_walkCost (SimpleGraph.Walk.cons h1 SimpleGraph.Walk.nil) ?_).trans ?_
    · intro z hz
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact bdry_mem_axial hn t j
      · exact bdry_mem_axial hn t (j + 1)
    · rw [Shape.walkCost_cons, Shape.walkCost_nil, add_zero, edgeAt_eq h1]
      simp [ENNReal.ofReal_coe_nnreal]

/-- The route bound at `j` is the bound at `0` for the environment translated by `j τ`. -/
theorem siteBound_eq_shift (ω : Config) {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n) (t : ℤ × ℤ) (j : ℤ) :
    siteBound ω n t j = siteBound (latticeShift (j • tangent n) ω) n t 0 := by
  unfold siteBound
  by_cases hd : n.1 ≠ 0 ∧ n.2 ≠ 0
  · obtain ⟨h1, h2⟩ := bdry_adj_diag hn hd t 0
    simp only [ite_eq_left hd]
    have e1 : edgeAt (bdrySite n t j) (midSite n t j) =
        edgeTranslate (j • tangent n) (edgeAt (bdrySite n t 0) (midSite n t 0)) := by
      rw [← edgeAt_add h1, ← bdrySite_add, ← midSite_add]
    have e2 : edgeAt (midSite n t j) (bdrySite n t (j + 1)) =
        edgeTranslate (j • tangent n) (edgeAt (midSite n t 0) (bdrySite n t (0 + 1))) := by
      rw [← edgeAt_add (by simpa using h2), ← midSite_add, zero_add, ← bdrySite_succ_add]
    rw [e1, e2]
    rfl
  · have h1 := bdry_adj_axial hn hd t 0
    simp only [ite_eq_right hd]
    have e1 : edgeAt (bdrySite n t j) (bdrySite n t (j + 1)) =
        edgeTranslate (j • tangent n) (edgeAt (bdrySite n t 0) (bdrySite n t (0 + 1))) := by
      rw [zero_add, ← edgeAt_add (by simpa using h1), ← bdrySite_add, ← bdrySite_succ_add]
    rw [e1]
    rfl

end AhlbergHoffman.A2.PartD
