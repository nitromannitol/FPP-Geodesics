/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL2.Routing

/-!
# Boundary passage times between consecutive sites are finite

For an axial or diagonal normal, `p_l` and `p_{l+1}` are joined by a walk of at most two edges inside the half-plane,
so `W_l = T_H(p_l, p_{l+1}) < ∞` for every configuration.
-/

@[expose] public section

open Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartD

theorem defl2_site_adj {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n) (t : ℤ × ℤ) (l : ℤ) :
    grid.Adj (bdrySite n t l) (bdrySite n t (l + 1)) ∨
      ∃ v : ℤ × ℤ, grid.Adj (bdrySite n t l) (bdrySite n t l + v) ∧
        grid.Adj (bdrySite n t l + v) (bdrySite n t (l + 1)) ∧
        bdrySite n t l + v ∈ fwdHalfPlane n t := by
  obtain ⟨hne, ha, hb⟩ := hn
  obtain ⟨a, b⟩ := n
  have ha' : a = -1 ∨ a = 0 ∨ a = 1 := by simp only [abs_le] at ha; omega
  have hb' : b = -1 ∨ b = 0 ∨ b = 1 := by simp only [abs_le] at hb; omega
  have hadj : ∀ x y : ℤ × ℤ, Shape.IsStep x y → grid.Adj x y := fun x y h => Shape.grid_adj_iff.2 h
  rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
  · right
    refine ⟨(0, -1), hadj _ _ ?_, hadj _ _ ?_, ?_⟩ <;>
      simp [Shape.IsStep, bdrySite, tangent, fwdHalfPlane, mem_halfPlane] <;> omega
  · left
    refine hadj _ _ ?_
    simp [Shape.IsStep, bdrySite, tangent]
  · right
    refine ⟨(0, -1), hadj _ _ ?_, hadj _ _ ?_, ?_⟩ <;>
      simp [Shape.IsStep, bdrySite, tangent, fwdHalfPlane, mem_halfPlane] <;> omega
  · left
    refine hadj _ _ ?_
    simp [Shape.IsStep, bdrySite, tangent]
  · exact absurd rfl hne
  · left
    refine hadj _ _ ?_
    simp [Shape.IsStep, bdrySite, tangent]
  · right
    refine ⟨(0, 1), hadj _ _ ?_, hadj _ _ ?_, ?_⟩ <;>
      simp [Shape.IsStep, bdrySite, tangent, fwdHalfPlane, mem_halfPlane] <;> omega
  · left
    refine hadj _ _ ?_
    simp [Shape.IsStep, bdrySite, tangent]
  · right
    refine ⟨(0, 1), hadj _ _ ?_, hadj _ _ ?_, ?_⟩ <;>
      simp [Shape.IsStep, bdrySite, tangent, fwdHalfPlane, mem_halfPlane] <;> omega

theorem defl2_site_walk {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n) (t : ℤ × ℤ) (l : ℤ) :
    ∃ w : grid.Walk (bdrySite n t l) (bdrySite n t (l + 1)),
      ∀ z ∈ w.support, z ∈ fwdHalfPlane n t := by
  rcases defl2_site_adj hn t l with h | ⟨v, h1, h2, hm⟩
  · refine ⟨SimpleGraph.Walk.cons h SimpleGraph.Walk.nil, fun z hz => ?_⟩
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> exact defl2_bdrySite_mem _ _ _
  · refine ⟨SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil), fun z hz => ?_⟩
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact defl2_bdrySite_mem _ _ _
    · exact hm
    · exact defl2_bdrySite_mem _ _ _

theorem defl2_siteTime_lt_top (ω : Config) {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n) (t : ℤ × ℤ) (l : ℤ) :
    siteTime ω n t l < ⊤ := by
  obtain ⟨w, hw⟩ := defl2_site_walk hn t l
  exact lt_of_le_of_lt (passageTimeIn_le_walkCost w hw) (by simp)

end AhlbergHoffman.A2.PartD
