/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Order
public import AhlbergHoffman.A2.PartA.CyclicOrderAuxPlanar

/-!
# Translation of the end order at different roots

Attach three disjoint exterior tails to a finite rooted tree. The tree's
circular order is invariant under translation of its ray codes. Coalescence
then transfers that order back to the original rays at their actual roots.
-/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartB.CornerFlux

open Planar

private theorem planar_isRay_add {g : Ray} (hg : Planar.IsRay squareLattice g)
    (z : Vertex) : Planar.IsRay squareLattice (fun k => g k + z) :=
  ⟨fun k => squareLattice_adj_add_iff.mpr (hg.adj k),
    fun _ _ h => hg.injective (add_right_cancel h)⟩

private theorem treeLike_add {g h : Ray} (ht : TreeLike g h) (z : Vertex) :
    TreeLike (fun k => g k + z) (fun k => h k + z) := by
  intro i j he
  obtain ⟨hij, hpre⟩ := ht i j (add_right_cancel he)
  exact ⟨hij, fun k hk => congrArg (fun v => v + z) (hpre k hk)⟩

private theorem coalesce_add {g h : Ray} (hc : Coalesce g h) (z : Vertex) :
    Coalesce (fun k => g k + z) (fun k => h k + z) := by
  obtain ⟨i, j, ht⟩ := hc
  exact ⟨i, j, fun k => congrArg (fun v => v + z) (ht k)⟩

private theorem finite_inter_add {g h : Ray} (hf : (range g ∩ range h).Finite) (z : Vertex) :
    (range (fun k => g k + z) ∩ range (fun k => h k + z)).Finite := by
  apply (hf.image (fun v => v + z)).subset
  rintro _ ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
  exact ⟨g i, ⟨⟨i, rfl⟩, ⟨j, add_right_cancel hj⟩⟩, rfl⟩

/-- Translation preserves the circular order of proper rays with finite
pairwise intersections, with no common-root premise. -/
theorem endsCCW_add_of_finite_intersections {g₁ g₂ g₃ : Ray}
    (h₁ : Planar.IsRay squareLattice g₁) (h₂ : Planar.IsRay squareLattice g₂)
    (h₃ : Planar.IsRay squareLattice g₃)
    (h₁₂ : (range g₁ ∩ range g₂).Finite) (h₂₃ : (range g₂ ∩ range g₃).Finite)
    (h₁₃ : (range g₁ ∩ range g₃).Finite) (z : Vertex) (ho : EndsCCW g₁ g₂ g₃) :
    EndsCCW (fun k => g₁ k + z) (fun k => g₂ k + z) (fun k => g₃ k + z) := by
  obtain ⟨B, hB⟩ := PartA.exists_box_bound_of_finite ((h₁₂.union h₂₃).union h₁₃)
  obtain ⟨n, hn, horder⟩ := ((eventually_ge_atTop (B + 1)).and ho).exists
  obtain ⟨k₁, k₂, k₃, hk₁, hk₂, hk₃, hθ⟩ := horder
  have hnpos : 0 < n := by omega
  have hBn : B ≤ n := by omega
  have hd₁₂ := PartA.disjoint_tails_of_box_containing_intersection (l := k₂) h₁
    (fun v hv => hB v (Or.inl (Or.inl hv))) hBn hk₁
  have hd₂₃ := PartA.disjoint_tails_of_box_containing_intersection (l := k₃) h₂
    (fun v hv => hB v (Or.inl (Or.inr hv))) hBn hk₂
  have hd₁₃ := PartA.disjoint_tails_of_box_containing_intersection (l := k₃) h₁
    (fun v hv => hB v (Or.inr hv)) hBn hk₁
  obtain ⟨f₁, f₂, f₃, hf₁, hf₂, hf₃, h₂₀, h₃₀, ht₁₂, ht₂₃, ht₁₃,
    hne₁₂, hne₂₃, hne₁₃, hc₁, hc₂, hc₃, htree⟩ :=
    PartA.exists_rooted_tree_of_lastVisits h₁ h₂ h₃ hnpos hk₁ hk₂ hk₃ hd₁₂ hd₂₃ hd₁₃
  have htf : TreeSBtw f₁ f₂ f₃ := htree.mpr
    ((PartA.argCCW_iff_sbtw_latticeAngle (hk₁.ne_zero h₁.adj hnpos)
      (hk₂.ne_zero h₂.adj hnpos) (hk₃.ne_zero h₃.adj hnpos)).mp hθ)
  have htfz : TreeSBtw (fun k => f₁ k + z) (fun k => f₂ k + z) (fun k => f₃ k + z) := by
    simpa only [TreeSBtw, rayCode_add] using htf
  have hne {a b : Ray} (h : a ≠ b) : (fun k => a k + z) ≠ (fun k => b k + z) := by
    intro he
    exact h (funext fun k => add_right_cancel (congrFun he k))
  have hfz := (PartA.endsCCW_iff_treeSBtw (planar_isRay_add hf₁ z)
    (planar_isRay_add hf₂ z) (planar_isRay_add hf₃ z)
    (congrArg (fun v => v + z) h₂₀) (congrArg (fun v => v + z) h₃₀)
    (treeLike_add ht₁₂ z) (treeLike_add ht₂₃ z) (treeLike_add ht₁₃ z)
    (hne hne₁₃) (hne hne₁₂) (hne hne₂₃)).mpr htfz
  exact PartA.endsCCW_of_coalesce (planar_isRay_add hf₁ z) (planar_isRay_add hf₂ z)
    (planar_isRay_add hf₃ z) (planar_isRay_add h₁ z) (planar_isRay_add h₂ z)
    (planar_isRay_add h₃ z) (coalesce_add hc₁ z) (coalesce_add hc₂ z)
    (coalesce_add hc₃ z) hfz

/-- The preceding translation statement is an equivalence. -/
theorem endsCCW_add_iff_of_finite_intersections {g₁ g₂ g₃ : Ray}
    (h₁ : Planar.IsRay squareLattice g₁) (h₂ : Planar.IsRay squareLattice g₂)
    (h₃ : Planar.IsRay squareLattice g₃)
    (h₁₂ : (range g₁ ∩ range g₂).Finite) (h₂₃ : (range g₂ ∩ range g₃).Finite)
    (h₁₃ : (range g₁ ∩ range g₃).Finite) (z : Vertex) :
    EndsCCW (fun k => g₁ k + z) (fun k => g₂ k + z) (fun k => g₃ k + z) ↔
      EndsCCW g₁ g₂ g₃ := by
  constructor
  · intro h
    simpa only [add_neg_cancel_right] using endsCCW_add_of_finite_intersections
      (planar_isRay_add h₁ z) (planar_isRay_add h₂ z) (planar_isRay_add h₃ z)
      (finite_inter_add h₁₂ z) (finite_inter_add h₂₃ z) (finite_inter_add h₁₃ z) (-z) h
  · exact endsCCW_add_of_finite_intersections h₁ h₂ h₃ h₁₂ h₂₃ h₁₃ z

end AhlbergHoffman.A2.PartB.CornerFlux
