/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part2.BigeoEventAux

/-!
# Helpers for P2-01: the gain on the arms is at most the cost increase of a path segment
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace AhlbergHoffman.Bigeo.Part2

theorem edgeW_eq (ω : Config) {x y : ℤ × ℤ} (h : grid.Adj x y) : edgeW ω x y = ω ⟨s(x, y), h⟩ := by
  unfold edgeW; rw [dite_eq_left h]

/-- The edge of the `m`-th step of a path. -/
def stepEdge (p : ℤ → ℤ × ℤ) (hadj : ∀ i, grid.Adj (p i) (p (i + 1))) (m : ℤ) : Edge :=
  ⟨s(p m, p (m + 1)), hadj m⟩

theorem stepEdge_injective {p : ℤ → ℤ × ℤ} (hp : Function.Injective p)
    (hadj : ∀ i, grid.Adj (p i) (p (i + 1))) : Function.Injective (stepEdge p hadj) := by
  intro m m' h
  have h' : s(p m, p (m + 1)) = s(p m', p (m' + 1)) := congrArg Subtype.val h
  rw [Sym2.eq_iff] at h'
  rcases h' with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hp h1
  · have := hp h1; have := hp h2; omega

theorem gain_le_segCost_sub {p : ℤ → ℤ × ℤ} (hp : Function.Injective p)
    (hadj : ∀ i, grid.Adj (p i) (p (i + 1))) (X Y : Config) (hle : ∀ e, X e ≤ Y e)
    {i j i₁ i₂ : ℕ} (hj : j ≤ i₂) (hi : i ≤ i₁) :
    ∑ᶠ e ∈ segEdges (upperArm p) i ∪ segEdges (lowerArm p) j, ((Y e : ℝ) - X e) ≤
      (segCost Y p (-(i₂ : ℤ)) (i₁ + i₂) : ℝ) - segCost X p (-(i₂ : ℤ)) (i₁ + i₂) := by
  set N := i₁ + i₂ with hN
  set T : Finset Edge := (Finset.range N).image fun n : ℕ => stepEdge p hadj (-(i₂ : ℤ) + n) with hT
  have hsub : segEdges (upperArm p) i ∪ segEdges (lowerArm p) j ⊆ (T : Set Edge) := by
    rintro e (⟨n, hn, he⟩ | ⟨n, hn, he⟩)
    · refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨n + i₂, Finset.mem_range.2 (by omega), ?_⟩)
      apply Subtype.ext
      rw [he]
      simp only [stepEdge, upperArm_apply]
      congr 2 <;> push_cast <;> ring_nf
    · refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨i₂ - 1 - n, Finset.mem_range.2 (by omega), ?_⟩)
      apply Subtype.ext
      rw [he]
      simp only [stepEdge, lowerArm_apply]
      rw [Sym2.eq_swap]
      have e1 : -(i₂ : ℤ) + ((i₂ - 1 - n : ℕ) : ℤ) = -((n : ℤ) + 1) := by
        omega
      rw [e1]
      congr 2
      · ring
  have hfin : (segEdges (upperArm p) i ∪ segEdges (lowerArm p) j).Finite := (Finset.finite_toSet T).subset hsub
  have hnn : ∀ e, 0 ≤ (Y e : ℝ) - X e := fun e => sub_nonneg.2 (by exact_mod_cast hle e)
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  calc ∑ e ∈ hfin.toFinset, ((Y e : ℝ) - X e) ≤ ∑ e ∈ T, ((Y e : ℝ) - X e) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun e he => Finset.mem_coe.1 (hsub (hfin.mem_toFinset.1 he)))
          (fun e _ _ => hnn e)
    _ = ∑ n ∈ Finset.range N, ((Y (stepEdge p hadj (-(i₂ : ℤ) + n)) : ℝ) -
          X (stepEdge p hadj (-(i₂ : ℤ) + n))) := by
        rw [hT, Finset.sum_image]
        intro a _ b _ hab
        have := stepEdge_injective hp hadj hab
        omega
    _ = _ := by
        unfold segCost
        push_cast
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [edgeW_eq Y (hadj _), edgeW_eq X (hadj _)]
        rfl

end AhlbergHoffman.Bigeo.Part2
