/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.EndOrderAuxTree
public import AhlbergHoffman.A2.PartA.EndOrderAuxInvariance

/-!
# Stabilization of the circular order at last visits

For any positive-radius box beyond all pairwise intersections, attach the three
exterior tails to one clockwise boundary arc. Their rooted circular order reads
the last-visit points and, by invariance under equal tails, is independent of the
chosen box.
-/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartA

open Planar

theorem coalesce_of_coalesce_same_right {f g h : ℕ → ℤ × ℤ}
    (hf : Coalesce f h) (hg : Coalesce g h) : Coalesce f g := by
  obtain ⟨a, b, hf⟩ := hf
  obtain ⟨c, d, hg⟩ := hg
  refine ⟨a + d, c + b, fun n => ?_⟩
  rw [show a + d + n = a + (d + n) by omega, hf,
    show c + b + n = c + (b + n) by omega, hg]
  congr 1
  omega

/-- Three disjoint exterior tails admit a rooted tree whose circular order reads
their last visits to the box. -/
theorem exists_rooted_tree_of_lastVisits {g₁ g₂ g₃ : ℕ → ℤ × ℤ}
    (h₁ : Planar.IsRay squareLattice g₁) (h₂ : Planar.IsRay squareLattice g₂)
    (h₃ : Planar.IsRay squareLattice g₃) {n k₁ k₂ k₃ : ℕ} (hn : 0 < n)
    (hk₁ : IsLastVisit g₁ n k₁) (hk₂ : IsLastVisit g₂ n k₂) (hk₃ : IsLastVisit g₃ n k₃)
    (h₁₂ : ∀ i j, k₁ ≤ i → k₂ ≤ j → g₁ i ≠ g₂ j)
    (h₂₃ : ∀ i j, k₂ ≤ i → k₃ ≤ j → g₂ i ≠ g₃ j)
    (h₁₃ : ∀ i j, k₁ ≤ i → k₃ ≤ j → g₁ i ≠ g₃ j) :
    ∃ f₁ f₂ f₃ : ℕ → ℤ × ℤ,
      Planar.IsRay squareLattice f₁ ∧ Planar.IsRay squareLattice f₂ ∧ Planar.IsRay squareLattice f₃ ∧
      f₂ 0 = f₁ 0 ∧ f₃ 0 = f₁ 0 ∧ TreeLike f₁ f₂ ∧ TreeLike f₂ f₃ ∧ TreeLike f₁ f₃ ∧
      f₁ ≠ f₂ ∧ f₂ ≠ f₃ ∧ f₁ ≠ f₃ ∧ Coalesce f₁ g₁ ∧ Coalesce f₂ g₂ ∧ Coalesce f₃ g₃ ∧
      (TreeSBtw f₁ f₂ f₃ ↔
        sbtw (latticeAngle (g₁ k₁)) (latticeAngle (g₂ k₂)) (latticeAngle (g₃ k₃))) := by
  have hr : (0 : ℤ) < n := by omega
  have hb₁ := boundary_iff_max_abs_eq.mpr (hk₁.max_abs_eq h₁.adj)
  have hb₂ := boundary_iff_max_abs_eq.mpr (hk₂.max_abs_eq h₂.adj)
  have hb₃ := boundary_iff_max_abs_eq.mpr (hk₃.max_abs_eq h₃.adj)
  obtain ⟨s, L, M, hL, hM, hne, hLr, hMr, hp₁, hp₂, hp₃⟩ :=
    exists_boundary_positions hr hb₁ hb₂ hb₃ (h₁₂ _ _ le_rfl le_rfl)
      (h₂₃ _ _ le_rfl le_rfl) (h₁₃ _ _ le_rfl le_rfl)
  have hp₁' : sqPt (n : ℤ) (s + (0 : ℕ)) = g₁ k₁ := by
    simpa only [Nat.cast_zero, add_zero] using hp₁
  have out₁ : ∀ t, 0 < t → ¬ InClosedBox (n : ℤ) (g₁ (k₁ + t)) := by
    intro t ht
    rw [inClosedBox_iff_max_abs_le]
    exact not_le.mpr (hk₁.2 _ (by omega))
  have out₂ : ∀ t, 0 < t → ¬ InClosedBox (n : ℤ) (g₂ (k₂ + t)) := by
    intro t ht
    rw [inClosedBox_iff_max_abs_le]
    exact not_le.mpr (hk₂.2 _ (by omega))
  have out₃ : ∀ t, 0 < t → ¬ InClosedBox (n : ℤ) (g₃ (k₃ + t)) := by
    intro t ht
    rw [inClosedBox_iff_max_abs_le]
    exact not_le.mpr (hk₃.2 _ (by omega))
  have hn₂₃ : boundaryRay n s L g₂ k₂ ≠ boundaryRay n s M g₃ k₃ := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact boundaryRay_ne_of_lt hr h hp₂ (out₂ 1 (by omega))
    · exact (boundaryRay_ne_of_lt hr h hp₃ (out₃ 1 (by omega))).symm
  refine ⟨boundaryRay n s 0 g₁ k₁, boundaryRay n s L g₂ k₂, boundaryRay n s M g₃ k₃,
    isRay_boundaryRay hr (by omega) h₁ hp₁' out₁,
    isRay_boundaryRay hr hLr h₂ hp₂ out₂, isRay_boundaryRay hr hMr h₃ hp₃ out₃,
    ?_, ?_, treeLike_boundaryRay hr (by omega) hLr out₁ out₂ h₁₂,
    treeLike_boundaryRay hr hLr hMr out₂ out₃ h₂₃,
    treeLike_boundaryRay hr (by omega) hMr out₁ out₃ h₁₃,
    boundaryRay_ne_of_lt hr hL hp₁' (out₁ 1 (by omega)), hn₂₃,
    boundaryRay_ne_of_lt hr hM hp₁' (out₁ 1 (by omega)),
    ⟨0, k₁, boundaryRay_tail hp₁'⟩, ⟨L, k₂, boundaryRay_tail hp₂⟩,
    ⟨M, k₃, boundaryRay_tail hp₃⟩,
    treeSBtw_boundaryRay_iff hr hL hM hne hLr hMr hp₁ hp₂ hp₃
      (h₁.adj k₁) (h₂.adj k₂) (h₃.adj k₃)
      (out₁ 1 (by omega)) (out₂ 1 (by omega)) (out₃ 1 (by omega))⟩
  · rw [boundaryRay_zero, boundaryRay_zero]
  · rw [boundaryRay_zero, boundaryRay_zero]

/-- The planar stabilization statement: last-visit order agrees on any two boxes
whose exterior tails are pairwise disjoint. -/
theorem lastVisit_order_stable {g₁ g₂ g₃ : ℕ → ℤ × ℤ}
    (h₁ : Planar.IsRay squareLattice g₁) (h₂ : Planar.IsRay squareLattice g₂)
    (h₃ : Planar.IsRay squareLattice g₃) {n m k₁ k₂ k₃ l₁ l₂ l₃ : ℕ}
    (hn : 0 < n) (hm : 0 < m)
    (hk₁ : IsLastVisit g₁ n k₁) (hk₂ : IsLastVisit g₂ n k₂) (hk₃ : IsLastVisit g₃ n k₃)
    (hl₁ : IsLastVisit g₁ m l₁) (hl₂ : IsLastVisit g₂ m l₂) (hl₃ : IsLastVisit g₃ m l₃)
    (hk₁₂ : ∀ i j, k₁ ≤ i → k₂ ≤ j → g₁ i ≠ g₂ j)
    (hk₂₃ : ∀ i j, k₂ ≤ i → k₃ ≤ j → g₂ i ≠ g₃ j)
    (hk₁₃ : ∀ i j, k₁ ≤ i → k₃ ≤ j → g₁ i ≠ g₃ j)
    (hl₁₂ : ∀ i j, l₁ ≤ i → l₂ ≤ j → g₁ i ≠ g₂ j)
    (hl₂₃ : ∀ i j, l₂ ≤ i → l₃ ≤ j → g₂ i ≠ g₃ j)
    (hl₁₃ : ∀ i j, l₁ ≤ i → l₃ ≤ j → g₁ i ≠ g₃ j) :
    sbtw (latticeAngle (g₁ k₁)) (latticeAngle (g₂ k₂)) (latticeAngle (g₃ k₃)) ↔
      sbtw (latticeAngle (g₁ l₁)) (latticeAngle (g₂ l₂)) (latticeAngle (g₃ l₃)) := by
  obtain ⟨f₁, f₂, f₃, hf₁, hf₂, hf₃, hf₂₀, hf₃₀, hf₁₂, hf₂₃, hf₁₃,
    hnf₁₂, hnf₂₃, hnf₁₃, hcf₁, hcf₂, hcf₃, horderf⟩ :=
    exists_rooted_tree_of_lastVisits h₁ h₂ h₃ hn hk₁ hk₂ hk₃ hk₁₂ hk₂₃ hk₁₃
  obtain ⟨h₁', h₂', h₃', hh₁, hh₂, hh₃, hh₂₀, hh₃₀, hh₁₂, hh₂₃, hh₁₃,
    hnh₁₂, hnh₂₃, hnh₁₃, hch₁, hch₂, hch₃, horderh⟩ :=
    exists_rooted_tree_of_lastVisits h₁ h₂ h₃ hm hl₁ hl₂ hl₃ hl₁₂ hl₂₃ hl₁₃
  exact horderf.symm.trans ((treeSBtw_congr_equal_tails hf₁ hf₂ hf₃ hh₁ hh₂ hh₃
    hf₂₀ hf₃₀ hh₂₀ hh₃₀ hf₁₂ hf₂₃ hf₁₃ hh₁₂ hh₂₃ hh₁₃
    hnf₁₂ hnf₂₃ hnf₁₃ hnh₁₂ hnh₂₃ hnh₁₃
    (coalesce_of_coalesce_same_right hcf₁ hch₁)
    (coalesce_of_coalesce_same_right hcf₂ hch₂)
    (coalesce_of_coalesce_same_right hcf₃ hch₃)).trans horderh)

end AhlbergHoffman.A2.PartA
