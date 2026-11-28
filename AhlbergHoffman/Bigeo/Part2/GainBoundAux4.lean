/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part2.GainBoundAux
public import AhlbergHoffman.Bigeo.Part2.GainBoundAux2
public import AhlbergHoffman.Bigeo.Part2.GainBoundAux3

/-!
# Helpers for P2-01: rays through an unmodified region, and the box of modified edges
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace AhlbergHoffman.Bigeo.Part2

/-- If `Y = X` on the edges of the ray `g` of `X`, then `Y`-passage times along `g` are at most those of `X`. -/
theorem passageTime_ray_le {X Y : Config} {g : ℕ → ℤ × ℤ} (hg : IsRay X g)
    (hY : ∀ (n : ℕ) (e : Edge), (e : Sym2 (ℤ × ℤ)) = s(g n, g (n + 1)) → Y e = X e) (j : ℕ) :
    passageTime Y (g 0) (g j) ≤ passageTime X (g 0) (g j) := by
  obtain ⟨hadj, hgeo⟩ := hg
  have h1 := hgeo 0 j
  have h2 := Shape.passageTime_le_walkCost Y (raySegment g hadj 0 j)
  have h3 : walkCost Y (raySegment g hadj 0 j) = walkCost X (raySegment g hadj 0 j) := by
    rw [walkCost_raySegment, walkCost_raySegment]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [zero_add, edgeW_eq Y (hadj n), edgeW_eq X (hadj n)]
    rw [hY n ⟨s(g n, g (n + 1)), hadj n⟩ rfl]
  unfold IsGeodesic at h1
  simp only [zero_add] at h1 h2 h3 ⊢
  rw [← h1, ← h3]
  exact h2

theorem finite_boxEdges (k : ℤ × ℤ) (R : ℕ) :
    {e : Edge | ∀ w ∈ (e : Sym2 (ℤ × ℤ)), ‖w - k‖ ≤ (R : ℝ)}.Finite := by
  have hBx : {z : ℤ × ℤ | ‖z - k‖ ≤ (R : ℝ)}.Finite := by
    refine ((Set.finite_Icc (k.1 - R) (k.1 + R)).prod (Set.finite_Icc (k.2 - R) (k.2 + R))).subset ?_
    intro z hz
    simp only [mem_ofPred_eq, Prod.norm_def, max_le_iff, Int.norm_eq_abs] at hz
    obtain ⟨h1, h2⟩ := hz
    simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
    have h1' : |z.1 - k.1| ≤ (R : ℤ) := by exact_mod_cast h1
    have h2' : |z.2 - k.2| ≤ (R : ℤ) := by exact_mod_cast h2
    rw [abs_le] at h1' h2'
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]
  have hS : {s : Sym2 (ℤ × ℤ) | ∀ w ∈ s, ‖w - k‖ ≤ (R : ℝ)}.Finite := by
    refine ((hBx.prod hBx).image fun q => s(q.1, q.2)).subset ?_
    intro s hs
    induction s using Sym2.ind with
    | _ a b =>
      exact ⟨(a, b), ⟨hs a (Sym2.mem_mk_left _ _), hs b (Sym2.mem_mk_right _ _)⟩, rfl⟩
  exact hS.preimage Subtype.val_injective.injOn

end AhlbergHoffman.Bigeo.Part2
