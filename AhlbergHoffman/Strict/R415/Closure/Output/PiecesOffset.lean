/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Output.ChainLocality
import Mathlib.Tactic

/-! # Pieces agreeing on a window up to a renumbering of the spare road

The definition `PiecesAgreeOffsetOn`, and the offset versions of the locality of forward
portions, merged replacement walks and block paths (`walkShift_forwardPortion_offset`,
`walkShift_replacementWalk_offset`, `walkShift_blockPath_offset`), used for the equality of the
window records.

**Why.** Occurrence numbers of a road count from its origin. Two worlds that agree near a window
but differ along the spare road far away number its occurrences near the window differently,
although the walks and costs there are the same and window records (`roadRecord`) are relative.
A comparison of the spare road and the transition occurrences at the SAME numbers would make the
piece agreement `localPiecesAgree` false. Here the comparison allows a
common renumbering `q ↦ q + d`, as `Output.PiecesShift` does for covariance.
-/

@[expose] public noncomputable section

open Set SimpleGraph

namespace AhlbergHoffman.Strict.R415.Closure.Output

open Integrator Deterministic.Slots Deterministic.Replacement Recipes.Primary Recipes.Output

/-- The pieces `S` and `S'` agree on the slot window `[s₀, s₁]` up to the renumbering `q ↦ q + d`
of the spare road: the spare roads agree on `[q₀, q₁]` after the shift, and every transition
occurrence of the window lies in `[q₀, q₁]` and is shifted by `d`. -/
structure PiecesAgreeOffsetOn {Um Up Um' Up' : ℤ → Prop} {T : ℤ} (S : ReplacementPieces Um Up T)
    (S' : ReplacementPieces Um' Up' T) (s₀ s₁ q₀ q₁ d : ℤ) : Prop where
  Um_iff : ∀ j ∈ Icc s₀ s₁, Um' j ↔ Um j
  Up_iff : ∀ j ∈ Icc s₀ s₁, Up' j ↔ Up j
  vertex : ∀ j ∈ Icc s₀ s₁, S.vertex j = S'.vertex j
  primary : ∀ j ∈ Icc s₀ s₁, WalkShift (S.primary j) (S'.primary j) 0
  spare : ∀ q ∈ Icc q₀ q₁, S.spare.1.1 q = S'.spare.1.1 (q + d)
  incoming : ∀ j ∈ Icc s₀ s₁, ∀ (h : Um j) (h' : Um' j),
    (S'.incoming j h').occurrence = (S.incoming j h).occurrence + d ∧
      (S.incoming j h).occurrence ∈ Icc q₀ q₁ ∧
      WalkShift (S.incoming j h).path (S'.incoming j h').path 0
  outgoing : ∀ j ∈ Icc s₀ s₁, ∀ (h : Up j) (h' : Up' j),
    (S'.outgoing j h').occurrence = (S.outgoing j h).occurrence + d ∧
      (S.outgoing j h).occurrence ∈ Icc q₀ q₁ ∧
      WalkShift (S.outgoing j h).suffix (S'.outgoing j h').suffix 0

/-- Forward portions of two roads agreeing on an occurrence window after the renumbering
`q ↦ q + d` agree. -/
theorem walkShift_forwardPortion_offset (R R' : ParametrizedWalk) {q₀ q₁ a b a' b' d : ℤ}
    (hv : ∀ q ∈ Icc q₀ q₁, R.1.1 q = R'.1.1 (q + d)) (ha : a' = a + d) (hb : b' = b + d)
    (ha₀ : q₀ ≤ a) (hb₁ : b ≤ q₁) (hab : a ≤ b) (hab' : a' ≤ b') :
    WalkShift (Deterministic.Replacement.forwardPortion R a b hab)
      (Deterministic.Replacement.forwardPortion R' a' b' hab') 0 := by
  subst ha hb
  have hlen : (b + d - (a + d)).toNat = (b - a).toNat := by
    rw [show b + d - (a + d) = b - a by ring]
  refine ⟨by rw [Deterministic.Replacement.forwardPortion_length,
    Deterministic.Replacement.forwardPortion_length, hlen], fun k => ?_⟩
  rw [add_zero]
  by_cases hk : k ≤ (b - a).toNat
  · rw [Deterministic.Replacement.forwardPortion_getVert _ _ _ _ k hk,
      Deterministic.Replacement.forwardPortion_getVert _ _ _ _ k (hlen ▸ hk),
      show a + d + (k : ℤ) = (a + k) + d by ring]
    exact hv _ ⟨by omega, by omega⟩
  · have hk' : (b - a).toNat < k := not_le.mp hk
    rw [Walk.getVert_of_length_le _
        (by rw [Deterministic.Replacement.forwardPortion_length]; exact hk'.le),
      Walk.getVert_of_length_le _
        (by rw [Deterministic.Replacement.forwardPortion_length, hlen]; exact hk'.le)]
    exact hv _ ⟨by omega, hb₁⟩

/-- Merged replacements of agreeing transitions on spare roads agreeing after a renumbering
agree. -/
theorem walkShift_replacementWalk_offset {S S' : ParametrizedWalk} {x y x' y' : ℤ × ℤ}
    {u v u' v' : ℝ} (A : SpareArrival S x u) (D : SpareDeparture S v y) (huv : u ≤ v)
    (A' : SpareArrival S' x' u') (D' : SpareDeparture S' v' y') (huv' : u' ≤ v') {q₀ q₁ d : ℤ}
    (hv : ∀ q ∈ Icc q₀ q₁, S.1.1 q = S'.1.1 (q + d))
    (hA : A'.occurrence = A.occurrence + d ∧ A.occurrence ∈ Icc q₀ q₁ ∧
      WalkShift A.path A'.path 0)
    (hD : D'.occurrence = D.occurrence + d ∧ D.occurrence ∈ Icc q₀ q₁ ∧
      WalkShift D.suffix D'.suffix 0) :
    WalkShift (replacementWalk A D huv) (replacementWalk A' D' huv') 0 := by
  unfold replacementWalk
  exact (hA.2.2.append (walkShift_forwardPortion_offset S S' hv hA.1 hD.1 hA.2.1.1 hD.2.1.2
    _ _)).append hD.2.2

section Pieces

variable {F Um Up F' Um' Up' : ℤ → Prop} {G L B T : ℤ}

/-- **Block paths of pieces agreeing up to a renumbering agree** at every slot at distance at
least `L + B + G` from the ends of the window. -/
theorem walkShift_blockPath_offset (S : ReplacementPieces Um Up T)
    (S' : ReplacementPieces Um' Up' T) {s₀ s₁ q₀ q₁ d : ℤ}
    (hS : PiecesAgreeOffsetOn S S' s₀ s₁ q₀ q₁ d)
    (hF : ∀ j ∈ Icc s₀ s₁, F' j ↔ F j) (hG : 2 * B ≤ G) (hT : 1 ≤ T) (hBT : T < B)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (j : ℤ) (hj : s₀ + (L + B + G) ≤ j ∧ j + (L + B + G) ≤ s₁) :
    WalkShift (S.blockPath (F := F) (L := L) hG hT hBT j)
      (S'.blockPath (F := F') (L := L) hG hT hBT j) 0 := by
  have hFj : ∀ k ∈ Icc (j - (L + B + G)) (j + (L + B + G)), F k ↔ F' k := fun k hk =>
    (hF k ⟨by have := hk.1; omega, by have := hk.2; omega⟩).symm
  have hUmj : ∀ k ∈ Icc (j - (L + 2 * B)) (j + (L + 2 * B)), Um k ↔ Um' k := fun k hk =>
    (hS.Um_iff k ⟨by have := hk.1; omega, by have := hk.2; omega⟩).symm
  have hUpj : ∀ k ∈ Icc (j - (L + 2 * B)) (j + (L + 2 * B)), Up k ↔ Up' k := fun k hk =>
    (hS.Up_iff k ⟨by have := hk.1; omega, by have := hk.2; omega⟩).symm
  have hcov : Covered F Um Up G L B j ↔ Covered F' Um' Up' G L B j :=
    covered_congr_of_local (by omega) hB hFj hUmj hUpj
  by_cases hc : Covered F Um Up G L B j
  · obtain ⟨a, b, hab, hi⟩ := (covered_iff_exists_accepted F Um Up G L B j).mp hc
    obtain ⟨a', b', hab', hi'⟩ :=
      (covered_iff_exists_accepted F' Um' Up' G L B j).mp (hcov.mp hc)
    have hblk : replacementBlock F Um Up G L B j = replacementBlock F' Um' Up' G L B j :=
      replacementBlock_congr_of_local hG hB hFj hUmj hUpj
    rw [replacementBlock_accepted hG hab hi, replacementBlock_accepted hG hab' hi'] at hblk
    have haa : a = a' := by
      have := congrArg Prod.fst hblk
      simp only at this
      omega
    have hbb : b = b' := by
      have := congrArg Prod.snd hblk
      simp only at this
      omega
    subst haa hbb
    have hab₁ := hab.1.1
    have hab₂ := hab.1.2.1
    have hiv : a - B ≤ j ∧ j ≤ b + B := hi
    have hrep : WalkShift (S.replacement hT hBT a b hab) (S'.replacement hT hBT a b hab') 0 := by
      unfold ReplacementPieces.replacement
      rw [WalkShift.copy_left, WalkShift.copy_right]
      exact walkShift_replacementWalk_offset _ _ _ _ _ _ hS.spare
        (hS.incoming _ ⟨by omega, by omega⟩ _ _) (hS.outgoing _ ⟨by omega, by omega⟩ _ _)
    exact (((blockPath_walkShift_replacement S hG hT hBT hab hi).trans hrep).trans
      (blockPath_walkShift_replacement S' hG hT hBT hab' hi').symm).congr_shift (by simp)
  · exact (((blockPath_walkShift_primary S hG hT hBT hc).trans
      (hS.primary j ⟨by omega, by omega⟩)).trans
      (blockPath_walkShift_primary S' hG hT hBT fun h => hc (hcov.mpr h)).symm).congr_shift
      (by simp)

end Pieces

end AhlbergHoffman.Strict.R415.Closure.Output
