/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Deterministic.Replacement.Shifts
import Mathlib.Tactic.Linarith

/-! # The actual old-slot block selected by the finite replacement rule

A covered slot belongs to the
complete accepted replacement interval `[a-B, b+B]`; every other slot keeps its own
primary piece. Blocks are half-open slot intervals `[left, right)`, so the physical
endpoint of a block is the primary vertex at `right`. Overlap uniqueness, constancy
on each block, adjacent boundary compatibility and the span bound `≤ L + 2B + 1` are
proved; translation of all flags and tests translates the block
(`replacementBlock_translate`).
-/

@[expose] public noncomputable section

open Set
open scoped Classical

namespace AhlbergHoffman.Strict.R415.Deterministic.Replacement

/-- The half-open block `[a-B, b+B+1)` of the accepted cluster covering `i`, or
`[i, i+1)` when `i` is uncovered. -/
def replacementBlock (F Um Up : ℤ → Prop) (G L B i : ℤ) : ℤ × ℤ :=
  if h : Covered F Um Up G L B i then
    let a := ((covered_iff_exists_accepted F Um Up G L B i).mp h).choose
    let b := ((covered_iff_exists_accepted F Um Up G L B i).mp h).choose_spec.choose
    (a - B, b + B + 1)
  else (i, i + 1)

theorem replacementBlock_uncovered {F Um Up : ℤ → Prop} {G L B i : ℤ}
    (hi : ¬Covered F Um Up G L B i) : replacementBlock F Um Up G L B i = (i, i + 1) := by
  simp only [replacementBlock, dite_eq_right hi]

theorem accepted_containing_unique {F Um Up : ℤ → Prop} {G L B a b c d i : ℤ}
    (hG : 2 * B ≤ G) (hab : AcceptedCluster F Um Up G L B a b)
    (hcd : AcceptedCluster F Um Up G L B c d)
    (hi : i ∈ replacementInterval B a b) (hi' : i ∈ replacementInterval B c d) :
    (a, b) = (c, d) := by
  by_contra hne
  exact Set.disjoint_left.mp (replacementIntervals_disjoint hG hab.1 hcd.1 hne) hi hi'

theorem replacementBlock_accepted {F Um Up : ℤ → Prop} {G L B a b i : ℤ}
    (hG : 2 * B ≤ G) (hab : AcceptedCluster F Um Up G L B a b)
    (hi : i ∈ replacementInterval B a b) :
    replacementBlock F Um Up G L B i = (a - B, b + B + 1) := by
  have hc := (covered_iff_exists_accepted F Um Up G L B i).mpr ⟨a, b, hab, hi⟩
  unfold replacementBlock
  rw [dite_eq_left hc]
  have hs := ((covered_iff_exists_accepted F Um Up G L B i).mp hc).choose_spec.choose_spec
  have he := accepted_containing_unique hG hs.1 hab hs.2 hi
  exact congrArg (fun p : ℤ × ℤ => (p.1 - B, p.2 + B + 1)) he

theorem replacementBlock_cases (F Um Up : ℤ → Prop) (G L B i : ℤ) (hG : 2 * B ≤ G) :
    (¬Covered F Um Up G L B i ∧ replacementBlock F Um Up G L B i = (i, i + 1)) ∨
    ∃ a b, AcceptedCluster F Um Up G L B a b ∧ i ∈ replacementInterval B a b ∧
      replacementBlock F Um Up G L B i = (a - B, b + B + 1) := by
  by_cases hi : Covered F Um Up G L B i
  · obtain ⟨a, b, hab, hi⟩ := (covered_iff_exists_accepted _ _ _ _ _ _ _).mp hi
    exact Or.inr ⟨a, b, hab, hi, replacementBlock_accepted hG hab hi⟩
  · exact Or.inl ⟨hi, replacementBlock_uncovered hi⟩

/-- Every slot lies in its block, whose span is at most `L + 2B + 1`. -/
theorem replacementBlock_bounds (F Um Up : ℤ → Prop) (G L B i : ℤ)
    (hG : 2 * B ≤ G) (hB : 0 ≤ B) (hL : 0 ≤ L) :
    (replacementBlock F Um Up G L B i).1 ≤ i ∧ i < (replacementBlock F Um Up G L B i).2 ∧
      (replacementBlock F Um Up G L B i).2 - (replacementBlock F Um Up G L B i).1 ≤
        L + 2 * B + 1 := by
  rcases replacementBlock_cases F Um Up G L B i hG with ⟨_, he⟩ | ⟨a, b, hab, hi, he⟩
  · rw [he]
    dsimp only
    omega
  · rw [he]
    have hi' : a - B ≤ i ∧ i ≤ b + B := hi
    have hlen := hab.1.2.1
    dsimp only
    omega

/-- The block is constant on itself. -/
theorem replacementBlock_eq_of_mem {F Um Up : ℤ → Prop} {G L B i j : ℤ}
    (hG : 2 * B ≤ G) (hj : (replacementBlock F Um Up G L B i).1 ≤ j ∧
      j < (replacementBlock F Um Up G L B i).2) :
    replacementBlock F Um Up G L B j = replacementBlock F Um Up G L B i := by
  rcases replacementBlock_cases F Um Up G L B i hG with ⟨hi, he⟩ | ⟨a, b, hab, _, he⟩
  · have hji : j = i := by rw [he] at hj; dsimp only at hj; omega
    rw [hji]
  · rw [he]
    apply replacementBlock_accepted hG hab
    rw [he] at hj
    exact ⟨hj.1, by have := hj.2; dsimp only at this; omega⟩

/-- The next block starts exactly where the current block ends. -/
theorem replacementBlock_next_left (F Um Up : ℤ → Prop) (G L B i : ℤ)
    (hG : 2 * B ≤ G) (hB : 0 ≤ B) (hL : 0 ≤ L) :
    (replacementBlock F Um Up G L B (replacementBlock F Um Up G L B i).2).1 =
      (replacementBlock F Um Up G L B i).2 := by
  let p := replacementBlock F Um Up G L B i
  let q := replacementBlock F Um Up G L B p.2
  have hp := replacementBlock_bounds F Um Up G L B i hG hB hL
  have hq := replacementBlock_bounds F Um Up G L B p.2 hG hB hL
  change p.1 ≤ i ∧ i < p.2 ∧ p.2 - p.1 ≤ L + 2 * B + 1 at hp
  change q.1 ≤ p.2 ∧ p.2 < q.2 ∧ q.2 - q.1 ≤ L + 2 * B + 1 at hq
  change q.1 = p.2
  by_contra hne
  have hlt : q.1 < p.2 := lt_of_le_of_ne hq.1 hne
  have hiq : q.1 ≤ p.2 - 1 ∧ p.2 - 1 < q.2 := ⟨by omega, by omega⟩
  have hip : p.1 ≤ p.2 - 1 ∧ p.2 - 1 < p.2 := ⟨by omega, by omega⟩
  have heq := (replacementBlock_eq_of_mem hG hiq).symm.trans (replacementBlock_eq_of_mem hG hip)
  have he2 : q.2 = p.2 := congrArg Prod.snd heq
  omega

/-- The previous block ends exactly where the current block starts. -/
theorem replacementBlock_prev_right (F Um Up : ℤ → Prop) (G L B i : ℤ)
    (hG : 2 * B ≤ G) (hB : 0 ≤ B) (hL : 0 ≤ L) :
    (replacementBlock F Um Up G L B ((replacementBlock F Um Up G L B i).1 - 1)).2 =
      (replacementBlock F Um Up G L B i).1 := by
  let p := replacementBlock F Um Up G L B i
  let q := replacementBlock F Um Up G L B (p.1 - 1)
  have hp := replacementBlock_bounds F Um Up G L B i hG hB hL
  have hq := replacementBlock_bounds F Um Up G L B (p.1 - 1) hG hB hL
  change p.1 ≤ i ∧ i < p.2 ∧ p.2 - p.1 ≤ L + 2 * B + 1 at hp
  change q.1 ≤ p.1 - 1 ∧ p.1 - 1 < q.2 ∧ q.2 - q.1 ≤ L + 2 * B + 1 at hq
  change q.2 = p.1
  by_contra hne
  have hlt : p.1 < q.2 := by omega
  have hiq : q.1 ≤ p.1 ∧ p.1 < q.2 := ⟨by omega, hlt⟩
  have hip : p.1 ≤ p.1 ∧ p.1 < p.2 := ⟨le_rfl, hp.1.trans_lt hp.2.1⟩
  have heq := (replacementBlock_eq_of_mem hG hiq).symm.trans (replacementBlock_eq_of_mem hG hip)
  have he1 : q.1 = p.1 := congrArg Prod.fst heq
  omega

/-- The block depends only on the flags within `L+B+G` and the tests within `L+2B`
of the **block's** inventory; precisely, it is decided by the same local data as the
covered mask at `i`. -/
theorem replacementBlock_congr_of_local {F H Um Up Vm Vp : ℤ → Prop} {G L B i : ℤ}
    (hG : 2 * B ≤ G) (hB : 0 ≤ B)
    (hF : ∀ j ∈ Icc (i - (L + B + G)) (i + (L + B + G)), F j ↔ H j)
    (hUm : ∀ j ∈ Icc (i - (L + 2 * B)) (i + (L + 2 * B)), Um j ↔ Vm j)
    (hUp : ∀ j ∈ Icc (i - (L + 2 * B)) (i + (L + 2 * B)), Up j ↔ Vp j) :
    replacementBlock F Um Up G L B i = replacementBlock H Vm Vp G L B i := by
  have hcov := covered_congr_of_local (by omega) hB hF hUm hUp
  rcases replacementBlock_cases F Um Up G L B i hG with ⟨hi, he⟩ | ⟨a, b, hab, hi, he⟩
  · rw [he, replacementBlock_uncovered (fun h => hi (hcov.mpr h))]
  · have ha : a ∈ Icc (i - L - B) (i + B) := by
      have hi' : a - B ≤ i ∧ i ≤ b + B := hi
      have hlen := hab.1.2.1
      exact ⟨by omega, by omega⟩
    have hb : b ∈ Icc a (a + L) := ⟨hab.1.1, by have := hab.1.2.1; omega⟩
    have hab' : AcceptedCluster H Vm Vp G L B a b := by
      have ha₀ := ha.1
      have ha₁ := ha.2
      have hb₀ := hb.1
      have hb₁ := hb.2
      refine ⟨(shortCluster_congr (by omega) hab.1.1 ?_).mp hab.1, ?_, ?_⟩
      · intro j hj
        have hj₀ := hj.1
        have hj₁ := hj.2
        exact hF j ⟨by omega, by omega⟩
      · exact (hUm _ ⟨by omega, by omega⟩).mp hab.2.1
      · exact (hUp _ ⟨by omega, by omega⟩).mp hab.2.2
    rw [he, replacementBlock_accepted hG hab' hi]

/-- Exact translation covariance: the block of the translated rule at `i` is the block
of the original rule at `i + k`, shifted back by `k`. -/
theorem replacementBlock_translate (F Um Up : ℤ → Prop) (G L B i k : ℤ) (hG : 2 * B ≤ G) :
    replacementBlock (fun j => F (j + k)) (fun j => Um (j + k)) (fun j => Up (j + k)) G L B i =
      ((replacementBlock F Um Up G L B (i + k)).1 - k,
        (replacementBlock F Um Up G L B (i + k)).2 - k) := by
  rcases replacementBlock_cases (fun j => F (j + k)) (fun j => Um (j + k))
      (fun j => Up (j + k)) G L B i hG with ⟨hi, he⟩ | ⟨a, b, hab, hi, he⟩
  · have hi' : ¬Covered F Um Up G L B (i + k) :=
      fun h => hi ((covered_translate F Um Up G L B i k).mpr h)
    rw [he, replacementBlock_uncovered hi']
    congr 1 <;> omega
  · have hab' : AcceptedCluster F Um Up G L B (a + k) (b + k) := acceptedCluster_add hab
    have hi' : i + k ∈ replacementInterval B (a + k) (b + k) := by
      have hi0 := hi.1
      have hi1 := hi.2
      exact ⟨by omega, by omega⟩
    rw [he, replacementBlock_accepted hG hab' hi']
    congr 1 <;> omega

end AhlbergHoffman.Strict.R415.Deterministic.Replacement
