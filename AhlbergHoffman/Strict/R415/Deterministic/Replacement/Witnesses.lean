/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Deterministic.Replacement.Clusters
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Ring

/-! # Deterministic witnesses for an uncovered flagged slot

If a flagged slot `i` is left uncovered,
either a flag lies in the deterministic annulus `R < |j - i| ≤ R + G`, or one of the
deterministic boundary tests indexed in `[i-L-B, i-B]` (incoming) or
`[i+B, i+L+B]` (outgoing) fails. Every possible witness is indexed **before** any
random extreme of the component is selected; for `R < B` all test indices are more
than `R` away from `i`. These are the inventories to which a world-space consumer
applies independence at distance `> R`.

Reachability (`FlagStep`) is used only inside the proof that a bounded flag
component is a complete short cluster; the replacement rule itself remains the finite
test `ShortCluster`.
-/

@[expose] public noncomputable section

open Set
open scoped Classical

namespace AhlbergHoffman.Strict.R415.Deterministic.Replacement

/-! ### A bounded flag component is a complete short cluster -/

/-- One step between two flags at distance at most `G`. -/
def FlagStep (F : ℤ → Prop) (G i j : ℤ) : Prop := F i ∧ F j ∧ |j - i| ≤ G

theorem flag_reachable_flag {F : ℤ → Prop} {G i j : ℤ} (hi : F i)
    (h : Relation.ReflTransGen (FlagStep F G) i j) : F j := by
  induction h with
  | refl => exact hi
  | tail _ hstep _ => exact hstep.2.1

theorem reachable_exit {r : ℤ → ℤ → Prop} {P : ℤ → Prop} {i j : ℤ}
    (h : Relation.ReflTransGen r i j) (hi : P i) (hj : ¬P j) :
    ∃ a b, Relation.ReflTransGen r i a ∧ r a b ∧ P a ∧ ¬P b := by
  revert hj
  induction h with
  | refl => exact fun hj => False.elim (hj hi)
  | @tail a b hprev hstep ih =>
    intro hj
    by_cases ha : P a
    · exact ⟨a, b, hprev, hstep, ha, hj⟩
    · exact ih ha

/-- Without a flag in the annulus `R < |k - i| ≤ R + G`, the flag component of `i`
stays within distance `R`. -/
theorem flag_reachable_bounded {F : ℤ → Prop} {G R i j : ℤ} (hR : 0 ≤ R)
    (hremote : ∀ k, R < |k - i| → |k - i| ≤ R + G → ¬F k)
    (h : Relation.ReflTransGen (FlagStep F G) i j) : |j - i| ≤ R := by
  induction h with
  | refl => simpa only [sub_self, abs_zero] using hR
  | @tail a b hprev hstep ih =>
    by_contra hn
    have htri := abs_sub_le b a i
    have hstep' := hstep.2.2
    exact hremote b (lt_of_not_ge hn) (by omega) hstep.2.1

/-- A flagged slot with no flag in the annulus `R < |k - i| ≤ R + G` belongs to a
complete short cluster of length at most `L`, provided `0 ≤ R` and `2R ≤ L`. -/
theorem exists_shortCluster_of_no_remote_flag {F : ℤ → Prop} {G R L i : ℤ}
    (hR : 0 ≤ R) (hL : 2 * R ≤ L) (hi : F i)
    (hremote : ∀ k, R < |k - i| → |k - i| ≤ R + G → ¬F k) :
    ∃ a b, ShortCluster F G L a b ∧ a ≤ i ∧ i ≤ b := by
  let C := (Finset.Icc (i - R) (i + R)).filter
    (fun k => Relation.ReflTransGen (FlagStep F G) i k)
  have hmem (k : ℤ) : k ∈ C ↔ Relation.ReflTransGen (FlagStep F G) i k := by
    constructor
    · exact fun hk => (Finset.mem_filter.mp hk).2
    · intro hk
      have hnorm := abs_le.mp (flag_reachable_bounded hR hremote hk)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hk⟩
  have hiC : i ∈ C := (hmem i).mpr .refl
  have hne : C.Nonempty := ⟨i, hiC⟩
  let a := C.min' hne
  let b := C.max' hne
  have haC : a ∈ C := C.min'_mem hne
  have hbC : b ∈ C := C.max'_mem hne
  have haPath := (hmem a).mp haC
  have hbPath := (hmem b).mp hbC
  have hFa := flag_reachable_flag hi haPath
  have hFb := flag_reachable_flag hi hbPath
  have hmin (k : ℤ) (hk : k ∈ C) : a ≤ k := C.min'_le k hk
  have hmax (k : ℤ) (hk : k ∈ C) : k ≤ b := C.le_max' k hk
  have hia := hmin i hiC
  have hib := hmax i hiC
  have hab : a ≤ b := hia.trans hib
  have haR := abs_le.mp (flag_reachable_bounded hR hremote haPath)
  have hbR := abs_le.mp (flag_reachable_bounded hR hremote hbPath)
  refine ⟨a, b, ⟨hab, by omega, hFa, hFb, ?_, ?_, ?_⟩, hia, hib⟩
  · intro j hj hFj
    have hjlo := hj.1
    have hjhi := hj.2
    have hstep : FlagStep F G a j := ⟨hFa, hFj, by
      rw [abs_of_nonpos (by omega : j - a ≤ 0)]
      omega⟩
    have hjC := (hmem j).mpr (haPath.tail hstep)
    have hh := hmin j hjC
    omega
  · intro j hj hFj
    have hjlo := hj.1
    have hjhi := hj.2
    have hstep : FlagStep F G b j := ⟨hFb, hFj, by
      rw [abs_of_nonneg (by omega : 0 ≤ j - b)]
      omega⟩
    have hjC := (hmem j).mpr (hbPath.tail hstep)
    have hh := hmax j hjC
    omega
  · intro t ht
    have hta := ht.1
    have htb := ht.2
    by_cases hit : i ≤ t
    · obtain ⟨u, v, huPath, huv, hut, hvt⟩ :=
        reachable_exit (P := fun k => k ≤ t) hbPath hit (by omega)
      have huC := (hmem u).mpr huPath
      have hvC := (hmem v).mpr (huPath.tail huv)
      have hulo := hmin u huC
      have hvhi := hmax v hvC
      refine ⟨u, ⟨hulo, hut⟩, v, ⟨by omega, hvhi⟩, huv.1, huv.2.1, ?_⟩
      exact (le_abs_self _).trans huv.2.2
    · obtain ⟨u, v, huPath, huv, hut, hvt⟩ := reachable_exit (P := fun k => t < k) haPath
        (lt_of_not_ge hit) (by omega)
      have huC := (hmem u).mpr huPath
      have hvC := (hmem v).mpr (huPath.tail huv)
      have hvlo := hmin v hvC
      have huhi := hmax u huC
      refine ⟨v, ⟨hvlo, by omega⟩, u, ⟨by omega, huhi⟩, huv.2.1, huv.1, ?_⟩
      have hh := huv.2.2
      rw [abs_sub_comm] at hh
      exact (le_abs_self _).trans hh

/-! ### Witnesses for an uncovered flag -/

/-- An uncovered flag has a remote flag in the annulus, a failed incoming test in
`[i-L-B, i-B]`, or a failed outgoing test in `[i+B, i+L+B]`. -/
theorem uncovered_flag_witness {F Um Up : ℤ → Prop} {G R L B i : ℤ}
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hL : 2 * R ≤ L) (hi : F i)
    (hunc : ¬Covered F Um Up G L B i) :
    (∃ j, R < |j - i| ∧ |j - i| ≤ R + G ∧ F j) ∨
    (∃ j ∈ Icc (i - L - B) (i - B), ¬Um j) ∨
      (∃ j ∈ Icc (i + B) (i + L + B), ¬Up j) := by
  by_cases hremote : ∃ j, R < |j - i| ∧ |j - i| ≤ R + G ∧ F j
  · exact Or.inl hremote
  have hno : ∀ j, R < |j - i| → |j - i| ≤ R + G → ¬F j := by
    intro j hj hj' hFj
    exact hremote ⟨j, hj, hj', hFj⟩
  obtain ⟨a, b, hab, hai, hib⟩ := exists_shortCluster_of_no_remote_flag hR hL hi hno
  have hlen := hab.2.1
  right
  by_cases hm : Um (a - B)
  · right
    have hp : ¬Up (b + B) := by
      intro hp
      apply hunc
      apply (covered_iff_exists_accepted _ _ _ _ _ _ _).mpr
      exact ⟨a, b, ⟨hab, hm, hp⟩, ⟨by omega, by omega⟩⟩
    exact ⟨b + B, ⟨by omega, by omega⟩, hp⟩
  · exact Or.inl ⟨a - B, ⟨by omega, by omega⟩, hm⟩

/-! ### The finite deterministic witness inventories -/

/-- The remote-flag annulus `R < |j - i| ≤ R + G` as a finite set. -/
def remoteIndices (R G i : ℤ) : Finset ℤ :=
  Finset.Icc (i - R - G) (i - R - 1) ∪ Finset.Icc (i + R + 1) (i + R + G)

theorem mem_remoteIndices {R G i j : ℤ} (hR : 0 ≤ R) :
    j ∈ remoteIndices R G i ↔ R < |j - i| ∧ |j - i| ≤ R + G := by
  simp only [remoteIndices, Finset.mem_union, Finset.mem_Icc]
  by_cases hij : i ≤ j
  · rw [abs_of_nonneg (by omega : 0 ≤ j - i)]
    omega
  · rw [abs_of_nonpos (by omega : j - i ≤ 0)]
    omega

/-- There are at most `2G` remote-flag witnesses. -/
theorem card_remoteIndices_le {R G i : ℤ} (hG : 0 ≤ G) :
    ((remoteIndices R G i).card : ℝ) ≤ 2 * (G : ℝ) := by
  have hlZ : ((Finset.Icc (i - R - G) (i - R - 1)).card : ℤ) = G := by
    calc
      _ = (i - R - 1) + 1 - (i - R - G) := Int.card_Icc_of_le _ _ (by omega)
      _ = _ := by omega
  have hrZ : ((Finset.Icc (i + R + 1) (i + R + G)).card : ℤ) = G := by
    calc
      _ = (i + R + G) + 1 - (i + R + 1) := Int.card_Icc_of_le _ _ (by omega)
      _ = _ := by omega
  have hl : ((Finset.Icc (i - R - G) (i - R - 1)).card : ℝ) = (G : ℝ) := by exact_mod_cast hlZ
  have hr : ((Finset.Icc (i + R + 1) (i + R + G)).card : ℝ) = (G : ℝ) := by exact_mod_cast hrZ
  have hh := Finset.card_union_le (Finset.Icc (i - R - G) (i - R - 1))
    (Finset.Icc (i + R + 1) (i + R + G))
  calc
    _ ≤ ((Finset.Icc (i - R - G) (i - R - 1)).card : ℝ) +
        ((Finset.Icc (i + R + 1) (i + R + G)).card : ℝ) := by exact_mod_cast hh
    _ = _ := by rw [hl, hr]; ring

end AhlbergHoffman.Strict.R415.Deterministic.Replacement
