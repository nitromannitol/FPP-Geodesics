/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Deterministic.Replacement.Clock
public import AhlbergHoffman.Strict.R415.Deterministic.Replacement.WalkChain
public import AhlbergHoffman.Strict.R415.Deterministic.Replacement.Partition
public import AhlbergHoffman.Strict.R415.Deterministic.Replacement.Records
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Clocks of replacement pieces and of the whole output chain

A replacement piece is clocked
by the running-maximum adjusted clock on the incoming transition, the original
spare clock on the spare portion, and the running-maximum adjusted clock on the
outgoing transition; the joins are continuous,
monotone and preserve the tracking bound. The piece clocks of a `WalkChain` are glued
at the occurrence starts of its pieces to the nominal levels of the slot partition
(`chainClock`): it is continuous, monotone, proper, hits every designated old-slot level
and transfers the piecewise tracking bound. Finite agreement of pieces, lengths and
piece clocks gives local equality of the chain clocks (`chainClock_eq_of_local_pieces`)
and therefore equality of the full closed-window records of the normalized
clocked walks (`chain_records_eq_of_local_pieces`): pieces outside the finite inventory
are unrestricted.
-/

@[expose] public noncomputable section

open Set Filter

namespace AhlbergHoffman.Strict.R415.Deterministic.Replacement

/-! ### Joining two clocks -/

/-! ### The chain clock -/

namespace WalkChain

/-- The occurrence starts of the pieces, as reals. -/
def starts (A : WalkChain) (k : ℤ) : ℝ := Roads.blockStart A.lengths k

theorem starts_strictMono (A : WalkChain) : StrictMono A.starts :=
  fun _ _ hh => Int.cast_lt.mpr (Roads.blockStart_strictMono A.lengths hh)

theorem starts_atTop (A : WalkChain) : Tendsto A.starts atTop atTop := by
  apply A.starts_strictMono.monotone.tendsto_atTop_atTop
  intro b
  let k : ℤ := max ⌈b⌉ 0
  have hk : 0 ≤ k := le_max_right _ _
  have hb : b ≤ (k : ℝ) := (Int.le_ceil b).trans (by exact_mod_cast (le_max_left ⌈b⌉ 0))
  exact ⟨k, hb.trans (Int.cast_le.mpr (Roads.le_blockStart_of_nonneg A.lengths hk))⟩

theorem starts_atBot (A : WalkChain) : Tendsto A.starts atBot atBot := by
  apply A.starts_strictMono.monotone.tendsto_atBot_atBot
  intro b
  let k : ℤ := min ⌊b⌋ 0
  have hk : k ≤ 0 := min_le_right _ _
  have hb : (k : ℝ) ≤ b :=
    (show (k : ℝ) ≤ (⌊b⌋ : ℝ) by exact_mod_cast (min_le_left ⌊b⌋ 0)).trans (Int.floor_le b)
  exact ⟨k, (show A.starts k ≤ (k : ℝ) from
    Int.cast_le.mpr (Roads.blockStart_le_of_nonpos A.lengths hk)).trans hb⟩

/-- The piece clocks glued at the piece starts to the partition's nominal levels. -/
def chainClock (A : WalkChain) (P : SlotPartition) (pieces : ℤ → C(ℝ, ℝ))
    (hs : ∀ k, pieces k (A.starts k) = (P.boundary k : ℝ))
    (he : ∀ k, pieces k (A.starts (k + 1)) = (P.boundary (k + 1) : ℝ)) : C(ℝ, ℝ) :=
  ⟨gluedClock A.starts (fun k => (P.boundary k : ℝ)) pieces
      A.starts_strictMono A.starts_atBot A.starts_atTop hs he,
    continuous_gluedClock A.starts (fun k => (P.boundary k : ℝ)) pieces
      A.starts_strictMono A.starts_atBot A.starts_atTop hs he⟩

theorem chainClock_eq (A : WalkChain) (P : SlotPartition) (pieces : ℤ → C(ℝ, ℝ))
    (hs : ∀ k, pieces k (A.starts k) = (P.boundary k : ℝ))
    (he : ∀ k, pieces k (A.starts (k + 1)) = (P.boundary (k + 1) : ℝ))
    {k : ℤ} {u : ℝ} (hu : u ∈ Icc (A.starts k) (A.starts (k + 1))) :
    A.chainClock P pieces hs he u = pieces k u :=
  gluedClock_eq A.starts (fun k => (P.boundary k : ℝ)) pieces
    A.starts_strictMono A.starts_atBot A.starts_atTop hs he hu

theorem chainClock_start (A : WalkChain) (P : SlotPartition) (pieces : ℤ → C(ℝ, ℝ))
    (hs : ∀ k, pieces k (A.starts k) = (P.boundary k : ℝ))
    (he : ∀ k, pieces k (A.starts (k + 1)) = (P.boundary (k + 1) : ℝ)) (k : ℤ) :
    A.chainClock P pieces hs he (A.starts k) = (P.boundary k : ℝ) := by
  rw [A.chainClock_eq P pieces hs he ⟨le_rfl, A.starts_strictMono.monotone (by omega)⟩, hs]

theorem chainClock_monotone (A : WalkChain) (P : SlotPartition) (pieces : ℤ → C(ℝ, ℝ))
    (hs : ∀ k, pieces k (A.starts k) = (P.boundary k : ℝ))
    (he : ∀ k, pieces k (A.starts (k + 1)) = (P.boundary (k + 1) : ℝ))
    (hm : ∀ k, MonotoneOn (pieces k) (Icc (A.starts k) (A.starts (k + 1)))) :
    Monotone (A.chainClock P pieces hs he) :=
  monotone_gluedClock A.starts (fun k => (P.boundary k : ℝ)) pieces
    A.starts_strictMono A.starts_atBot A.starts_atTop hs he
    (fun _ _ hh => Int.cast_le.mpr (P.boundary_strictMono.monotone hh)) hm

theorem chainClock_proper (A : WalkChain) (P : SlotPartition) (pieces : ℤ → C(ℝ, ℝ))
    (hs : ∀ k, pieces k (A.starts k) = (P.boundary k : ℝ))
    (he : ∀ k, pieces k (A.starts (k + 1)) = (P.boundary (k + 1) : ℝ))
    (hm : ∀ k, MonotoneOn (pieces k) (Icc (A.starts k) (A.starts (k + 1)))) :
    Tendsto (A.chainClock P pieces hs he) atBot atBot ∧
      Tendsto (A.chainClock P pieces hs he) atTop atTop := by
  have hmono : Monotone (fun k : ℤ => (P.boundary k : ℝ)) :=
    fun _ _ hh => Int.cast_le.mpr (P.boundary_strictMono.monotone hh)
  have ht : Tendsto (fun k : ℤ => (P.boundary k : ℝ)) atTop atTop := by
    apply hmono.tendsto_atTop_atTop
    intro b
    obtain ⟨k, hk⟩ := (P.boundary_atTop.eventually (eventually_ge_atTop ⌈b⌉)).exists
    exact ⟨k, (Int.le_ceil b).trans (by exact_mod_cast hk)⟩
  have hb : Tendsto (fun k : ℤ => (P.boundary k : ℝ)) atBot atBot := by
    apply hmono.tendsto_atBot_atBot
    intro b
    obtain ⟨k, hk⟩ := (P.boundary_atBot.eventually (eventually_le_atBot ⌊b⌋)).exists
    exact ⟨k, (show (P.boundary k : ℝ) ≤ (⌊b⌋ : ℝ) by exact_mod_cast hk).trans (Int.floor_le b)⟩
  exact gluedClock_proper A.starts (fun k => (P.boundary k : ℝ)) pieces
    A.starts_strictMono A.starts_atBot A.starts_atTop hs he hmono hm hb ht

/-- After normalization the designated old-slot levels are attained at the shifted piece
starts (these are the `K k` and `hclock` of `ActualCuts.lean`). -/
theorem withClock_slot_levels (A : WalkChain) (P : SlotPartition) (c : C(ℝ, ℝ))
    (hm : Monotone c) (hb : Tendsto c atBot atBot) (ht : Tendsto c atTop atTop)
    (hs : ∀ k, c (A.starts k) = (P.boundary k : ℝ)) (k : ℤ) :
    (A.withClock c hm hb ht).1.2 (A.starts k - A.origin c hm hb ht) = (P.boundary k : ℝ) := by
  change c (A.starts k - A.origin c hm hb ht + A.origin c hm hb ht) = _
  rw [sub_add_cancel, hs]

theorem chainClock_tracking (A : WalkChain) (P : SlotPartition) (pieces : ℤ → C(ℝ, ℝ))
    (hs : ∀ k, pieces k (A.starts k) = (P.boundary k : ℝ))
    (he : ∀ k, pieces k (A.starts (k + 1)) = (P.boundary (k + 1) : ℝ))
    (x : ℝ → ℝ) (E : ℝ)
    (htrack : ∀ k, ∀ u ∈ Icc (A.starts k) (A.starts (k + 1)), |pieces k u - x u| ≤ E)
    (u : ℝ) :
    |A.chainClock P pieces hs he u - x u| ≤ E := by
  have hcover := piece_intervals_cover A.starts A.starts_strictMono A.starts_atBot A.starts_atTop
  obtain ⟨k, hk⟩ := mem_iUnion.mp
    (show u ∈ ⋃ k, Icc (A.starts k) (A.starts (k + 1)) from hcover ▸ mem_univ u)
  rw [A.chainClock_eq P pieces hs he hk]
  exact htrack k u hk

/-! ### Local agreement of chain clocks and records -/

theorem exists_piece_between (S : WalkChain) (a b : ℤ) (hab : a < b) {u : ℝ}
    (hu : u ∈ Icc (S.starts a) (S.starts b)) :
    ∃ j : ℤ, a ≤ j ∧ j < b ∧ u ∈ Icc (S.starts j) (S.starts (j + 1)) := by
  have hcover := piece_intervals_cover S.starts S.starts_strictMono S.starts_atBot S.starts_atTop
  obtain ⟨j, hj⟩ := mem_iUnion.mp
    (show u ∈ ⋃ j, Icc (S.starts j) (S.starts (j + 1)) from hcover ▸ mem_univ u)
  by_cases hja : a ≤ j
  · by_cases hjb : j < b
    · exact ⟨j, hja, hjb, hj⟩
    · have hle := S.starts_strictMono.monotone (le_of_not_gt hjb)
      have he : u = S.starts b := le_antisymm hu.2 (hle.trans hj.1)
      exact ⟨b - 1, by omega, by omega, by
        rw [he, sub_add_cancel]
        exact ⟨S.starts_strictMono.monotone (by omega), le_rfl⟩⟩
  · have hle := S.starts_strictMono.monotone (show j + 1 ≤ a by omega)
    have he : u = S.starts a := le_antisymm (hj.2.trans hle) hu.1
    exact ⟨a, le_rfl, hab, by rw [he]; exact ⟨le_rfl, S.starts_strictMono.monotone (by omega)⟩⟩

/-- Agreement of pieces `a, …, b-1` (lengths and piece clocks, after the rebase) gives
agreement of the chain clocks on the corresponding occurrence window. -/
theorem chainClock_eq_of_local_pieces (A S : WalkChain) (P Q : SlotPartition)
    (c d : ℤ → C(ℝ, ℝ))
    (hc0 : ∀ j, c j (A.starts j) = (P.boundary j : ℝ))
    (hc1 : ∀ j, c j (A.starts (j + 1)) = (P.boundary (j + 1) : ℝ))
    (hd0 : ∀ j, d j (S.starts j) = (Q.boundary j : ℝ))
    (hd1 : ∀ j, d j (S.starts (j + 1)) = (Q.boundary (j + 1) : ℝ))
    (k a b : ℤ) (hab : a < b)
    (hl : ∀ j, a ≤ j → j < b → A.lengths (j + k) = S.lengths j)
    (hpieces : ∀ j, a ≤ j → j < b → ∀ u ∈ Icc (S.starts j) (S.starts (j + 1)),
      c (j + k) (u + A.localOffset S k a) = d j u)
    {u : ℝ} (hu : u ∈ Icc (S.starts a) (S.starts b)) :
    A.chainClock P c hc0 hc1 (u + A.localOffset S k a) = S.chainClock Q d hd0 hd1 u := by
  obtain ⟨j, hja, hjb, hju⟩ := S.exists_piece_between a b hab hu
  have hs : A.starts (j + k) = S.starts j + A.localOffset S k a := by
    change (Roads.blockStart A.lengths (j + k) : ℝ) = (Roads.blockStart S.lengths j : ℝ) + _
    exact_mod_cast A.blockStart_eq_of_local_lengths S k a b hl j ⟨hja, hjb.le⟩
  have hs' : A.starts (j + k + 1) = S.starts (j + 1) + A.localOffset S k a := by
    change (Roads.blockStart A.lengths (j + k + 1) : ℝ) =
      (Roads.blockStart S.lengths (j + 1) : ℝ) + _
    rw [show j + k + 1 = (j + 1) + k by omega]
    exact_mod_cast A.blockStart_eq_of_local_lengths S k a b hl (j + 1) ⟨by omega, by omega⟩
  have hAu : u + (A.localOffset S k a : ℝ) ∈ Icc (A.starts (j + k)) (A.starts (j + k + 1)) := by
    rw [hs, hs']
    exact ⟨add_le_add hju.1 le_rfl, add_le_add hju.2 le_rfl⟩
  rw [A.chainClock_eq P c hc0 hc1 hAu, S.chainClock_eq Q d hd0 hd1 hju]
  exact hpieces j hja hjb u hju

/-- Local agreement of the clocks and vertex sequences of two clocked chains gives equal
literal records of their normalized walks. -/
theorem withClock_records_eq_of_local (A S : WalkChain) (c d : C(ℝ, ℝ))
    (hcm : Monotone c) (hcb : Tendsto c atBot atBot) (hct : Tendsto c atTop atTop)
    (hdm : Monotone d) (hdb : Tendsto d atBot atBot) (hdt : Tendsto d atTop atTop)
    (k : ℤ) (L H a b : ℝ) (hLH : L ≤ H) (hab : a ≤ b)
    (hc : ∀ u ∈ Icc L H, c (u + k) = d u)
    (hv : ∀ i : ℤ, ⌊L⌋ ≤ i → i ≤ ⌊H⌋ + 1 → A.vertex (i + k) = S.vertex i)
    (hL : d L < a) (hH : b < d H) :
    roadRecord (A.withClock c hcm hcb hct) a b hab =
      roadRecord (S.withClock d hdm hdb hdt) a b hab := by
  let nA := A.origin c hcm hcb hct
  let nS := S.origin d hdm hdb hdt
  apply roadRecord_eq_of_local_rebase _ _ (k + nS - nA) (L := L - nS) (H := H - nS)
    (sub_le_sub_right hLH _) hab
  · intro u hu
    change c (u + ((k + nS - nA : ℤ) : ℝ) + (nA : ℝ)) = d (u + nS)
    have he : u + ((k + nS - nA : ℤ) : ℝ) + (nA : ℝ) = (u + nS) + k := by push_cast; ring
    rw [he]
    exact hc (u + nS) ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
  · intro i hi hi'
    change A.vertex (i + (k + nS - nA) + nA) = S.vertex (i + nS)
    rw [show i + (k + nS - nA) + nA = (i + nS) + k by omega]
    rw [Int.floor_sub_intCast] at hi hi'
    exact hv (i + nS) (by omega) (by omega)
  · change d (L - nS + nS) < a
    rwa [sub_add_cancel]
  · change b < d (H - nS + nS)
    rwa [sub_add_cancel]

/-- Finite agreement of pieces, lengths and piece clocks on `a, …, b-1` gives equality of
the full literal record of the normalized chain-clocked walks on every nominal window
strictly inside `(boundary a, boundary (b-1))`. -/
theorem chain_records_eq_of_local_pieces (A S : WalkChain) (P Q : SlotPartition)
    (c d : ℤ → C(ℝ, ℝ))
    (hc0 : ∀ j, c j (A.starts j) = (P.boundary j : ℝ))
    (hc1 : ∀ j, c j (A.starts (j + 1)) = (P.boundary (j + 1) : ℝ))
    (hd0 : ∀ j, d j (S.starts j) = (Q.boundary j : ℝ))
    (hd1 : ∀ j, d j (S.starts (j + 1)) = (Q.boundary (j + 1) : ℝ))
    (hcm : ∀ j, MonotoneOn (c j) (Icc (A.starts j) (A.starts (j + 1))))
    (hdm : ∀ j, MonotoneOn (d j) (Icc (S.starts j) (S.starts (j + 1))))
    (k a b : ℤ) (hab : a < b)
    (hl : ∀ j, a ≤ j → j < b → A.lengths (j + k) = S.lengths j)
    (hp : ∀ j, a ≤ j → j < b → ∀ m, (A.path (j + k)).getVert m = (S.path j).getVert m)
    (hpieces : ∀ j, a ≤ j → j < b → ∀ u ∈ Icc (S.starts j) (S.starts (j + 1)),
      c (j + k) (u + A.localOffset S k a) = d j u)
    (x y : ℝ) (hxy : x ≤ y) (hx : (Q.boundary a : ℝ) < x) (hy : y < (Q.boundary (b - 1) : ℝ)) :
    roadRecord (A.withClock (A.chainClock P c hc0 hc1) (A.chainClock_monotone P c hc0 hc1 hcm)
        (A.chainClock_proper P c hc0 hc1 hcm).1 (A.chainClock_proper P c hc0 hc1 hcm).2)
        x y hxy =
      roadRecord (S.withClock (S.chainClock Q d hd0 hd1) (S.chainClock_monotone Q d hd0 hd1 hdm)
        (S.chainClock_proper Q d hd0 hd1 hdm).1 (S.chainClock_proper Q d hd0 hd1 hdm).2)
        x y hxy := by
  apply withClock_records_eq_of_local A S _ _ _ _ _ _ _ _ (A.localOffset S k a)
    (S.starts a) (S.starts (b - 1)) x y (S.starts_strictMono.monotone (by omega)) hxy
  · intro u hu
    exact A.chainClock_eq_of_local_pieces S P Q c d hc0 hc1 hd0 hd1 k a b hab hl hpieces
      ⟨hu.1, hu.2.trans (S.starts_strictMono.monotone (by omega))⟩
  · intro i hi hi'
    change ⌊(Roads.blockStart S.lengths a : ℝ)⌋ ≤ i at hi
    change i ≤ ⌊(Roads.blockStart S.lengths (b - 1) : ℝ)⌋ + 1 at hi'
    rw [Int.floor_intCast] at hi hi'
    have hlast := Roads.blockStart_strictMono S.lengths (show b - 1 < b by omega)
    exact A.vertex_eq_of_local_paths_closed S k a b hab hl hp i ⟨hi, by omega⟩
  · rwa [S.chainClock_start]
  · rwa [S.chainClock_start]

end WalkChain

end AhlbergHoffman.Strict.R415.Deterministic.Replacement
