/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.EndOrderAux

/-!
# Simple connections between sets and between rays
-/

@[expose] public section

open Filter Set SimpleGraph

namespace AhlbergHoffman.A2.PartA

open Planar

/-- A shortest connection meets each of the two sets only at its respective endpoint. -/
theorem exists_path_between_sets {S A B : Set (ℤ × ℤ)}
    (hex : ∃ u ∈ A, ∃ v ∈ B, ∃ p : squareLattice.Walk u v, ∀ z ∈ p.support, z ∈ S) :
    ∃ u ∈ A, ∃ v ∈ B, ∃ p : squareLattice.Walk u v,
      p.IsPath ∧ (∀ z ∈ p.support, z ∈ S) ∧
      (∀ i, i ≤ p.length → p.getVert i ∈ A → i = 0) ∧
      (∀ i, i ≤ p.length → p.getVert i ∈ B → i = p.length) := by
  classical
  let P : ℕ → Prop := fun n => ∃ u ∈ A, ∃ v ∈ B, ∃ p : squareLattice.Walk u v,
    p.IsPath ∧ (∀ z ∈ p.support, z ∈ S) ∧ p.length = n
  have hP : ∃ n, P n := by
    obtain ⟨u, hu, v, hv, p, hp⟩ := hex
    exact ⟨p.bypass.length, u, hu, v, hv, p.bypass, p.bypass_isPath,
      fun z hz => hp z (p.support_bypass_subset_support hz), rfl⟩
  obtain ⟨u, hu, v, hv, p, hp, hS, hlen⟩ := Nat.find_spec hP
  have hmin : ∀ {u v} (q : squareLattice.Walk u v), u ∈ A → v ∈ B → q.IsPath →
      (∀ z ∈ q.support, z ∈ S) → p.length ≤ q.length := by
    intro u v q hu hv hq hqS
    rw [hlen]
    exact Nat.find_min' hP ⟨u, hu, v, hv, q, hq, hqS, rfl⟩
  refine ⟨u, hu, v, hv, p, hp, hS, ?_, ?_⟩
  · intro i hi hiA
    have h := hmin (p.drop i) hiA hv (hp.drop i) (fun z hz =>
      hS z ((p.isSubwalk_drop i).support_subset hz))
    rw [Walk.drop_length] at h
    omega
  · intro i hi hiB
    have h := hmin (p.take i) hu hiB (hp.take i) (fun z hz =>
      hS z ((p.isSubwalk_take i).support_subset hz))
    rw [Walk.take_length, min_eq_left hi] at h
    omega

/-- Follow a finite path, then an infinite path from its endpoint. -/
def prependRay {u v : ℤ × ℤ} (p : squareLattice.Walk u v) (g : ℕ → ℤ × ℤ) :
    ℕ → ℤ × ℤ := fun n => if n ≤ p.length then p.getVert n else g (n - p.length)

theorem prependRay_prefix {u v : ℤ × ℤ} (p : squareLattice.Walk u v)
    (g : ℕ → ℤ × ℤ) {n : ℕ} (hn : n ≤ p.length) :
    prependRay p g n = p.getVert n := ite_eq_left hn

theorem prependRay_zero {u v : ℤ × ℤ} (p : squareLattice.Walk u v)
    (g : ℕ → ℤ × ℤ) : prependRay p g 0 = u := by
  rw [prependRay_prefix p g (Nat.zero_le _), Walk.getVert_zero]

theorem prependRay_tail {u v : ℤ × ℤ} (p : squareLattice.Walk u v)
    {g : ℕ → ℤ × ℤ} (hg : g 0 = v) (n : ℕ) :
    prependRay p g (p.length + n) = g n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [add_zero, prependRay_prefix p g le_rfl, Walk.getVert_length, hg]
  · rw [prependRay, ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem isRay_prependRay {u v : ℤ × ℤ} {p : squareLattice.Walk u v}
    (hp : p.IsPath) {g : ℕ → ℤ × ℤ} (hg : Planar.IsRay squareLattice g) (hg0 : g 0 = v)
    (hoff : ∀ n, 0 < n → g n ∉ p.support) :
    Planar.IsRay squareLattice (prependRay p g) := by
  have htail : ∀ n, p.length ≤ n → prependRay p g n = g (n - p.length) := by
    intro n hn
    have h := prependRay_tail p hg0 (n - p.length)
    rwa [Nat.add_sub_of_le hn] at h
  refine ⟨fun n => ?_, fun i j he => ?_⟩
  · by_cases hn : n < p.length
    · rw [prependRay_prefix p g hn.le, prependRay_prefix p g (by omega)]
      exact p.adj_getVert_succ hn
    · rw [htail n (by omega), htail (n + 1) (by omega),
        show n + 1 - p.length = (n - p.length) + 1 by omega]
      exact hg.adj _
  · by_cases hi : i ≤ p.length <;> by_cases hj : j ≤ p.length
    · rw [prependRay_prefix p g hi, prependRay_prefix p g hj] at he
      exact hp.getVert_injOn hi hj he
    · rw [prependRay_prefix p g hi, htail j (by omega)] at he
      exact False.elim (hoff _ (by omega) (he ▸ p.getVert_mem_support i))
    · rw [htail i (by omega), prependRay_prefix p g hj] at he
      exact False.elim (hoff _ (by omega) (he.symm ▸ p.getVert_mem_support j))
    · rw [htail i (by omega), htail j (by omega)] at he
      have := hg.injective he
      omega

/-- Join the positive tails of two rays by a finite path; the negative arm follows the first ray. -/
def lineThroughPath {a b : ℕ → ℤ × ℤ} {i j : ℕ}
    (p : squareLattice.Walk (a i) (b j)) : ℤ → ℤ × ℤ := fun n =>
  if n < 0 then a (i + n.natAbs)
  else if n ≤ p.length then p.getVert n.toNat else b (j + (n - p.length).toNat)

theorem lineThroughPath_neg {a b : ℕ → ℤ × ℤ} {i j : ℕ}
    (p : squareLattice.Walk (a i) (b j)) (n : ℕ) :
    lineThroughPath p (-(n : ℤ)) = a (i + n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, neg_zero, lineThroughPath, lt_self_iff_false, ite_false,
      Nat.cast_nonneg, ite_true, Int.toNat_zero, Walk.getVert_zero, add_zero]
  · rw [lineThroughPath, ite_eq_left (by omega)]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]

theorem lineThroughPath_pos {a b : ℕ → ℤ × ℤ} {i j : ℕ}
    (p : squareLattice.Walk (a i) (b j)) (n : ℕ) :
    lineThroughPath p ((p.length : ℤ) + n) = b (j + n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, add_zero, lineThroughPath, not_lt.mpr (Nat.cast_nonneg _),
      ite_false, le_refl, ite_true, Int.toNat_natCast, Walk.getVert_length]
  · rw [lineThroughPath, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [add_sub_cancel_left, Int.toNat_natCast]

theorem isLine_lineThroughPath {a b : ℕ → ℤ × ℤ} {i j : ℕ}
    (ha : Planar.IsRay squareLattice a) (hb : Planar.IsRay squareLattice b)
    (hab : ∀ m n, a m ≠ b n) {p : squareLattice.Walk (a i) (b j)} (hp : p.IsPath)
    (hA : ∀ k, k ≤ p.length → p.getVert k ∈ range a → k = 0)
    (hB : ∀ k, k ≤ p.length → p.getVert k ∈ range b → k = p.length) :
    IsLine squareLattice (lineThroughPath p) := by
  have hmid : ∀ n : ℤ, 0 ≤ n → n ≤ p.length → lineThroughPath p n = p.getVert n.toNat := by
    intro n hn hn'
    rw [lineThroughPath, ite_eq_right (by omega), ite_eq_left hn']
  have hneg : ∀ n : ℤ, n ≤ 0 → lineThroughPath p n = a (i + n.natAbs) := by
    intro n hn
    have h := lineThroughPath_neg p n.natAbs
    rwa [show -(n.natAbs : ℤ) = n by omega] at h
  have hpos : ∀ n : ℤ, (p.length : ℤ) ≤ n →
      lineThroughPath p n = b (j + (n - p.length).toNat) := by
    intro n hn
    have h := lineThroughPath_pos p (n - p.length).toNat
    rwa [show (p.length : ℤ) + ((n - p.length).toNat : ℤ) = n by omega] at h
  refine ⟨fun n => ?_, fun n m he => ?_⟩
  · by_cases hn : n < 0
    · rw [hneg n (by omega), hneg (n + 1) (by omega),
        show i + n.natAbs = i + (n + 1).natAbs + 1 by omega]
      exact (ha.adj _).symm
    · by_cases hn' : n < p.length
      · rw [hmid n (by omega) (by omega), hmid (n + 1) (by omega) (by omega),
          show (n + 1).toNat = n.toNat + 1 by omega]
        exact p.adj_getVert_succ (by omega)
      · rw [hpos n (by omega), hpos (n + 1) (by omega),
          show j + (n + 1 - p.length).toNat = j + (n - p.length).toNat + 1 by omega]
        exact hb.adj _
  · rcases (by omega : n < 0 ∨ (0 ≤ n ∧ n ≤ p.length) ∨ (p.length : ℤ) < n) with
      hn | ⟨hn, hn'⟩ | hn <;>
    rcases (by omega : m < 0 ∨ (0 ≤ m ∧ m ≤ p.length) ∨ (p.length : ℤ) < m) with
      hm | ⟨hm, hm'⟩ | hm
    · rw [hneg n hn.le, hneg m hm.le] at he
      have := ha.injective he
      omega
    · rw [hneg n hn.le, hmid m hm hm'] at he
      have hm0 := hA m.toNat (by omega) ⟨_, he⟩
      have hv : p.getVert m.toNat = a i := by rw [hm0, Walk.getVert_zero]
      have := ha.injective (he.trans hv)
      omega
    · rw [hneg n hn.le, hpos m hm.le] at he
      exact False.elim (hab _ _ he)
    · rw [hmid n hn hn', hneg m hm.le] at he
      have hn0 := hA n.toNat (by omega) ⟨_, he.symm⟩
      have hv : p.getVert n.toNat = a i := by rw [hn0, Walk.getVert_zero]
      have := ha.injective (he.symm.trans hv)
      omega
    · rw [hmid n hn hn', hmid m hm hm'] at he
      have := hp.getVert_injOn (show n.toNat ≤ p.length by omega)
        (show m.toNat ≤ p.length by omega) he
      omega
    · rw [hmid n hn hn', hpos m hm.le] at he
      have hnL := hB n.toNat (by omega) ⟨_, he.symm⟩
      have hv : p.getVert n.toNat = b j := by rw [hnL, Walk.getVert_length]
      have := hb.injective (he.symm.trans hv)
      omega
    · rw [hpos n hn.le, hneg m hm.le] at he
      exact False.elim (hab _ _ he.symm)
    · rw [hpos n hn.le, hmid m hm hm'] at he
      have hmL := hB m.toNat (by omega) ⟨_, he⟩
      have hv : p.getVert m.toNat = b j := by rw [hmL, Walk.getVert_length]
      have := hb.injective (he.trans hv)
      omega
    · rw [hpos n hn.le, hpos m hm.le] at he
      have := hb.injective he
      omega

end AhlbergHoffman.A2.PartA
