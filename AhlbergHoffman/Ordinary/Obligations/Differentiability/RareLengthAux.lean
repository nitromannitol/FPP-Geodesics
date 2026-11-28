/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Nat.Find

/-!
# Helper lemmas for the first rare length

Source: Part I, (L1) and Sections 4 and 5 ("the first length `L(s)` with
`P(E(s, L)) ≤ q₀`", "infinitely many pairs of scales").

The statements here only use two properties of the probabilities `f s n = P(E(s, n))`: that `f s (s ^ 3) → 0`
(long crossings are rare) and that `f s n > q` uniformly in `1 ≤ n ≤ C s` for large `s` (short crossings are likely).
From these the first length `L(s) = min {n ≥ 1 : f s n ≤ q}` is built, it is shown to satisfy `L(s)/s → ∞`, and a
pigeonhole argument along the scales `B^j` shows that `L (B^j) ≤ B^4 L (B^(j-1))` infinitely often.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace AhlbergHoffman.Ordinary.RareLengthAux

/-- **Pairs of scales** (Part I, Section 5). If `1 ≤ L s ≤ s ^ 3` for all `s ≥ s₁`, then for every base `B ≥ 2` the
inequality `L (B^j) ≤ B^4 L (B^(j-1))` holds for infinitely many `j`: otherwise `L (B^(m+k)) ≥ B^(4k)` for all `k`,
contradicting `L (B^(m+k)) ≤ B^(3(m+k))` for `k = 3m + 1`. -/
theorem frequently_le_mul_pred (L : ℕ → ℕ) (s₁ : ℕ) (hpos : ∀ s : ℕ, s₁ ≤ s → 1 ≤ L s)
    (hcube : ∀ s : ℕ, s₁ ≤ s → L s ≤ s ^ 3) (B : ℕ) (hB : 2 ≤ B) :
    ∃ᶠ j : ℕ in atTop, L (B ^ j) ≤ B ^ 4 * L (B ^ (j - 1)) := by
  by_contra hcon
  rw [Filter.not_frequently] at hcon
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.1 hcon
  have hB1 : 1 < B := by omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, j₀ ≤ m ∧ s₁ < m := ⟨max j₀ (s₁ + 1), le_max_left _ _, by omega⟩
  have hge : ∀ k : ℕ, s₁ ≤ B ^ (m + k) := fun k =>
    ((by omega : s₁ ≤ m + k).trans (Nat.lt_pow_self hB1).le)
  have hlow : ∀ k : ℕ, B ^ (4 * k) ≤ L (B ^ (m + k)) := by
    intro k
    induction k with
    | zero => simpa using hpos _ (hge 0)
    | succ k ih =>
      have h1 := hj₀ (m + (k + 1)) (by omega)
      rw [not_le] at h1
      have e : m + (k + 1) - 1 = m + k := by omega
      rw [e] at h1
      calc B ^ (4 * (k + 1)) = B ^ 4 * B ^ (4 * k) := by ring
        _ ≤ B ^ 4 * L (B ^ (m + k)) := Nat.mul_le_mul_left _ ih
        _ ≤ L (B ^ (m + (k + 1))) := h1.le
  have hup : ∀ k : ℕ, L (B ^ (m + k)) ≤ B ^ (3 * (m + k)) := fun k => by
    have := hcube (B ^ (m + k)) (hge k)
    rwa [← pow_mul, mul_comm] at this
  have h := (hlow (3 * m + 1)).trans (hup (3 * m + 1))
  have h2 := (Nat.pow_le_pow_iff_right hB1).1 h
  omega

/-- **The first rare length** (Part I, Section 4 and (L1)). If `f s (s ^ 3) → 0` and `f s n > q > 0` uniformly in
`1 ≤ n ≤ C s` for large `s` (every `C`), then there are lengths `L s` for large `s`, namely the first `n ≥ 1` with
`f s n ≤ q`, with `L s ≤ s ^ 3`, `L s / s → ∞`, and infinitely many pairs of scales `L (B^j) ≤ B^4 L (B^(j-1))`. -/
theorem exists_firstLength (f : ℕ → ℕ → ℝ≥0∞) (q : ℝ≥0∞) (hq0 : 0 < q)
    (hlong : Tendsto (fun s : ℕ => f s (s ^ 3)) atTop (𝓝 0))
    (hshort : ∀ C : ℝ, ∃ s₀ : ℕ, ∀ s n : ℕ, s₀ ≤ s → 1 ≤ n → (n : ℝ) ≤ C * s → q < f s n) :
    ∃ (L : ℕ → ℕ) (s₁ : ℕ),
      (∀ s : ℕ, s₁ ≤ s → 1 ≤ L s ∧ L s ≤ s ^ 3 ∧ f s (L s) ≤ q ∧
        ∀ n : ℕ, 1 ≤ n → n < L s → q < f s n) ∧
      Tendsto (fun s : ℕ => (L s : ℝ) / s) atTop atTop ∧
      ∀ B : ℕ, 2 ≤ B → ∃ᶠ j : ℕ in atTop, L (B ^ j) ≤ B ^ 4 * L (B ^ (j - 1)) := by
  classical
  obtain ⟨s₂, hs₂⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 hlong).2 q hq0)
  have hex : ∀ s : ℕ, max s₂ 1 ≤ s → ∃ n : ℕ, 1 ≤ n ∧ f s n ≤ q := fun s hs =>
    ⟨s ^ 3, Nat.one_le_pow _ _ (by omega), (hs₂ s (by omega)).le⟩
  have key : ∀ s : ℕ, ∃ l : ℕ, max s₂ 1 ≤ s →
      1 ≤ l ∧ l ≤ s ^ 3 ∧ f s l ≤ q ∧ ∀ n : ℕ, 1 ≤ n → n < l → q < f s n := by
    intro s
    by_cases hs : max s₂ 1 ≤ s
    · have h := hex s hs
      refine ⟨Nat.find h, fun _ => ⟨(Nat.find_spec h).1, Nat.find_min' h ⟨Nat.one_le_pow _ _ (by omega),
        (hs₂ s (by omega)).le⟩, (Nat.find_spec h).2, fun n hn1 hn => ?_⟩⟩
      by_contra hcon
      exact Nat.find_min h hn ⟨hn1, not_lt.1 hcon⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose L hL using key
  refine ⟨L, max s₂ 1, hL, ?_, fun B hB => frequently_le_mul_pred L (max s₂ 1)
    (fun s hs => (hL s hs).1) (fun s hs => (hL s hs).2.1) B hB⟩
  rw [tendsto_atTop]
  intro C
  obtain ⟨s₀, hs₀⟩ := hshort C
  filter_upwards [eventually_ge_atTop (max s₀ (max s₂ 1))] with s hs
  have hs1 : max s₂ 1 ≤ s := (le_max_right _ _).trans hs
  have hspos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  rw [le_div_iff₀ hspos]
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨h1, -, hf, -⟩ := hL s hs1
  exact absurd hf (not_le.2 (hs₀ s (L s) ((le_max_left _ _).trans hs) h1 hlt.le))

end AhlbergHoffman.Ordinary.RareLengthAux
