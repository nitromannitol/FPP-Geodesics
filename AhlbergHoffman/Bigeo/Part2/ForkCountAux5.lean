/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.ForkCountAux
public import AhlbergHoffman.Bigeo.Part2.ForkCountAux4

/-!
# Fork counting helpers: usable edges credited to one label

A tree of truncated bigeodesic rays with at least `|S|` leaves, each continued to the box boundary, credits
`(n/4)|S|` distinct usable edges to the common label `ρ`.
-/

@[expose] public section

open Filter AhlbergHoffman AhlbergHoffman.R418 AhlbergHoffman.Bigeo
open scoped NNReal

namespace AhlbergHoffman.Bigeo.Part2.ForkCount

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem credit_edges (J : Chart μ D₀) {ω : Config} {b₀ : ℝ≥0} {n : ℕ} (hn : 2 ≤ n)
    (hU : ω ∈ usableBox b₀ n) {ρ : Plane →L[ℝ] ℝ} (hρ : ρ ∈ J.arc)
    {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq (ℤ × ℤ)] {a : ι → ℕ → ℤ × ℤ} {K : ι → ℕ}
    {o : ℤ × ℤ} (hT : TreeData a o) (r : ι → ℤ → ℤ × ℤ) (hr : ∀ i, Function.Injective (r i))
    (hbig : ∀ i, IsBigeodesic ω (r i)) (hlin : ∀ i, BusemannLinearTo ω (upperArm (r i)) ρ)
    (hrel : ∀ i (j : ℕ), a i (K i + j) = r i (1 + j))
    (hbox : ∀ i, |(r i 1).1| ≤ n + 1 ∧ |(r i 1).2| ≤ n + 1) (S : Finset (ℤ × ℤ))
    (hS : ∀ s ∈ S, s ∈ verts a K ∧ ∃ u u', u ≠ u' ∧ Child a K u s ∧ Child a K u' s) :
    ∃ E : Finset Edge, n * S.card ≤ 4 * E.card ∧ ∀ e ∈ E, b₀ ≤ ω e ∧
      (∀ w ∈ (e : Sym2 (ℤ × ℤ)), |w.1| ≤ 2 * (n : ℤ) ∧ |w.2| ≤ 2 * (n : ℤ)) ∧
      ρ ∈ edgeLabels J ω e := by
  classical
  have hcount := hT.leaf_count S hS
  have hleaf : ∀ ℓ ∈ leaves a K, ∃ i, a i (K i) = ℓ := fun ℓ hℓ => exists_of_mem_leaves hℓ
  choose! idx hidx using hleaf
  have hcont : ∀ ℓ ∈ leaves a K, ∃ E : Finset Edge, n ≤ 4 * E.card ∧ ∀ e ∈ E, b₀ ≤ ω e ∧
      Traverses (r (idx ℓ)) e ∧ ∀ w ∈ (e : Sym2 (ℤ × ℤ)), |w.1| ≤ 2 * (n : ℤ) ∧
        |w.2| ≤ 2 * (n : ℤ) ∧ ∃ j : ℕ, w = r (idx ℓ) (1 + j) := fun ℓ hℓ =>
    continuation hn hU (hr _) (hbig _) (hbox _).1 (hbox _).2
  choose! Ef hEf1 hEf2 using hcont
  refine ⟨(leaves a K).biUnion Ef, ?_, ?_⟩
  · rw [Finset.card_biUnion]
    · calc n * S.card ≤ n * (leaves a K).card := Nat.mul_le_mul_left _ (by omega)
        _ = ∑ ℓ ∈ leaves a K, n := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ ℓ ∈ leaves a K, 4 * (Ef ℓ).card := Finset.sum_le_sum fun ℓ hℓ => hEf1 ℓ hℓ
        _ = 4 * ∑ ℓ ∈ leaves a K, (Ef ℓ).card := by rw [Finset.mul_sum]
    · intro ℓ hℓ ℓ' hℓ' hne
      show Disjoint (Ef ℓ) (Ef ℓ')
      rw [Finset.disjoint_left]
      intro e he he'
      obtain ⟨-, -, hw⟩ := hEf2 ℓ hℓ e he
      obtain ⟨-, -, hw'⟩ := hEf2 ℓ' hℓ' e he'
      obtain ⟨w, hwe⟩ : ∃ w, w ∈ (e : Sym2 (ℤ × ℤ)) := by
        induction (e : Sym2 (ℤ × ℤ)) using Sym2.ind with
        | h x y => exact ⟨x, Sym2.mem_mk_left x y⟩
      obtain ⟨-, -, j, hj⟩ := hw w hwe
      obtain ⟨-, -, j', hj'⟩ := hw' w hwe
      have e1 : a (idx ℓ) (K (idx ℓ) + j) = a (idx ℓ') (K (idx ℓ') + j') := by
        rw [hrel, hrel, ← hj, ← hj']
      have hl1 : a (idx ℓ) (K (idx ℓ)) ∈ leaves a K := by rw [hidx ℓ hℓ]; exact hℓ
      have hl2 : a (idx ℓ') (K (idx ℓ')) ∈ leaves a K := by rw [hidx ℓ' hℓ']; exact hℓ'
      have := hT.leaf_eq hl1 hl2 (Nat.le_add_right _ _) (Nat.le_add_right _ _) e1
      rw [hidx ℓ hℓ, hidx ℓ' hℓ'] at this
      exact hne this
  · intro e he
    obtain ⟨ℓ, hℓ, heE⟩ := Finset.mem_biUnion.1 he
    obtain ⟨h1, h2, h3⟩ := hEf2 ℓ hℓ e heE
    exact ⟨h1, fun w hw => ⟨(h3 w hw).1, (h3 w hw).2.1⟩,
      ⟨hρ, r (idx ℓ), hr _, hbig _, h2, hlin _⟩⟩

end AhlbergHoffman.Bigeo.Part2.ForkCount
