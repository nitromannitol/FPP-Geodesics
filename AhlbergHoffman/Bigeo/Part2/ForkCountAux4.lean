/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.ForkCountAux3

/-!
# Fork counting helpers: usable edges of a continuation

Continuing a bigeodesic from a vertex of `[-n-1, n+1]²` to its first exit from `(-2n, 2n)²`, the event
`U_n^edge` gives at least `n/4` weight-usable edges inside `[-2n, 2n]²`.
-/

@[expose] public section

open Filter AhlbergHoffman AhlbergHoffman.R418 AhlbergHoffman.Bigeo
open scoped NNReal

namespace AhlbergHoffman.Bigeo.Part2.ForkCount

theorem continuation {ω : Config} {b₀ : ℝ≥0} {n : ℕ} (hn : 2 ≤ n) (hU : ω ∈ usableBox b₀ n)
    {r : ℤ → ℤ × ℤ} (hinj : Function.Injective r) (hbig : IsBigeodesic ω r)
    (h1 : |(r 1).1| ≤ n + 1) (h2 : |(r 1).2| ≤ n + 1) :
    ∃ E : Finset Edge, n ≤ 4 * E.card ∧ ∀ e ∈ E, b₀ ≤ ω e ∧ Traverses r e ∧
      ∀ w ∈ (e : Sym2 (ℤ × ℤ)), |w.1| ≤ 2 * (n : ℤ) ∧ |w.2| ≤ 2 * (n : ℤ) ∧
        ∃ j : ℕ, w = r (1 + j) := by
  classical
  set g : ℕ → ℤ × ℤ := fun k => r (1 + k) with hgdef
  obtain ⟨hadj0, -⟩ := hbig 1
  have hadj : ∀ k, grid.Adj (g k) (g (k + 1)) := hadj0
  have hg0 : g 0 = r 1 := by simp [hgdef]
  have hginj : Function.Injective g := fun a b h => by
    have := hinj h
    omega
  have hex := exists_exit hginj (2 * (n : ℤ))
  set m := Nat.find hex with hm
  have hmspec : ¬ (|(g m).1| < 2 * (n : ℤ) ∧ |(g m).2| < 2 * (n : ℤ)) := Nat.find_spec hex
  have hinside : ∀ k < m, |(g k).1| < 2 * (n : ℤ) ∧ |(g k).2| < 2 * (n : ℤ) :=
    fun k hk => not_not.1 (Nat.find_min hex hk)
  have hn' : (n : ℤ) ≥ 2 := by exact_mod_cast hn
  have hm1 : 1 ≤ m := by
    by_contra hcon
    have h0 : m = 0 := by omega
    apply hmspec
    rw [h0, hg0]
    rw [abs_le] at h1 h2
    constructor <;> rw [abs_lt] <;> constructor <;> omega
  have hbm : |(g m).1| ≤ 2 * (n : ℤ) ∧ |(g m).2| ≤ 2 * (n : ℤ) := by
    obtain ⟨a1, a2⟩ := adj_coords (hadj (m - 1))
    obtain ⟨b1, b2⟩ := hinside (m - 1) (by omega)
    have e : m - 1 + 1 = m := by omega
    rw [e] at a1 a2
    rw [abs_le] at a1 a2
    rw [abs_lt] at b1 b2
    refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> omega
  have hmlen : n ≤ 2 * m := by
    obtain ⟨c1, c2⟩ := coord_le hadj m
    rw [hg0] at c1 c2
    rw [abs_le] at c1 c2 h1 h2
    rw [not_and_or, not_lt, not_lt] at hmspec
    rcases hmspec with h | h
    · rcases le_abs'.1 h with h | h <;> omega
    · rcases le_abs'.1 h with h | h <;> omega
  set W := Glue.rayPrefix g hadj m with hW
  have hpath : W.IsPath := isPath_rayPrefix hadj hginj m
  have hlen : W.length = m := Glue.length_rayPrefix g hadj m
  have hcount := hU (g 0) (by rw [hg0]; rw [abs_le] at h1 ⊢; omega) (by rw [hg0]; rw [abs_le] at h2 ⊢; omega)
    (g m) W hpath (by rw [hlen]; exact hmlen)
  rw [hlen] at hcount
  let pr : grid.Dart → Bool := fun d => decide (b₀ ≤ ω ⟨d.edge, d.edge_mem⟩)
  let L := W.darts.filter pr
  have hnodup : (L.map fun d => (⟨d.edge, d.edge_mem⟩ : Edge)).Nodup := by
    have h0 : W.edges.Nodup := hpath.isTrail.edges_nodup
    have h3 : (L.map SimpleGraph.Dart.edge).Nodup :=
      h0.sublist ((List.filter_sublist).map _)
    refine List.Nodup.of_map Subtype.val ?_
    simpa [List.map_map, Function.comp_def] using h3
  refine ⟨(L.map fun d => (⟨d.edge, d.edge_mem⟩ : Edge)).toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hnodup, List.length_map]
    have : usableCount ω b₀ W = L.length := by
      simp only [usableCount, L, pr]
      rw [List.countP_eq_length_filter]
    omega
  · intro e he
    obtain ⟨d, hdL, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 he)
    obtain ⟨hdW, hpd⟩ := List.mem_filter.1 hdL
    rw [hW, darts_rayPrefix] at hdW
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hdW
    have hjm : j < m := List.mem_range.1 hj
    simp only [pr, decide_eq_true_eq] at hpd
    refine ⟨hpd, ⟨1 + j, ?_⟩, ?_⟩
    · simp [hgdef, SimpleGraph.Dart.edge]
      left; exact congrArg r (by omega)
    · intro w hw
      have hk : ∀ k ≤ m, |(g k).1| ≤ 2 * (n : ℤ) ∧ |(g k).2| ≤ 2 * (n : ℤ) := by
        intro k hk
        rcases hk.lt_or_eq with hk | rfl
        · exact ⟨(hinside k hk).1.le, (hinside k hk).2.le⟩
        · exact hbm
      have hw' : w = g j ∨ w = g (j + 1) := by
        have : w ∈ s(g j, g (j + 1)) := hw
        simpa [Sym2.mem_iff] using this
      rcases hw' with rfl | rfl
      · exact ⟨(hk j hjm.le).1, (hk j hjm.le).2, j, rfl⟩
      · exact ⟨(hk (j + 1) hjm).1, (hk (j + 1) hjm).2, j + 1, by simp [hgdef]⟩
end AhlbergHoffman.Bigeo.Part2.ForkCount
