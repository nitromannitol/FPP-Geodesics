/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics

/-!
# Flow-value measurability, split-mass lower bound and cut-mass increments (sub-lemmas S6, S9)
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal unitInterval

namespace AhlbergHoffman.A2.PartD

open scoped Classical

private theorem s6s9_flowAlong_fixed (u x y : ℤ × ℤ) :
    Measurable fun φ : FlowSpace =>
      if h : grid.Adj x y then ((φ u ⟨(x, y), h⟩ : unitInterval) : ℝ) else 0 := by
  by_cases h : grid.Adj x y
  · simp only [h, dite_true]
    exact measurable_subtype_coe.comp
      ((measurable_pi_apply (⟨(x, y), h⟩ : DirEdge)).comp (measurable_pi_apply u))
  · simp only [h, dite_false]
    exact measurable_const

theorem measurable_edgeValue_comp {α : Type*} [MeasurableSpace α] {G : α → ℕ → ℤ × ℤ}
    (hG : ∀ k, Measurable fun a => G a k) (u : ℤ × ℤ) (n : ℕ) :
    Measurable fun p : α × FlowSpace =>
      if h : grid.Adj (G p.1 (n - 1)) (G p.1 n) then (p.2 u ⟨(G p.1 (n - 1), G p.1 n), h⟩ : ℝ) else 0 := by
  have hF : Measurable fun q : ((ℤ × ℤ) × (ℤ × ℤ)) × FlowSpace =>
      if h : grid.Adj q.1.1 q.1.2 then ((q.2 u ⟨(q.1.1, q.1.2), h⟩ : unitInterval) : ℝ) else 0 :=
    measurable_from_prod_countable_right fun xy => s6s9_flowAlong_fixed u xy.1 xy.2
  have hm : Measurable fun p : α × FlowSpace => ((G p.1 (n - 1), G p.1 n), p.2) :=
    (((hG (n - 1)).comp measurable_fst).prodMk ((hG n).comp measurable_fst)).prodMk measurable_snd
  exact hF.comp hm

private theorem s6s9_adj {ω : Config} {u y : ℤ × ℤ} {Q : List (ℤ × ℤ)}
    (h : (cyl ω u (Q ++ [y])).Nonempty) : grid.Adj (Q.getLastD u) y := by
  obtain ⟨g, hg, hpre⟩ := h
  have hy : g (Q.length + 1) = y := by simpa using hpre Q.length (by simp)
  have hl : g Q.length = Q.getLastD u := by
    rcases List.eq_nil_or_concat Q with rfl | ⟨L, b, rfl⟩
    · simpa using hg.1
    · have := hpre L.length (by simp)
      simpa using this
  have := hg.2.1 Q.length
  rwa [hy, hl] at this

private theorem s6s9_nbr_sub (x : ℤ × ℤ) : grid.neighborSet x ⊆
      (({x + (1, 0), x + (0, 1), x - (1, 0), x - (0, 1)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    intro v hv
    change grid.Adj x v at hv
    change x ≠ v ∧
      ((v = x + (1, 0) ∨ v = x + (0, 1)) ∨ (x = v + (1, 0) ∨ x = v + (0, 1))) at hv
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
    rcases hv.2 with h | h
    · rcases h with h | h
      · simp [h]
      · simp [h]
    · rcases h with h | h
      · right; right; left; rw [h]; simp
      · right; right; right; rw [h]; simp

theorem inv_four_pow_le_splitMass (ω : Config) (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (hQ : (cyl ω v Q).Nonempty) :
    (4 : ℝ≥0∞)⁻¹ ^ Q.length ≤ splitMass ω v Q hQ := by
  unfold splitMass
  have e : (4 : ℝ≥0∞)⁻¹ ^ Q.length = ∏ j ∈ Finset.range Q.length, (4 : ℝ≥0∞)⁻¹ := by simp
  rw [e]
  gcongr with j hj
  have hc : childCount ω v (Q.take j) ≤ 4 := by
    unfold childCount
    refine le_trans (Set.ncard_le_ncard (fun y hy => s6s9_nbr_sub ((Q.take j).getLastD v)
      (s6s9_adj hy)) (Finset.finite_toSet _)) ?_
    rw [Set.ncard_coe_finset]
    exact Finset.card_le_four
  exact_mod_cast hc

end AhlbergHoffman.A2.PartD
