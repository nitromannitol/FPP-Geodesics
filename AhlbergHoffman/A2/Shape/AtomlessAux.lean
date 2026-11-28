/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.MomentsAux

/-!
# Helper for atomless weights

The translates `e + (k, 0)`, `k ∈ ℕ`, of an edge `e` are pairwise distinct; by one-edge
no-ties two of them carry the same weight `s` only on a null set, and by stationarity each has
`P(ω_{e + (k, 0)} = s) = P(ω_e = s)`. Hence `N P(ω_e = s) = P(⋃_{k < N} {ω_{e + (k,0)} = s}) ≤ 1`
for every `N`, so `P(ω_e = s) = 0`.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- If `N x ≤ 1` for every `N`, then `x = 0`. -/
theorem ennreal_eq_zero_of_forall_natCast_mul_le_one {x : ℝ≥0∞} (h : ∀ N : ℕ, (N : ℝ≥0∞) * x ≤ 1) :
    x = 0 := by
  by_contra hx
  have htop : (⊤ : ℝ≥0∞) * x ≤ 1 := by
    rw [← ENNReal.iSup_natCast, ENNReal.iSup_mul]
    exact iSup_le h
  rw [ENNReal.top_mul hx] at htop
  exact ENNReal.top_ne_one (le_antisymm htop le_top)

/-- Atomless weights under translation invariance and no ties. -/
theorem measure_weight_eq_zero' {P : Measure Config} [IsProbabilityMeasure P]
    (hinv : IsTranslationInvariant P) (hties : HasNoTies P) (e : Edge) (s : ℝ≥0) :
    P {ω | ω e = s} = 0 := by
  obtain ⟨z, hz⟩ := e
  induction z using Sym2.ind with
  | _ a b =>
  have hab : grid.Adj a b := hz
  set v : ℕ → ℤ × ℤ := fun k => ((k : ℤ), 0) with hv
  have hadj : ∀ k, grid.Adj (a + v k) (b + v k) := fun k =>
    (gridTranslate (v k)).map_adj_iff.2 hab
  set ek : ℕ → Edge := fun k => ⟨s(a + v k, b + v k), hadj k⟩ with hek
  set A : ℕ → Set Config := fun k => {ω | ω (ek k) = s} with hA
  have hAm : ∀ k, MeasurableSet (A k) := fun k =>
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have hAk : ∀ k, P (A k) = P {ω | ω ⟨s(a, b), hz⟩ = s} := by
    intro k
    have h : A k = latticeShift (v k) ⁻¹' {ω | ω ⟨s(a, b), hz⟩ = s} := by
      ext ω
      rfl
    rw [h, (hinv (v k)).measure_preimage
      (measurableSet_eq_fun (measurable_pi_apply _) measurable_const).nullMeasurableSet]
  have hne : ∀ k k', k ≠ k' → (s(a + v k, b + v k) : Sym2 (ℤ × ℤ)) ≠ s(a + v k', b + v k') := by
    intro k k' hkk' h
    rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
    · have := congrArg Prod.fst h1
      simp only [Prod.fst_add, hv, add_right_inj, Nat.cast_inj] at this
      exact hkk' this
    · have h3 := congrArg Prod.fst h1
      have h4 := congrArg Prod.fst h2
      simp only [Prod.fst_add, hv] at h3 h4
      have : (k : ℤ) = k' := by linarith
      exact hkk' (by exact_mod_cast this)
  have hdisj : ∀ k k', k ≠ k' → P (A k ∩ A k') = 0 := by
    intro k k' hkk'
    refine measure_mono_null ?_ (hties _ _ _ _ (hadj k).toWalk (hadj k').toWalk
      (hadj k).isPath_toWalk (hadj k').isPath_toWalk ?_)
    · rintro ω ⟨h1, h2⟩
      simp only [mem_ofPred_eq, SimpleGraph.Adj.toWalk, Shape.walkCost_cons, Shape.walkCost_nil,
        add_zero]
      exact h1.trans h2.symm
    · intro h
      have hmem : s(a + v k, b + v k) ∈ {e | e ∈ ((hadj k).toWalk).edges} := by
        simp [SimpleGraph.Adj.toWalk]
      rw [h] at hmem
      simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false, mem_ofPred_eq] at hmem
      exact hne k k' hkk' hmem
  have hsum : ∀ N : ℕ, (N : ℝ≥0∞) * P {ω | ω ⟨s(a, b), hz⟩ = s} ≤ 1 := by
    intro N
    have hU : P (⋃ k ∈ Finset.range N, A k) = ∑ k ∈ Finset.range N, P (A k) :=
      measure_biUnion_finset₀ (fun k _ k' _ hkk' => hdisj k k' hkk')
        (fun k _ => (hAm k).nullMeasurableSet)
    simp only [hAk, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hU
    rw [← hU]
    exact prob_le_one
  exact ennreal_eq_zero_of_forall_natCast_mul_le_one hsum

end AhlbergHoffman.A2
