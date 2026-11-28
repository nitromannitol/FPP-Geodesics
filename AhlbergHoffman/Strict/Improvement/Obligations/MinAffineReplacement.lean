/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Monotonicity and single-replacement saving

Source: Part V, Section 9.1. Generic and deterministic. Condition off the bonds of the strip `S` (a finite index set `ι` of
weights `τ_i`). Expanding the price of the lower row, the minimum `L₋(τ)` over the (finitely many, labeled, simple)
candidate words `w` is `min_w (c_w + ∑_i mult_w(i) τ_i)`: `c_w` collects the fixed attachments and the weights outside `S`, and
`mult_w(i)` is the multiplicity of the bond `i` in the word `w`. With `L₊` fixed, `a > 0` (the paper takes `a = 16`),
`Δ = b_hi - ℓ > 0` and `f = min(2a + Δ, (L₊ + a - L₋)₊)`:
(i) each coordinatewise decrease of the weights can only increase `f` ("each replacement of a high weight by a draw in the
low interval can only increase `f`");
(ii) if `|L₊ - L₋| ≤ a`, `w` attains the minimum `L₋(τ)`, the bond `i` is traversed by `w` (`mult_w(i) ≥ 1`) and carries a high
weight `τ_i > b_hi`, then replacing `τ_i` by any `u ≤ ℓ` increases `f` by at least `Δ` ("the old word with both original
attachments still competes and saves at least `Δ`. The recomputed minimum saves at least as much relative to the old
minimum"), also when words tie.
It uses no other result of this library, and the proofs of the main theorems do not use it.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement

/-- Monotonicity and the single-replacement saving for the truncated price difference `f` (Part V, Section 9.1). -/
theorem minAffine_replacement {ι W : Type} [Fintype ι] [DecidableEq ι] [Finite W] [Nonempty W]
    (c : W → ℝ) (mult : W → ι → ℕ) (Lp a Δ bHi ℓ : ℝ) (ha : 0 < a) (hΔ : 0 < Δ) (hℓ : ℓ + Δ = bHi)
    (Lm f : (ι → ℝ) → ℝ)
    (hLm : ∀ τ, Lm τ = ⨅ w : W, (c w + ∑ i, (mult w i : ℝ) * τ i))
    (hf : ∀ τ, f τ = min (2 * a + Δ) (max (Lp + a - Lm τ) 0)) :
    (∀ τ τ' : ι → ℝ, (∀ i, τ' i ≤ τ i) → f τ ≤ f τ') ∧
    ∀ (τ : ι → ℝ) (w : W) (i : ι) (u : ℝ),
      c w + ∑ k, (mult w k : ℝ) * τ k = Lm τ → |Lp - Lm τ| ≤ a → 1 ≤ mult w i → bHi < τ i → u ≤ ℓ →
        f τ + Δ ≤ f (Function.update τ i u) := by
  classical
  have hle (τ : ι → ℝ) (w : W) :
      Lm τ ≤ c w + ∑ i, (mult w i : ℝ) * τ i := by
    rw [hLm]
    exact ciInf_le (Set.finite_range _).bddBelow w
  have hmono (τ τ' : ι → ℝ) (h : ∀ i, τ' i ≤ τ i) : Lm τ' ≤ Lm τ := by
    rw [hLm τ]
    apply le_ciInf
    intro w
    exact (hle τ' w).trans (add_le_add le_rfl
      (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _)))
  constructor
  · intro τ τ' h
    rw [hf τ, hf τ']
    exact min_le_min le_rfl (max_le_max (by linarith only [hmono τ τ' h]) le_rfl)
  · intro τ w i u hw habs hmult hhi hu
    have hdrop : Δ ≤ τ i - u := by linarith only [hℓ, hhi, hu]
    have hmult' : (1 : ℝ) ≤ mult w i := by exact_mod_cast hmult
    have hsave : Δ ≤ (mult w i : ℝ) * (τ i - u) :=
      hdrop.trans (le_mul_of_one_le_left (by linarith only [hΔ, hdrop]) hmult')
    have hsum :
        (∑ k, (mult w k : ℝ) * Function.update τ i u k) =
          (∑ k, (mult w k : ℝ) * τ k) - (mult w i : ℝ) * (τ i - u) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      have heq :
          (∑ k ∈ Finset.univ.erase i, (mult w k : ℝ) * Function.update τ i u k) =
            ∑ k ∈ Finset.univ.erase i, (mult w k : ℝ) * τ k := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [heq, Function.update_self]
      ring
    have hnew : Lm (Function.update τ i u) ≤ Lm τ - Δ := by
      have h := hle (Function.update τ i u) w
      rw [hsum] at h
      linarith only [h, hw, hsave]
    obtain ⟨hlo, hupper⟩ := abs_le.mp habs
    have hx0 : 0 ≤ Lp + a - Lm τ := by linarith only [hlo]
    have hxcap : Lp + a - Lm τ ≤ 2 * a + Δ := by
      by_cases hx : Lp + a - Lm τ ≤ a
      · exact hx.trans (by linarith only [ha, hΔ])
      · linarith only [hupper, hΔ]
    rw [hf τ, hf (Function.update τ i u), max_eq_left hx0, min_eq_right hxcap]
    apply le_min
    · linarith only [hupper]
    · exact (by linarith only [hnew] :
        Lp + a - Lm τ + Δ ≤ Lp + a - Lm (Function.update τ i u)).trans (le_max_left _ _)

end AhlbergHoffman.Strict.Improvement
