/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Filter.Basic

/-!
# Label budget helpers: the counting argument

The deterministic counting step of the label budget bound: if `m_N`
sites among `0, …, N` are marked and the gain bound holds between consecutive marks, then
`b (m_N - 1) ≤ a_{first} - a_{last}`, and with `a_m = -v m + e_m`, `e_m = o(m)`, one gets
`b m_N ≤ (v + ε) N + C` for every `ε > 0` and a constant `C`.
-/

@[expose] public section

open Filter Finset

namespace AhlbergHoffman.Bigeo.Part2.LabelBudget

/-- The number of marked indices among `0, …, N`. -/
noncomputable def cnt (M : ℤ → Prop) (N : ℕ) : ℕ :=
  open Classical in ((range (N + 1)).filter fun m : ℕ => M (m : ℤ)).card

theorem cnt_succ (M : ℤ → Prop) (N : ℕ) :
    cnt M (N + 1) = cnt M N + (open Classical in if M ((N + 1 : ℕ) : ℤ) then 1 else 0) := by
  classical
  unfold cnt
  rw [range_add_one (n := N + 1), filter_insert]
  by_cases h : M ((N + 1 : ℕ) : ℤ)
  · simp only [h, ite_true]
    rw [card_insert_of_notMem]
    simp
  · simp only [h, ite_false, add_zero]

theorem cnt_zero (M : ℤ → Prop) :
    cnt M 0 = (open Classical in if M 0 then 1 else 0) := by
  classical
  unfold cnt
  by_cases h : M 0 <;> simp [Finset.filter_singleton, h]

/-- Telescoping over consecutive marks. -/
theorem telescope (M : ℤ → Prop) (a : ℤ → ℝ) (b : ℝ)
    (hcons : ∀ m m' : ℤ, m < m' → M m → M m' → (∀ i : ℤ, m < i → i < m' → ¬ M i) →
      b ≤ a m - a m') (N : ℕ) (hN : cnt M N ≠ 0) :
    ∃ f L : ℕ, f ≤ L ∧ L ≤ N ∧ M f ∧ M L ∧ (∀ i : ℕ, L < i → i ≤ N → ¬ M i) ∧
      b * ((cnt M N : ℝ) - 1) ≤ a f - a L := by
  classical
  induction N with
  | zero =>
    rw [cnt_zero] at hN ⊢
    by_cases h : M 0
    · refine ⟨0, 0, le_rfl, le_rfl, h, h, fun i hi hi' => by omega, ?_⟩
      simp only [h, ite_true]; norm_num
    · simp only [h, ite_false] at hN; exact absurd rfl hN
  | succ N ih =>
    by_cases hM : M ((N + 1 : ℕ) : ℤ)
    · by_cases hc : cnt M N = 0
      · refine ⟨N + 1, N + 1, le_rfl, le_rfl, hM, hM, fun i hi hi' => by omega, ?_⟩
        rw [cnt_succ, hc]
        simp only [hM, ite_true]; norm_num
      · obtain ⟨f, L, hfL, hLN, hf, hL, hnone, hb⟩ := ih hc
        refine ⟨f, N + 1, by omega, le_rfl, hf, hM, fun i hi hi' => by omega, ?_⟩
        have h1 : b ≤ a (L : ℤ) - a ((N + 1 : ℕ) : ℤ) := by
          refine hcons _ _ (by push_cast; omega) hL hM fun i hi hi' => ?_
          lift i to ℕ using (by omega)
          exact hnone i (by omega) (by omega)
        rw [cnt_succ]
        simp only [hM, ite_true]
        push_cast at h1 ⊢
        nlinarith
    · rw [cnt_succ] at hN ⊢
      simp only [hM, ite_false, add_zero] at hN ⊢
      obtain ⟨f, L, hfL, hLN, hf, hL, hnone, hb⟩ := ih hN
      refine ⟨f, L, hfL, by omega, hf, hL, fun i hi hi' => ?_, hb⟩
      by_cases hi'' : i = N + 1
      · subst hi''; exact hM
      · exact hnone i hi (by omega)

/-- `e_m = o(m)` gives a uniform bound `|e_m| ≤ ε N + C` for `m ≤ N`. -/
theorem uniform_of_isLittleO (e : ℕ → ℝ) (he : ∀ ε > 0, ∀ᶠ m : ℕ in atTop, |e m| ≤ ε * m)
    (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ N m : ℕ, m ≤ N → |e m| ≤ ε * N + C := by
  obtain ⟨M0, hM0⟩ := eventually_atTop.1 (he ε hε)
  refine ⟨∑ m ∈ range M0, |e m|, sum_nonneg fun _ _ => abs_nonneg _, fun N m hm => ?_⟩
  have hs : 0 ≤ ∑ m ∈ range M0, |e m| := sum_nonneg fun _ _ => abs_nonneg _
  by_cases h : M0 ≤ m
  · have := hM0 m h
    have : ε * m ≤ ε * N := by gcongr
    linarith
  · have h1 : |e m| ≤ ∑ m ∈ range M0, |e m| :=
      single_le_sum (f := fun m => |e m|) (fun _ _ => abs_nonneg _) (mem_range.2 (by omega))
    have : 0 ≤ ε * N := by positivity
    linarith

/-- The counting bound: `b m_N ≤ (v + ε) N + C`. -/
theorem count_bound (M : ℤ → Prop) (a : ℤ → ℝ) (b v : ℝ) (hb : 0 < b) (hv : 0 ≤ v)
    (hcons : ∀ m m' : ℤ, m < m' → M m → M m' → (∀ i : ℤ, m < i → i < m' → ¬ M i) →
      b ≤ a m - a m')
    (he : ∀ ε > 0, ∀ᶠ m : ℕ in atTop, |a m + v * m| ≤ ε * m) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ N : ℕ, b * (cnt M N : ℝ) ≤ (v + ε) * N + C := by
  obtain ⟨C', hC', hC⟩ := uniform_of_isLittleO (fun m : ℕ => a m + v * m) he (ε / 2) (by positivity)
  refine ⟨b + 2 * C', fun N => ?_⟩
  by_cases h0 : cnt M N = 0
  · rw [h0]
    have : 0 ≤ (v + ε) * N := by positivity
    simp only [Nat.cast_zero, mul_zero]
    linarith
  · obtain ⟨f, L, hfL, hLN, -, -, -, hb'⟩ := telescope M a b hcons N h0
    have h1 := hC N f (by omega)
    have h2 := hC N L hLN
    rw [abs_le] at h1 h2
    have hfN : (f : ℝ) ≤ L := by exact_mod_cast hfL
    have hLN' : (L : ℝ) ≤ N := by exact_mod_cast hLN
    have hf0 : (0 : ℝ) ≤ f := by positivity
    have : v * (L - f) ≤ v * N := by
      apply mul_le_mul_of_nonneg_left _ hv; linarith
    nlinarith
end AhlbergHoffman.Bigeo.Part2.LabelBudget
