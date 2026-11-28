/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Obligations.Order.MonotoneVariationAux

/-!
# Removing repeats from a monotone chart

For a real chart `f` on the indices that is monotone, and a sequence `a` that depends only on the
value of `f`, the consecutive variation of `a` over `0, …, N` equals the consecutive variation along
a list of indices on which `f` is strictly increasing. Combined with the counterclockwise estimate
of `MonotoneVariationAux`, this gives the pathwise bound `4 T(x, y)` for the partial sums.
-/

public section

open Finset

namespace AhlbergHoffman.A2.Prescribed

/-- Block compression: the variation of `a` up to `N` is the variation along a list `p 0, …, p m`
on which the monotone chart `f` is strictly increasing. -/
theorem monotoneVariation_compress {f a : ℕ → ℝ} (hf : Monotone f)
    (ha : ∀ i j, f i = f j → a i = a j) (N : ℕ) :
    ∃ (m : ℕ) (p : ℕ → ℕ), (∀ j₁ j₂, j₁ < j₂ → j₂ ≤ m → f (p j₁) < f (p j₂)) ∧
      ∑ i ∈ range N, |a (i + 1) - a i| = ∑ j ∈ range m, |a (p (j + 1)) - a (p j)| := by
  have key : ∀ N : ℕ, ∃ (m : ℕ) (p : ℕ → ℕ), f (p m) = f N ∧
      (∀ j₁ j₂, j₁ < j₂ → j₂ ≤ m → f (p j₁) < f (p j₂)) ∧
      ∑ i ∈ range N, |a (i + 1) - a i| = ∑ j ∈ range m, |a (p (j + 1)) - a (p j)| := by
    intro N
    induction N with
    | zero =>
      refine ⟨0, fun _ => 0, rfl, fun j₁ j₂ h1 h2 => by omega, by simp⟩
    | succ N ih =>
      obtain ⟨m, p, hpm, hstrict, hsum⟩ := ih
      by_cases h : f (N + 1) = f N
      · refine ⟨m, p, hpm.trans h.symm, hstrict, ?_⟩
        rw [Finset.sum_range_succ, hsum, ha _ _ h]
        simp
      · have hlt : f N < f (N + 1) := lt_of_le_of_ne (hf (Nat.le_succ N)) (Ne.symm h)
        refine ⟨m + 1, fun j => if j ≤ m then p j else N + 1, ?_, ?_, ?_⟩
        · simp
        · intro j₁ j₂ h1 h2
          by_cases hj2 : j₂ ≤ m
          · have hj1 : j₁ ≤ m := by omega
            simp only [hj1, hj2, ite_true]
            exact hstrict j₁ j₂ h1 hj2
          · have hj2' : j₂ = m + 1 := by omega
            have hj1 : j₁ ≤ m := by omega
            simp only [hj1, hj2, ite_true, ite_false]
            calc f (p j₁) ≤ f (p m) := by
                  rcases Nat.lt_or_ge j₁ m with hjm | hjm
                  · exact (hstrict j₁ m hjm le_rfl).le
                  · rw [show j₁ = m by omega]
              _ = f N := hpm
              _ < f (N + 1) := hlt
        · rw [Finset.sum_range_succ, hsum, Finset.sum_range_succ]
          have hcongr : ∑ j ∈ range m, |a ((fun j => if j ≤ m then p j else N + 1) (j + 1)) -
              a ((fun j => if j ≤ m then p j else N + 1) j)| =
              ∑ j ∈ range m, |a (p (j + 1)) - a (p j)| := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj' : j < m := Finset.mem_range.mp hj
            have h1 : j + 1 ≤ m := by omega
            have h2 : j ≤ m := by omega
            simp only [h1, h2, ite_true]
          rw [hcongr]
          have hm1 : ¬ (m + 1 ≤ m) := by omega
          simp only [hm1, ite_false, le_refl, ite_true]
          rw [ha (p m) N hpm]
  obtain ⟨m, p, -, hstrict, hsum⟩ := key N
  exact ⟨m, p, hstrict, hsum⟩

/-- **Pathwise variation along a monotone or antitone chart.** On the metric event, let `f` be a
monotone or antitone real chart of the rays `g n` whose level sets carry equal Busemann functions and
such that `f i < f j < f l` puts the ends of `g i, g j, g l` in counterclockwise order. Then every
partial sum `∑_{i < N} |B (i + 1) x y - B i x y|` is at most `4 T(x, y)`. -/
theorem monotoneVariation_partial_sum_le {ω : Config} (hω : IsMetricConfig ω)
    {g : ℕ → ℕ → ℤ × ℤ} {B : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ}
    (hg : ∀ n, g n ∈ rays ω (g n 0)) (hB : ∀ n, IsBusemann ω (g n) (B n))
    {f : ℕ → ℝ} (hf : Monotone f ∨ Antitone f) (hsame : ∀ i j, f i = f j → B i = B j)
    (hccw : ∀ i j l, f i < f j → f j < f l → EndsCCW (g i) (g j) (g l)) (x y : ℤ × ℤ) (N : ℕ) :
    ∑ i ∈ range N, |B (i + 1) x y - B i x y| ≤ 4 * (passageTime ω x y : ℝ) := by
  rcases hf with hf | hf
  · obtain ⟨m, p, hstrict, hsum⟩ := monotoneVariation_compress (a := fun n => B n x y) hf
      (fun i j h => by simp only [hsame i j h]) N
    rw [hsum]
    refine monotoneVariation_sum_range_le hω hg hB m p (fun i j l hij hjl hlm => ?_) x y
    exact hccw _ _ _ (hstrict i j hij (by omega)) (hstrict j l hjl hlm)
  · obtain ⟨m, p, hstrict, hsum⟩ := monotoneVariation_compress (f := fun n => - f n)
      (a := fun n => B n x y) hf.neg (fun i j h => by
        simp only [hsame i j (neg_inj.mp h)]) N
    rw [hsum]
    have hrefl := Finset.sum_range_reflect (fun j => |B (p (j + 1)) x y - B (p j) x y|) m
    rw [← hrefl]
    have hrev : ∑ j ∈ range m, |B (p (m - 1 - j + 1)) x y - B (p (m - 1 - j)) x y| =
        ∑ j ∈ range m, |B (p (m - (j + 1))) x y - B (p (m - j)) x y| := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < m := Finset.mem_range.mp hj
      rw [abs_sub_comm]
      have e1 : m - 1 - j + 1 = m - j := by omega
      have e2 : m - 1 - j = m - (j + 1) := by omega
      rw [e1, e2]
    rw [hrev]
    refine monotoneVariation_sum_range_le hω hg hB m (fun j => p (m - j))
      (fun i j l hij hjl hlm => ?_) x y
    have h1 := hstrict (m - j) (m - i) (by omega) (by omega)
    have h2 := hstrict (m - l) (m - j) (by omega) (by omega)
    exact hccw _ _ _ (by simpa using h1) (by simpa using h2)

end AhlbergHoffman.A2.Prescribed
