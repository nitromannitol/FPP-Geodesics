/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Core.Staircase
public import AhlbergHoffman.Ordinary.Obligations.Differences.StairExcessSublinearAuxShift
public import AhlbergHoffman.Ordinary.Obligations.Differences.StairExcessSublinearAuxDist
public import AhlbergHoffman.Ordinary.Obligations.Differences.StairExcessSublinearAuxSeq

/-!
# The telescoping bound as a Birkhoff sum of the period shift

Auxiliary lemmas for the sublinear excess (7.2) (`ae_passageTimeIn_stair_excess_le`): the summand `V_{-j,m}(ω)` of the
telescoping bound is `V_{0,m}` of the shifted configuration `θ^j ω`, where `θ` is the shift by `-Q`; hence the
telescoping sum over `i ∈ [-k, -m]` is at most the Birkhoff sum `∑_{j ≤ k} V_{0,m}(θ^j ω)` (`V_{0,m} ≥ 0`), and the
excess is bounded by this Birkhoff sum plus a quantity independent of `k`.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace AhlbergHoffman.Ordinary.StairExcessSublinearAux

/-- Shifting both arguments of a distance function by `i N` turns the summand at `0` into the summand at `i`. -/
theorem Vterm_shift (D : ℤ → ℤ → ℝ) (N i : ℤ) (m : ℕ) :
    Vterm (fun s t => D (s + i * N) (t + i * N)) N 0 m = Vterm D N i m := by
  unfold Vterm
  have e1 : ((0 : ℤ) * N + i * N) = i * N := by ring
  have e2 : (((0 : ℤ) + 1) * N + i * N) = (i + 1) * N := by ring
  have e3 : ((0 : ℤ) + m) * N + i * N = (i + m) * N := by ring
  have e4 : ∀ h' : ℕ, ((0 : ℤ) + m) * N + h' + i * N = (i + m) * N + h' := fun h' => by ring
  simp only [e1, e2, e3, e4]

/-- The distance function of the configuration shifted by `i Q` is the shifted distance function of `ω`. -/
theorem stairD_shift (ω : Config) (a : ℕ+) (b : ℕ) {H : Set (ℤ × ℤ)}
    (hH : H = stairUpper a b ∨ H = stairLower a b) (i : ℤ) :
    stairD (Shape.shift (i * (4 * a), i * (4 * b)) ω) a b H =
      fun s t => stairD ω a b H (s + i * (4 * a + 4 * b)) (t + i * (4 * a + 4 * b)) := by
  funext s t
  unfold stairD
  rw [passageTimeIn_stair_shift ω a b hH]

/-- `V_{0,m}` of the configuration shifted by `i Q` is the summand `V_{i,m+1}` of the telescoping bound. -/
theorem Vseq_shift (ω : Config) (a : ℕ+) (b : ℕ) {H : Set (ℤ × ℤ)}
    (hH : H = stairUpper a b ∨ H = stairLower a b) (m : ℕ) (i : ℤ) :
    Vseq a b H m (Shape.shift (i * (4 * a), i * (4 * b)) ω) = Vterm (stairD ω a b H) (4 * a + 4 * b) i (m + 1) := by
  unfold Vseq
  rw [stairD_shift ω a b hH i, Vterm_shift]

/-- A sum of nonnegative terms over `[-k, -m]` is at most the sum over `-j`, `j ≤ k`. -/
theorem sum_Icc_neg_le (f : ℤ → ℝ) (hf : ∀ j : ℕ, 0 ≤ f (-(j : ℤ))) (k m : ℕ) :
    ∑ i ∈ Finset.Icc (-(k : ℤ)) (-(m : ℤ)), f i ≤ ∑ j ∈ Finset.range (k + 1), f (-(j : ℤ)) := by
  have hinj : Function.Injective fun j : ℕ => -(j : ℤ) := fun x y h => by simpa using h
  rw [← Finset.sum_image (f := f) (s := Finset.range (k + 1)) (g := fun j : ℕ => -(j : ℤ))
    (fun x _ y _ h => hinj h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i hi _ => ?_
  swap
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
    exact hf j
  rw [Finset.mem_Icc] at hi
  rw [Finset.mem_image]
  exact ⟨(-i).toNat, by rw [Finset.mem_range]; omega, by omega⟩

/-- The iterates of the shift by `-Q` are the shifts by the multiples `-j Q`. -/
theorem iterate_shift_neg (a : ℕ+) (b : ℕ) (j : ℕ) (ω : Config) :
    (⇑(Shape.shift (-(4 * (a : ℤ)), -(4 * (b : ℤ)))))^[j] ω =
      Shape.shift (-(j : ℤ) * (4 * a), -(j : ℤ) * (4 * b)) ω := by
  have hv : j • (-(4 * (a : ℤ)), -(4 * (b : ℤ))) = (-(j : ℤ) * (4 * a), -(j : ℤ) * (4 * b)) := by
    simp only [Prod.smul_mk, nsmul_eq_mul, Prod.mk.injEq]
    constructor <;> ring
  rw [Shape.iterate_shift_apply, ← Shape.shift_apply, hv]

/-- The excess is bounded by a Birkhoff sum of `V_{0,m+1}` along the shift by `-Q` plus a term independent of `k`. -/
theorem excess_le_birkhoff (ω : Config) (a : ℕ+) (b : ℕ) (hb : b ≤ a) {H : Set (ℤ × ℤ)}
    (hH : H = stairUpper a b ∨ H = stairLower a b) (m k : ℕ) (hmk : m + 1 ≤ k) (h : ℤ) (hh : 0 ≤ h) :
    stairD ω a b H (-(k : ℤ) * (4 * a + 4 * b)) 0 + stairD ω a b H 0 h -
        stairD ω a b H (-(k : ℤ) * (4 * a + 4 * b)) h ≤
      ∑ j ∈ Finset.range (k + 1),
          Vseq a b H m ((⇑(Shape.shift (-(4 * (a : ℤ)), -(4 * (b : ℤ)))))^[j] ω) +
        2 * ∑ i ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ) + 1) (-1),
          stairD ω a b H (i * (4 * a + 4 * b)) ((i + 1) * (4 * a + 4 * b)) := by
  have h1 := stairD_sum_bound ω a b hb hH (m + 1) k (by omega) hmk h hh
  have h2 : ∀ j : ℕ, Vseq a b H m ((⇑(Shape.shift (-(4 * (a : ℤ)), -(4 * (b : ℤ)))))^[j] ω) =
      Vterm (stairD ω a b H) (4 * a + 4 * b) (-(j : ℤ)) (m + 1) := fun j => by
    rw [iterate_shift_neg, Vseq_shift ω a b hH]
  simp only [h2]
  refine h1.trans (add_le_add_left ?_ _)
  refine sum_Icc_neg_le (fun i => Vterm (stairD ω a b H) (4 * a + 4 * b) i (m + 1)) (fun j => ?_) k (m + 1)
  rw [← h2 j]
  exact Vseq_nonneg _ a b hb hH m

end AhlbergHoffman.Ordinary.StairExcessSublinearAux
