/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Core.Staircase
public import AhlbergHoffman.Infra.Planar.Line

/-!
# Helpers for the staircase line

Elementary facts about `staircaseLine x w` for a period word `w`: each step adds a letter of `w`, the
signed coordinates are monotone and the `ℓ¹` distance between two vertices is the index difference
(Part II, Section 3.1).
-/

public section

namespace AhlbergHoffman.A2.Prescribed

/-- One step of the staircase adds a letter of the word. -/
theorem staircaseLine_step_exists {x : ℤ × ℤ} {w : List (ℤ × ℤ)} (hw : w ≠ []) (n : ℤ) :
    ∃ s ∈ w, staircaseLine x w (n + 1) = staircaseLine x w n + s := by
  have hLpos : (0 : ℤ) < (w.length : ℤ) := by exact_mod_cast List.length_pos_iff.mpr hw
  have h1 : 0 ≤ n % (w.length : ℤ) := Int.emod_nonneg n hLpos.ne'
  have h2 : n % (w.length : ℤ) < (w.length : ℤ) := Int.emod_lt_of_pos n hLpos
  have h3 : n % (w.length : ℤ) + (w.length : ℤ) * (n / (w.length : ℤ)) = n := Int.emod_add_mul_ediv n _
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = n % (w.length : ℤ) :=
    ⟨(n % (w.length : ℤ)).toNat, Int.toNat_of_nonneg h1⟩
  have hrlt : r < w.length := by omega
  refine ⟨w[r], List.getElem_mem hrlt, ?_⟩
  have hsucc : (w.take (r + 1)).sum = (w.take r).sum + w[r] := List.sum_take_succ _ _ hrlt
  by_cases h : r + 1 < w.length
  · have hu : (n + 1) / (w.length : ℤ) = n / (w.length : ℤ) ∧
        (n + 1) % (w.length : ℤ) = ((r + 1 : ℕ) : ℤ) := by
      rw [Int.ediv_emod_unique hLpos]
      push_cast
      omega
    simp only [staircaseLine, hu.1, hu.2, ← hr, Int.toNat_natCast, hsucc]
    abel
  · have hrL : r + 1 = w.length := by omega
    have hu : (n + 1) / (w.length : ℤ) = n / (w.length : ℤ) + 1 ∧ (n + 1) % (w.length : ℤ) = 0 := by
      rw [Int.ediv_emod_unique hLpos]
      have : (r : ℤ) + 1 = (w.length : ℤ) := by exact_mod_cast hrL
      refine ⟨?_, le_refl _, hLpos⟩
      rw [← hr] at h3
      linear_combination h3 - this
    have htake : (w.take (r + 1)).sum = w.sum := by rw [hrL, List.take_length]
    simp only [staircaseLine, hu.1, hu.2, ← hr, Int.toNat_natCast, Int.toNat_zero,
      List.take_zero, List.sum_nil, add_smul, one_smul]
    rw [← htake, hsucc]
    abel

/-- Along a staircase the signed coordinates `σ₁ z₁`, `σ₂ z₂` are monotone and their sum is the index. -/
theorem staircaseLine_signed_mono {x : ℤ × ℤ} {w : List (ℤ × ℤ)} (hw : IsPeriodWord w) :
    ∃ σ₁ σ₂ : ℤ, (σ₁ = 1 ∨ σ₁ = -1) ∧ (σ₂ = 1 ∨ σ₂ = -1) ∧ ∀ m n : ℤ, m ≤ n →
      0 ≤ σ₁ * ((staircaseLine x w n).1 - (staircaseLine x w m).1) ∧
      0 ≤ σ₂ * ((staircaseLine x w n).2 - (staircaseLine x w m).2) ∧
      σ₁ * ((staircaseLine x w n).1 - (staircaseLine x w m).1) +
        σ₂ * ((staircaseLine x w n).2 - (staircaseLine x w m).2) = n - m := by
  obtain ⟨hne, ⟨σ₁, σ₂, h1, h2, hs⟩, -⟩ := hw
  refine ⟨σ₁, σ₂, h1, h2, ?_⟩
  intro m n hmn
  induction n, hmn using Int.leInduction with
  | base => simp
  | succ n hmn ih =>
    obtain ⟨s, hsw, hstep⟩ := staircaseLine_step_exists (x := x) hne n
    rw [hstep]
    rcases hs s hsw with rfl | rfl <;> simp only [Prod.fst_add, Prod.snd_add] <;>
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> omega

theorem abs_eq_sign_mul {σ a : ℤ} (hσ : σ = 1 ∨ σ = -1) (h : 0 ≤ σ * a) : |a| = σ * a := by
  rcases hσ with rfl | rfl
  · simpa using h
  · simp only [neg_mul, one_mul, Left.nonneg_neg_iff] at h ⊢
    exact abs_of_nonpos h

/-- The staircase moves at unit speed for the `ℓ¹` distance. -/
theorem staircaseLine_l1_of_le {x : ℤ × ℤ} {w : List (ℤ × ℤ)} (hw : IsPeriodWord w) {m n : ℤ}
    (hmn : m ≤ n) :
    |(staircaseLine x w n).1 - (staircaseLine x w m).1| +
      |(staircaseLine x w n).2 - (staircaseLine x w m).2| = |n - m| := by
  obtain ⟨σ₁, σ₂, h1, h2, hmono⟩ := staircaseLine_signed_mono (x := x) hw
  obtain ⟨a, b, c⟩ := hmono m n hmn
  rw [abs_eq_sign_mul h1 a, abs_eq_sign_mul h2 b, c, abs_of_nonneg (by omega)]

/-- The staircase moves at unit speed for the `ℓ¹` distance. -/
theorem staircaseLine_l1 {x : ℤ × ℤ} {w : List (ℤ × ℤ)} (hw : IsPeriodWord w) (m n : ℤ) :
    |(staircaseLine x w n).1 - (staircaseLine x w m).1| +
      |(staircaseLine x w n).2 - (staircaseLine x w m).2| = |n - m| := by
  rcases le_total m n with h | h
  · exact staircaseLine_l1_of_le hw h
  · rw [abs_sub_comm (staircaseLine x w n).1, abs_sub_comm (staircaseLine x w n).2,
      abs_sub_comm n]
    exact staircaseLine_l1_of_le hw h

/-- A function that is `1`-Lipschitz in the index and grows by `a ≠ 0` per period has finite
level sets. -/
theorem finite_level_of_periodic (g : ℤ → ℤ) (L : ℤ) (hL : 0 < L) (a : ℤ) (ha : a ≠ 0)
    (hlip : ∀ m n, |g n - g m| ≤ |n - m|) (hper : ∀ k : ℤ, g (k * L) = g 0 + k * a) (M : ℤ) :
    {n | g n = M}.Finite := by
  refine (Set.finite_Icc (-((|M - g 0| + L) * L + L)) ((|M - g 0| + L) * L + L)).subset ?_
  intro n hn
  have hn : g n = M := hn
  have h3 : n % L + L * (n / L) = n := Int.emod_add_mul_ediv n L
  have h1 : 0 ≤ n % L := Int.emod_nonneg n hL.ne'
  have h2 : n % L < L := Int.emod_lt_of_pos n hL
  have hl := hlip (n / L * L) n
  rw [hn, hper (n / L)] at hl
  have hr : |n - n / L * L| = n % L := by
    rw [abs_of_nonneg (by linarith)]; linarith
  rw [hr] at hl
  have hk0 : |n / L * a| ≤ |M - g 0| + L := by
    calc |n / L * a| = |(M - g 0) - (M - (g 0 + n / L * a))| := by ring_nf
      _ ≤ |M - g 0| + |M - (g 0 + n / L * a)| := abs_sub _ _
      _ ≤ |M - g 0| + L := by linarith
  have hk1 : |n / L| ≤ |n / L * a| := by
    rw [abs_mul]; exact le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs ha)
  have hk := abs_le.mp (hk1.trans hk0)
  have e1 := mul_nonneg (sub_nonneg.2 hk.2) hL.le
  have e2 := mul_nonneg (sub_nonneg.2 hk.1) hL.le
  constructor <;> nlinarith

end AhlbergHoffman.A2.Prescribed
