/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.StaircaseLine
public import AhlbergHoffman.Infra.Planar.LineOrient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Helpers for the normalized radial separation: staircases in slope cones, and the V-shaped line

For a period word `w` with `w.sum.1 > 0` the staircase `staircaseLine 0 w` lies, from some index on, in
every slope cone containing the direction of `w.sum` in its interior (`radialFrame_staircase_mem_slopeCone`).
Two such staircases through the origin with disjoint cones have a last common vertex, and the two tails
after it form a proper simple line, the *V-line* (`radialFrame_exists_vline`).
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

theorem radialFrame_staircaseLine_eq (x : ℤ × ℤ) (w : List (ℤ × ℤ)) (n : ℤ) :
    staircaseLine x w n = x + staircaseLine 0 w n := by
  simp [staircaseLine, add_assoc]

theorem radialFrame_l1 {w : List (ℤ × ℤ)} (hw : IsPeriodWord w) {n : ℤ} (hn : 0 ≤ n) :
    |(staircaseLine 0 w n).1| + |(staircaseLine 0 w n).2| = n := by
  have := staircaseLine_l1 (x := 0) hw 0 n
  simpa [abs_of_nonneg hn] using this

/-- The staircase stays within `ℓ¹` distance `L` of the ray through the periods. -/
theorem radialFrame_dev {w : List (ℤ × ℤ)} (hw : IsPeriodWord w) (n : ℤ) :
    |(staircaseLine 0 w n).1 - (n / (w.length : ℤ)) * w.sum.1| +
      |(staircaseLine 0 w n).2 - (n / (w.length : ℤ)) * w.sum.2| < (w.length : ℤ) := by
  have hL : (0 : ℤ) < (w.length : ℤ) := by exact_mod_cast List.length_pos_iff.mpr hw.ne_nil
  have h := staircaseLine_l1 (x := 0) hw (n / (w.length : ℤ) * (w.length : ℤ)) n
  rw [staircaseLine_mul hw.ne_nil] at h
  have h1 : 0 ≤ n % (w.length : ℤ) := Int.emod_nonneg n hL.ne'
  have h2 : n % (w.length : ℤ) < (w.length : ℤ) := Int.emod_lt_of_pos n hL
  have h3 : n % (w.length : ℤ) + (w.length : ℤ) * (n / (w.length : ℤ)) = n :=
    Int.emod_add_mul_ediv n _
  have h4 : |n - n / (w.length : ℤ) * (w.length : ℤ)| = n % (w.length : ℤ) := by
    rw [abs_of_nonneg (by nlinarith)]; nlinarith
  rw [h4] at h
  simp only [zero_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h
  linarith

/-- A staircase eventually lies in every slope cone containing its direction in the interior. -/
theorem radialFrame_staircase_mem_slopeCone {w : List (ℤ × ℤ)} (hw : IsPeriodWord w)
    (hq : 0 < w.sum.1) {θ₁ θ₂ : ℝ} (h₁ : θ₁ * (w.sum.1 : ℝ) < (w.sum.2 : ℝ))
    (h₂ : (w.sum.2 : ℝ) < θ₂ * (w.sum.1 : ℝ)) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → staircaseLine 0 w n ∈ Planar.slopeCone θ₁ θ₂ := by
  have hL : (0 : ℤ) < (w.length : ℤ) := by exact_mod_cast List.length_pos_iff.mpr hw.ne_nil
  set L : ℤ := (w.length : ℤ) with hLdef
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hqr : (1 : ℝ) ≤ (w.sum.1 : ℝ) := by exact_mod_cast hq
  set a : ℝ := (w.sum.1 : ℝ) with ha
  set b : ℝ := (w.sum.2 : ℝ) with hb
  have δ₁ : 0 < b - θ₁ * a := by linarith
  have δ₂ : 0 < θ₂ * a - b := by linarith
  obtain ⟨K₁, hK₁⟩ := exists_nat_ge ((1 + |θ₁|) * (L : ℝ) / (b - θ₁ * a))
  obtain ⟨K₂, hK₂⟩ := exists_nat_ge ((1 + |θ₂|) * (L : ℝ) / (θ₂ * a - b))
  set K : ℕ := K₁ + K₂ + L.toNat with hK
  have hKL : (L : ℤ) ≤ K := by omega
  have hK₁' : (1 + |θ₁|) * (L : ℝ) ≤ (K : ℝ) * (b - θ₁ * a) := by
    have : (K₁ : ℝ) ≤ K := by exact_mod_cast (by omega : K₁ ≤ K)
    have := (div_le_iff₀ δ₁).1 (hK₁.trans this)
    exact this
  have hK₂' : (1 + |θ₂|) * (L : ℝ) ≤ (K : ℝ) * (θ₂ * a - b) := by
    have : (K₂ : ℝ) ≤ K := by exact_mod_cast (by omega : K₂ ≤ K)
    have := (div_le_iff₀ δ₂).1 (hK₂.trans this)
    exact this
  refine ⟨(K : ℤ) * L, fun n hn => ?_⟩
  have hk : (K : ℤ) ≤ n / L := by
    rw [Int.le_ediv_iff_mul_le hL]; exact hn
  have hkr : (K : ℝ) ≤ ((n / L : ℤ) : ℝ) := by exact_mod_cast hk
  have hdev := radialFrame_dev hw n
  set k : ℤ := n / L with hkdef
  set e₁ : ℤ := (staircaseLine 0 w n).1 - k * w.sum.1 with he₁
  set e₂ : ℤ := (staircaseLine 0 w n).2 - k * w.sum.2 with he₂
  have hdevr : |(e₁ : ℝ)| + |(e₂ : ℝ)| < (L : ℝ) := by
    have : |e₁| + |e₂| < L := hdev
    exact_mod_cast this
  have hx : ((staircaseLine 0 w n).1 : ℝ) = (k : ℝ) * a + e₁ := by
    simp only [he₁, ha]; push_cast; ring
  have hy : ((staircaseLine 0 w n).2 : ℝ) = (k : ℝ) * b + e₂ := by
    simp only [he₂, hb]; push_cast; ring
  have he1a := neg_abs_le (e₁ : ℝ)
  have he1b := le_abs_self (e₁ : ℝ)
  have he2a := neg_abs_le (e₂ : ℝ)
  have he2b := le_abs_self (e₂ : ℝ)
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := le_trans (by positivity) hkr
  have hKLr : (L : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKL
  refine ⟨?_, ?_, ?_⟩
  · have : (0 : ℝ) < ((staircaseLine 0 w n).1 : ℝ) := by
      rw [hx]
      have : (L : ℝ) ≤ (k : ℝ) * a := by nlinarith
      linarith [abs_nonneg (e₂ : ℝ)]
    exact_mod_cast this
  · -- lower slope
    have h1 : (k : ℝ) * (b - θ₁ * a) ≥ (1 + |θ₁|) * (L : ℝ) := by nlinarith
    have h2 : |θ₁ * (e₁ : ℝ)| ≤ |θ₁| * (L : ℝ) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (e₂ : ℝ)]) (abs_nonneg _)
    have h3 := le_abs_self (θ₁ * (e₁ : ℝ))
    rw [hx, hy]
    nlinarith [abs_nonneg (e₁ : ℝ), abs_nonneg (e₂ : ℝ)]
  · have h1 : (k : ℝ) * (θ₂ * a - b) ≥ (1 + |θ₂|) * (L : ℝ) := by nlinarith
    have h2 : |θ₂ * (e₁ : ℝ)| ≤ |θ₂| * (L : ℝ) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (e₂ : ℝ)]) (abs_nonneg _)
    have h3 := neg_abs_le (θ₂ * (e₁ : ℝ))
    rw [hx, hy]
    nlinarith [abs_nonneg (e₁ : ℝ), abs_nonneg (e₂ : ℝ)]

/-- **The V-line of two staircases.** If the staircases `ℓ_a`, `ℓ_b` through `0` end in slope cones
`[θ₁, θ₂]`, `[θ₃, θ₄]` with `θ₂ < θ₃`, then after their last common vertex the two tails form a proper simple
line `m` contained in `ℓ_a([0,∞)) ∪ ℓ_b([0,∞))`, whose backward end lies in the lower cone and whose forward
end lies in the upper one. -/
theorem radialFrame_exists_vline {wa wb : List (ℤ × ℤ)} (hwa : IsPeriodWord wa)
    (hwb : IsPeriodWord wb) (ha : 0 < wa.sum.1) (hb : 0 < wb.sum.1) {θ₁ θ₂ θ₃ θ₄ : ℝ}
    (ha₁ : θ₁ * (wa.sum.1 : ℝ) < (wa.sum.2 : ℝ)) (ha₂ : (wa.sum.2 : ℝ) < θ₂ * (wa.sum.1 : ℝ))
    (hb₁ : θ₃ * (wb.sum.1 : ℝ) < (wb.sum.2 : ℝ)) (hb₂ : (wb.sum.2 : ℝ) < θ₄ * (wb.sum.1 : ℝ))
    (h23 : θ₂ < θ₃) :
    ∃ m : ℤ → ℤ × ℤ, Planar.IsLine Planar.squareLattice m ∧
      (∀ k, m k ∈ staircaseLine 0 wa '' Set.Ici 0 ∨ m k ∈ staircaseLine 0 wb '' Set.Ici 0) ∧
      (∀ᶠ k in atBot, m k ∈ Planar.slopeCone θ₁ θ₂) ∧
      (∀ᶠ k in atTop, m k ∈ Planar.slopeCone θ₃ θ₄) := by
  obtain ⟨n₁, hn₁⟩ := radialFrame_staircase_mem_slopeCone hwa ha ha₁ ha₂
  obtain ⟨n₂, hn₂⟩ := radialFrame_staircase_mem_slopeCone hwb hb hb₁ hb₂
  obtain ⟨la, hla⟩ : ∃ la : ℤ → ℤ × ℤ, la = staircaseLine 0 wa := ⟨_, rfl⟩
  obtain ⟨lb, hlb⟩ : ∃ lb : ℤ → ℤ × ℤ, lb = staircaseLine 0 wb := ⟨_, rfl⟩
  subst hla hlb
  have hLa : Planar.IsLine Planar.squareLattice (staircaseLine 0 wa) :=
    (staircaseLine_isLine 0 wa hwa).1
  have hLb : Planar.IsLine Planar.squareLattice (staircaseLine 0 wb) :=
    (staircaseLine_isLine 0 wb hwb).1
  have hdisj : ∀ n : ℤ, max n₁ n₂ ≤ n → staircaseLine 0 wa n ≠ staircaseLine 0 wb n := by
    intro n hn h
    have h1 := hn₁ n (le_trans (le_max_left _ _) hn)
    have h2 := hn₂ n (le_trans (le_max_right _ _) hn)
    rw [h] at h1
    obtain ⟨-, -, hc1⟩ := h1
    obtain ⟨hpos, hc2, -⟩ := h2
    have : (0 : ℝ) < (staircaseLine 0 wb n).1 := by exact_mod_cast hpos
    nlinarith
  -- the last common index
  set S : Set ℕ := {n : ℕ | staircaseLine 0 wa n = staircaseLine 0 wb n} with hS
  have hS0 : (0 : ℕ) ∈ S := by simp [hS]
  have hSb : BddAbove S := by
    refine ⟨(max n₁ n₂).toNat, fun n hn => ?_⟩
    by_contra hlt
    simp only [not_le] at hlt
    exact hdisj n (by omega) hn
  set N : ℕ := sSup S with hN
  have hNmem : staircaseLine 0 wa N = staircaseLine 0 wb N := Nat.sSup_mem ⟨0, hS0⟩ hSb
  have hNgt : ∀ n : ℤ, (N : ℤ) < n → staircaseLine 0 wa n ≠ staircaseLine 0 wb n := by
    intro n hn h
    have h1 : n.toNat ∈ S := by
      simp only [hS, Set.mem_ofPred_eq]
      rw [show ((n.toNat : ℕ) : ℤ) = n by omega]; exact h
    have := le_csSup hSb h1
    omega
  obtain ⟨m, hm⟩ : ∃ m : ℤ → ℤ × ℤ, ∀ k, m k = if k ≤ 0 then staircaseLine 0 wa ((N : ℤ) - k)
      else staircaseLine 0 wb ((N : ℤ) + k) := ⟨_, fun k => rfl⟩
  have hnorm : ∀ k, |(m k).1| + |(m k).2| = N + |k| := by
    intro k
    by_cases hk : k ≤ 0
    · rw [hm, ite_eq_left hk, radialFrame_l1 hwa (by omega), abs_of_nonpos hk]; ring
    · rw [hm, ite_eq_right hk, radialFrame_l1 hwb (by omega), abs_of_pos (by omega)]
  have hadj : ∀ k, Planar.squareLattice.Adj (m k) (m (k + 1)) := by
    intro k
    by_cases h1 : k + 1 ≤ 0
    · have hk : k ≤ 0 := by omega
      rw [hm, hm, ite_eq_left hk, ite_eq_left h1]
      have := hLa.adj ((N : ℤ) - (k + 1))
      rw [show (N : ℤ) - (k + 1) + 1 = N - k by ring] at this
      exact this.symm
    · by_cases h2 : k ≤ 0
      · have hk0 : k = 0 := by omega
        rw [hm, hm, ite_eq_left h2, ite_eq_right h1, hk0, sub_zero, hNmem]
        have := hLb.adj (N : ℤ)
        rw [show (N : ℤ) + (0 + 1) = N + 1 by ring]
        exact this
      · rw [hm, hm, ite_eq_right h2, ite_eq_right h1]
        have := hLb.adj ((N : ℤ) + k)
        rw [show (N : ℤ) + (k + 1) = N + k + 1 by ring]
        exact this
  have hinj : Function.Injective m := by
    intro k k' h
    have hn := hnorm k
    have hn' := hnorm k'
    rw [h] at hn
    have habs : |k| = |k'| := by linarith
    by_contra hne
    rcases le_or_gt k 0 with hk | hk <;> rcases le_or_gt k' 0 with hk' | hk'
    · rw [abs_of_nonpos hk, abs_of_nonpos hk'] at habs; omega
    · rw [abs_of_nonpos hk, abs_of_pos hk'] at habs
      rw [hm, hm, ite_eq_left hk, ite_eq_right (by omega)] at h
      refine hNgt ((N : ℤ) + k') (by omega) ?_
      rw [show (N : ℤ) - k = N + k' by omega] at h; exact h
    · rw [abs_of_pos hk, abs_of_nonpos hk'] at habs
      rw [hm, hm, ite_eq_right (by omega), ite_eq_left hk'] at h
      refine hNgt ((N : ℤ) + k) (by omega) ?_
      rw [show (N : ℤ) - k' = N + k by omega] at h; exact h.symm
    · rw [abs_of_pos hk, abs_of_pos hk'] at habs; omega
  refine ⟨m, ⟨hadj, hinj⟩, fun k => ?_, ?_, ?_⟩
  · by_cases hk : k ≤ 0
    · left
      exact ⟨(N : ℤ) - k, by simp only [Set.mem_Ici]; omega, by rw [hm, ite_eq_left hk]⟩
    · right
      exact ⟨(N : ℤ) + k, by simp only [Set.mem_Ici]; omega, by rw [hm, ite_eq_right hk]⟩
  · refine eventually_atBot.2 ⟨-|n₁|, fun k hk => ?_⟩
    have h1 := le_abs_self n₁
    have h2 := abs_nonneg n₁
    have h0 : k ≤ 0 := by omega
    rw [hm, ite_eq_left h0]
    exact hn₁ _ (by omega)
  · refine eventually_atTop.2 ⟨|n₂| + 1, fun k hk => ?_⟩
    have h1 := le_abs_self n₂
    have h2 := abs_nonneg n₂
    have h0 : ¬ k ≤ 0 := by omega
    rw [hm, ite_eq_right h0]
    exact hn₂ _ (by omega)

end AhlbergHoffman.A2.Prescribed
