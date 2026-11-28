/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.MonotoneConvergenceAuxOrder
public import AhlbergHoffman.A2.PartA.MonotoneLimitAuxVariation

/-!
# Convergence of Busemann functions with repeated slopes

The angular chart is monotone. Equal chart values give equal canonical rays by
uniqueness of canonical families. Remove the constant blocks and apply the circular
variation bound to the remaining
strictly ordered rays, then transfer convergence back to the original sequence.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

theorem busemann_tendsto_of_monotone_chart {ω : Config} (hω : IsMetricConfig ω)
    {g : ℕ → ℕ → ℤ × ℤ} {B : ℕ → (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    (hg : ∀ n, g n ∈ rays ω (g n 0)) (hB : ∀ n, IsBusemann ω (g n) (B n))
    {f : ℕ → ℝ} (hf : Monotone f ∨ Antitone f)
    (hsame : ∀ i j, f i = f j → B i = B j)
    (horder : ∀ i j k, f i < f j → f j < f k → EndsCCW (g i) (g j) (g k))
    (x y : ℤ × ℤ) : ∃ c : ℝ, Tendsto (fun n => B n x y) atTop (𝓝 c) := by
  classical
  by_cases hconst : ∃ N, ∀ n, N ≤ n → f n = f N
  · obtain ⟨N, hN⟩ := hconst
    refine ⟨B N x y, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    exact congrFun (congrFun (hsame n N (hN n hn)).symm x) y
  have hchange : ∀ m, ∃ n, m < n ∧ f n ≠ f m := by
    intro m
    by_contra h
    apply hconst
    refine ⟨m, fun n hmn => ?_⟩
    by_cases heq : n = m
    · rw [heq]
    · exact Classical.not_not.mp fun hne => h ⟨n, lt_of_le_of_ne hmn (Ne.symm heq), hne⟩
  obtain ⟨p, hp, hne, hblocks⟩ := exists_subsequence_of_successive_changes hchange
  have hstrict : StrictMono (f ∘ p) ∨ StrictAnti (f ∘ p) := by
    rcases hf with hf | hf
    · exact Or.inl (strictMono_nat_of_lt_succ fun k =>
        lt_of_le_of_ne (hf (hp.monotone (Nat.le_succ k))) (Ne.symm (hne k)))
    · exact Or.inr (strictAnti_nat_of_succ_lt fun k =>
        lt_of_le_of_ne (hf (hp.monotone (Nat.le_succ k))) (hne k))
  obtain ⟨c, hc⟩ := busemann_tendsto_of_ordered hω (fun n => hg (p n))
    (fun n => hB (p n)) (by
      rcases hstrict with h | h
      · exact Or.inl fun i j k hij hjk => horder _ _ _ (h hij) (h hjk)
      · exact Or.inr fun i j k hij hjk => horder _ _ _ (h hjk) (h hij)) x y
  exact ⟨c, tendsto_of_constant_blocks hp hblocks
    (fun i j hij => congrFun (congrFun (hsame i j hij) x) y) hc⟩

theorem ae_busemann_tendsto_of_monotone (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {s : ℕ → Plane →L[ℝ] ℝ} {r : Plane →L[ℝ] ℝ}
    {Gs : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGs : ∀ n, IsCanonicalFamily P (Gs n) (s n)) (hG : IsCanonicalFamily P G r)
    (hmono : (∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW (s n) (s (n + 1)) r) ∨
      ∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW r (s (n + 1)) (s n))
    {B : ℕ → Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    (hB : ∀ n, ∀ᵐ ω ∂P, IsBusemann ω (Gs n ω 0) (B n ω)) :
    ∀ᵐ ω ∂P, ∀ x y, ∃ c : ℝ, Tendsto (fun n => B n ω x y) atTop (𝓝 c) := by
  obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  obtain ⟨f, hf, hfsame, hforder⟩ := exists_monotone_slope_chart
    (fun n => isSupporting_of_isCanonicalFamily P hP μ hμ (hGs n))
    (isSupporting_of_isCanonicalFamily P hP μ hμ hG) hmono
  have horders : ∀ᵐ ω ∂P, ∀ i j k : ℕ,
      EndsCCW (Gs i ω 0) (Gs j ω 0) (Gs k ω 0) ↔ SlopeCCW (s i) (s j) (s k) := by
    exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun k =>
      (ae_endsCCW_iff_slopeCCW P hP (hGs i) (hGs j) (hGs k)).mono fun _ h => h 0
  have hsame : ∀ᵐ ω ∂P, ∀ i j : ℕ, s i = s j → Gs i ω 0 = Gs j ω 0 := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases heq : s i = s j
    · have hj : IsCanonicalFamily P (Gs j) (s i) := by simpa only [heq] using hGs j
      filter_upwards [ae_eq_of_isCanonicalFamily P hP (hGs i) hj] with ω hω _
      exact hω 0
    · exact Eventually.of_forall fun _ h => (heq h).elim
  have hrays : ∀ᵐ ω ∂P, ∀ n, Gs n ω 0 ∈ rays ω 0 :=
    ae_all_iff.mpr fun n => (hGs n).1.2.1.mono fun _ h => h 0
  filter_upwards [ae_isMetricConfig P hP, horders, hsame, hrays, ae_all_iff.mpr hB]
    with ω hω horders hsame hrays hBω x y
  apply busemann_tendsto_of_monotone_chart hω
    (fun n => by simpa only [(hrays n).1] using hrays n) hBω hf ?_ ?_ x y
  · intro i j hij
    exact R418.isBusemann_unique ((hsame i j (hfsame i j hij)) ▸ hBω i) (hBω j)
  · intro i j k hij hjk
    exact (horders i j k).mpr (hforder i j k hij hjk)

end AhlbergHoffman.A2.PartA
