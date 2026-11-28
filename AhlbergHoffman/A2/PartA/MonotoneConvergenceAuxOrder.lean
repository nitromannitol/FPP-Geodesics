/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.MonotoneLimitAuxOrder
public import AhlbergHoffman.A2.PartA.CyclicOrderAux

/-!
# Removing repeated terms from a monotone sequence

Successive changes give a subsequence which visits every constant block. Convergence
on that subsequence therefore implies convergence on the original sequence.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

theorem cyclicAngle_of_cutAngle_lt {q a b c : ℝ}
    (ha : a ∈ Ioc (-Real.pi) Real.pi) (hb : b ∈ Ioc (-Real.pi) Real.pi)
    (hc : c ∈ Ioc (-Real.pi) Real.pi)
    (hab : cutAngle q a < cutAngle q b) (hbc : cutAngle q b < cutAngle q c) :
    cyclicAngle a b c := by
  rcases (cutAngle_lt_iff ha hb).mp hab with ⟨hqa, hbq⟩ | ⟨hsab, hab⟩ <;>
    rcases (cutAngle_lt_iff hb hc).mp hbc with ⟨hqb, hcq⟩ | ⟨hsbc, hbc⟩
  · exact (not_lt_of_ge hqb hbq).elim
  · have hcq : c < q := lt_of_not_ge fun h => not_le_of_gt hbq (hsbc.mpr h)
    exact Or.inr (Or.inl ⟨hbc, lt_of_lt_of_le hcq hqa⟩)
  · exact Or.inr (Or.inr ⟨lt_of_lt_of_le hcq (hsab.mpr hqb), hab⟩)
  · exact Or.inl ⟨hab, hbc⟩

theorem cutAngle_injectiveOn (q : ℝ) : InjOn (cutAngle q) (Ioc (-Real.pi) Real.pi) := by
  intro x hx y hy hxy
  by_cases hqx : q ≤ x <;> by_cases hqy : q ≤ y
  · simpa only [cutAngle, ite_eq_left hqx, ite_eq_left hqy, sub_left_inj] using hxy
  · simp only [cutAngle, ite_eq_left hqx, ite_eq_right hqy] at hxy
    linarith [hx.2, hy.1]
  · simp only [cutAngle, ite_eq_right hqx, ite_eq_left hqy] at hxy
    linarith [hx.1, hy.2]
  · simp only [cutAngle, ite_eq_right hqx, ite_eq_right hqy] at hxy
    linarith only [hxy]

/-- The angular chart with the cut itself as its greatest element. -/
noncomputable def endAngle (q x : ℝ) : ℝ :=
  if q < x then x - q else x - q + 2 * Real.pi

theorem endAngle_lt_iff {q x y : ℝ}
    (hx : x ∈ Ioc (-Real.pi) Real.pi) (hy : y ∈ Ioc (-Real.pi) Real.pi) :
    endAngle q x < endAngle q y ↔
      (q < x ∧ y ≤ q) ∨ ((q < x ↔ q < y) ∧ x < y) := by
  by_cases hqx : q < x <;> by_cases hqy : q < y
  · simp [endAngle, hqx, hqy]
  · have hyq : y ≤ q := le_of_not_gt hqy
    have hlt : x - q < y - q + 2 * Real.pi := by linarith [hx.2, hy.1]
    simp [endAngle, hqx, hqy, hyq, hlt]
  · have hxq : x ≤ q := le_of_not_gt hqx
    have hnot : ¬ (x - q + 2 * Real.pi < y - q) := by
      intro hlt
      linarith [hx.1, hy.2]
    simp [endAngle, hqx, hqy, hnot]
  · have hxq : x ≤ q := le_of_not_gt hqx
    have hyq : y ≤ q := le_of_not_gt hqy
    simp [endAngle, hqx, hqy, hyq]

theorem cyclicAngle_of_endAngle_lt {q a b c : ℝ}
    (ha : a ∈ Ioc (-Real.pi) Real.pi) (hb : b ∈ Ioc (-Real.pi) Real.pi)
    (hc : c ∈ Ioc (-Real.pi) Real.pi)
    (hab : endAngle q a < endAngle q b) (hbc : endAngle q b < endAngle q c) :
    cyclicAngle a b c := by
  rcases (endAngle_lt_iff ha hb).mp hab with ⟨hqa, hbq⟩ | ⟨hsab, hab⟩ <;>
    rcases (endAngle_lt_iff hb hc).mp hbc with ⟨hqb, hcq⟩ | ⟨hsbc, hbc⟩
  · exact (not_lt_of_ge hbq hqb).elim
  · have hcq : c ≤ q := le_of_not_gt fun h => not_lt_of_ge hbq (hsbc.mpr h)
    exact Or.inr (Or.inl ⟨hbc, lt_of_le_of_lt hcq hqa⟩)
  · exact Or.inr (Or.inr ⟨lt_of_le_of_lt hcq (hsab.mpr hqb), hab⟩)
  · exact Or.inl ⟨hab, hbc⟩

theorem endAngle_injectiveOn (q : ℝ) : InjOn (endAngle q) (Ioc (-Real.pi) Real.pi) := by
  intro x hx y hy hxy
  by_cases hqx : q < x <;> by_cases hqy : q < y
  · simpa only [endAngle, ite_eq_left hqx, ite_eq_left hqy, sub_left_inj] using hxy
  · simp only [endAngle, ite_eq_left hqx, ite_eq_right hqy] at hxy
    linarith [hx.2, hy.1]
  · simp only [endAngle, ite_eq_right hqx, ite_eq_left hqy] at hxy
    linarith [hx.1, hy.2]
  · simp only [endAngle, ite_eq_right hqx, ite_eq_right hqy] at hxy
    linarith only [hxy]

theorem endAngle_lt_of_cyclicAngle {q a b : ℝ}
    (ha : a ∈ Ioc (-Real.pi) Real.pi) (hb : b ∈ Ioc (-Real.pi) Real.pi)
    (ho : cyclicAngle a b q) : endAngle q a < endAngle q b := by
  apply (endAngle_lt_iff ha hb).mpr
  rcases ho with ⟨hab, hbq⟩ | ⟨hbq, hqa⟩ | ⟨hqa, hab⟩
  · exact Or.inr ⟨⟨fun h => (not_lt_of_ge (hab.trans hbq).le h).elim,
      fun h => (not_lt_of_ge hbq.le h).elim⟩, hab⟩
  · exact Or.inl ⟨hqa, hbq.le⟩
  · exact Or.inr ⟨⟨fun _ => hqa.trans hab, fun _ => hqa⟩, hab⟩

theorem endAngle_le_cut {q a : ℝ} (hq : q ∈ Ioc (-Real.pi) Real.pi)
    (ha : a ∈ Ioc (-Real.pi) Real.pi) : endAngle q a ≤ endAngle q q := by
  by_cases hqa : q < a
  · simp only [endAngle, ite_eq_left hqa, lt_self_iff_false, ite_false, sub_self, zero_add]
    linarith [ha.2, hq.1]
  · simp only [endAngle, ite_eq_right hqa, lt_self_iff_false, ite_false, sub_self, zero_add]
    linarith [le_of_not_gt hqa]

theorem exists_monotone_slope_chart {μ : PlaneNorm}
    {s : ℕ → Plane →L[ℝ] ℝ} {r : Plane →L[ℝ] ℝ}
    (hs : ∀ n, IsSupporting μ (s n)) (hr : IsSupporting μ r)
    (hmono : (∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW (s n) (s (n + 1)) r) ∨
      ∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW r (s (n + 1)) (s n)) :
    ∃ f : ℕ → ℝ, (Monotone f ∨ Antitone f) ∧
      (∀ i j, f i = f j → s i = s j) ∧
      ∀ i j k, f i < f j → f j < f k → SlopeCCW (s i) (s j) (s k) := by
  have hsn (n : ℕ) := isSupporting_ne_zero_slopeComplex (hs n)
  have hrn := isSupporting_ne_zero_slopeComplex hr
  rcases hmono with hm | hm
  · let f : ℕ → ℝ := fun n => endAngle (slopeComplex r).arg (slopeComplex (s n)).arg
    refine ⟨f, Or.inl (monotone_nat_of_le_succ fun n => ?_), ?_, ?_⟩
    · rcases hm n with heq | heq | ho
      · simp only [f, heq, le_refl]
      · change endAngle (slopeComplex r).arg (slopeComplex (s n)).arg ≤
          endAngle (slopeComplex r).arg (slopeComplex (s (n + 1))).arg
        rw [heq]
        exact endAngle_le_cut (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _)
      · exact (endAngle_lt_of_cyclicAngle (Complex.arg_mem_Ioc _)
          (Complex.arg_mem_Ioc _)
          ((slopeCCW_iff_cyclicAngle (hsn n) (hsn (n + 1)) hrn).mp ho)).le
    · intro i j hij
      exact eq_of_slopeComplex_arg_eq (hs i) (hs j)
        (endAngle_injectiveOn _ (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _) hij)
    · intro i j k hij hjk
      exact (slopeCCW_iff_cyclicAngle (hsn i) (hsn j) (hsn k)).mpr
        (cyclicAngle_of_endAngle_lt (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _)
          (Complex.arg_mem_Ioc _) hij hjk)
  · let f : ℕ → ℝ := fun n => cutAngle (slopeComplex r).arg (slopeComplex (s n)).arg
    refine ⟨f, Or.inr (antitone_nat_of_succ_le fun n => ?_), ?_, ?_⟩
    · rcases hm n with heq | heq | ho
      · simp only [f, heq, le_refl]
      · have hnonneg := (cutAngle_mem (Complex.arg_mem_Ioc (slopeComplex r))
          (Complex.arg_mem_Ioc (slopeComplex (s n)))).1
        simpa only [f, heq, cutAngle, le_refl, ite_true, sub_self] using hnonneg
      · exact (cutAngle_lt_of_cyclicGap (Complex.arg_mem_Ioc _)
          (Complex.arg_mem_Ioc _)
          ((slopeCCW_iff_cyclicAngle (hsn n) hrn (hsn (n + 1))).mp
            (slopeCCW_rotate (slopeCCW_rotate ho)))).le
    · intro i j hij
      exact eq_of_slopeComplex_arg_eq (hs i) (hs j)
        (cutAngle_injectiveOn _ (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _) hij)
    · intro i j k hij hjk
      exact (slopeCCW_iff_cyclicAngle (hsn i) (hsn j) (hsn k)).mpr
        (cyclicAngle_of_cutAngle_lt (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _)
          (Complex.arg_mem_Ioc _) hij hjk)

theorem exists_subsequence_of_successive_changes {α : Type*} {f : ℕ → α}
    (hf : ∀ m, ∃ n, m < n ∧ f n ≠ f m) :
    ∃ p : ℕ → ℕ, StrictMono p ∧
      (∀ k, f (p (k + 1)) ≠ f (p k)) ∧
      ∀ k n, p k ≤ n → n < p (k + 1) → f n = f (p k) := by
  classical
  let next : ℕ → ℕ := fun m => Nat.find (hf m)
  have hn (m : ℕ) : m < next m ∧ f (next m) ≠ f m := Nat.find_spec (hf m)
  let p : ℕ → ℕ := fun k => next^[k] 0
  have hpstep (k : ℕ) : p (k + 1) = next (p k) := Function.iterate_succ_apply' _ _ _
  have hp : StrictMono p := strictMono_nat_of_lt_succ fun k => by
    rw [hpstep]
    exact (hn _).1
  refine ⟨p, hp, fun k => by rw [hpstep]; exact (hn _).2, ?_⟩
  intro k n hkn hnk
  by_cases heq : n = p k
  · rw [heq]
  · have hlt : p k < n := lt_of_le_of_ne hkn (Ne.symm heq)
    have hmin := Nat.find_min (hf (p k)) (show n < next (p k) by rwa [hpstep] at hnk)
    exact Classical.not_not.mp (fun hne => hmin ⟨hlt, hne⟩)

theorem tendsto_of_constant_blocks {α β : Type*} [TopologicalSpace β]
    {f : ℕ → α} {b : ℕ → β} {p : ℕ → ℕ} (hp : StrictMono p)
    (hblocks : ∀ k n, p k ≤ n → n < p (k + 1) → f n = f (p k))
    (hsame : ∀ i j, f i = f j → b i = b j) {c : β}
    (hlim : Tendsto (fun k => b (p k)) atTop (𝓝 c)) :
    Tendsto b atTop (𝓝 c) := by
  classical
  refine tendsto_def.mpr fun u hu => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually_mem hu)
  filter_upwards [eventually_ge_atTop (p N)] with n hn
  let k := Nat.findGreatest (fun k => p k ≤ n) n
  have hNn : N ≤ n := (hp.id_le N).trans hn
  have hNk : N ≤ k := Nat.le_findGreatest hNn hn
  have hkn : p k ≤ n := Nat.findGreatest_spec (P := fun k => p k ≤ n) hNn hn
  have hnk : n < p (k + 1) := by
    by_contra h
    have hpk : p (k + 1) ≤ n := le_of_not_gt h
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k)
      ((hp.id_le (k + 1)).trans hpk) hpk
  change b n ∈ u
  rw [hsame n (p k) (hblocks k n hkn hnk)]
  exact hN k hNk

end AhlbergHoffman.A2.PartA
