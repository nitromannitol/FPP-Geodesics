/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Elementary inputs of `div_gain`

Poisson-binomial weights (total mass, Chebyshev tail), an exponential bound for a product, the divergence of
`∑ 1 / ((j + 2) log (j + 2))` and a summation by parts.
-/

@[expose] public section

open Finset

namespace AhlbergHoffman.Bigeo.Part2

/-- Poisson-binomial weights sum to one. -/
theorem poissonBinomial_sum_eq_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (θ : ι → ℝ) :
    ∑ A ∈ s.powerset, (∏ i ∈ A, θ i) * ∏ i ∈ s \ A, (1 - θ i) = 1 := by
  have := Finset.prod_add θ (fun i => 1 - θ i) s
  simp only [add_sub_cancel, Finset.prod_const_one] at this
  exact this.symm

/-- The Poisson-binomial weight of `A ⊆ s`. -/
noncomputable def pbW {ι : Type*} [DecidableEq ι] (s : Finset ι) (θ : ι → ℝ) (A : Finset ι) : ℝ :=
  (∏ i ∈ A, θ i) * ∏ i ∈ s \ A, (1 - θ i)

/-- The expectation of `h` under the Poisson-binomial weights on `s`. -/
noncomputable def pbE {ι : Type*} [DecidableEq ι] (s : Finset ι) (θ : ι → ℝ)
    (h : Finset ι → ℝ) : ℝ :=
  ∑ A ∈ s.powerset, pbW s θ A * h A

theorem pbE_insert {ι : Type*} [DecidableEq ι] {s : Finset ι} {a : ι} (ha : a ∉ s) (θ : ι → ℝ)
    (h : Finset ι → ℝ) :
    pbE (insert a s) θ h = (1 - θ a) * pbE s θ h + θ a * pbE s θ (fun A => h (insert a A)) := by
  unfold pbE
  rw [Finset.sum_powerset_insert ha, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun t ht => ?_
    have hat : a ∉ t := fun h' => ha (Finset.mem_powerset.1 ht h')
    have hat' : insert a s \ t = insert a (s \ t) := by
      rw [Finset.insert_sdiff_of_notMem _ hat]
    have hnot : a ∉ s \ t := fun h' => ha (Finset.mem_sdiff.1 h').1
    simp only [pbW, hat', Finset.prod_insert hnot]
    ring
  · refine Finset.sum_congr rfl fun t ht => ?_
    have hat : a ∉ t := fun h' => ha (Finset.mem_powerset.1 ht h')
    have hat' : insert a s \ insert a t = s \ t := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd (Or.inl h1) h2
        · exact ⟨h1, fun h3 => h2 (Or.inr h3)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inr h1, fun h3 => h3.elim (fun e => ha (e ▸ h1)) h2⟩
    simp only [pbW, Finset.prod_insert hat, hat']
    ring

theorem pbE_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (θ : ι → ℝ) :
    pbE s θ (fun _ => 1) = 1 := by
  simpa [pbE, pbW] using poissonBinomial_sum_eq_one s θ

theorem pbE_add {ι : Type*} [DecidableEq ι] (s : Finset ι) (θ : ι → ℝ) (f g : Finset ι → ℝ) :
    pbE s θ (fun A => f A + g A) = pbE s θ f + pbE s θ g := by
  simp [pbE, mul_add, Finset.sum_add_distrib]

theorem pbE_const_mul {ι : Type*} [DecidableEq ι] (s : Finset ι) (θ : ι → ℝ) (c : ℝ)
    (f : Finset ι → ℝ) : pbE s θ (fun A => c * f A) = c * pbE s θ f := by
  simp only [pbE, Finset.mul_sum]
  exact Finset.sum_congr rfl fun A _ => by ring

theorem pbE_mean {ι : Type*} [DecidableEq ι] (s : Finset ι) (θ : ι → ℝ) :
    pbE s θ (fun A => (A.card : ℝ)) = ∑ i ∈ s, θ i := by
  induction s using Finset.induction_on with
  | empty => simp [pbE, pbW]
  | insert a s ha ih =>
    rw [pbE_insert ha, Finset.sum_insert ha, ← ih]
    have h1 : pbE s θ (fun A => ((insert a A).card : ℝ)) = pbE s θ (fun A => (A.card : ℝ) + 1) := by
      unfold pbE
      refine Finset.sum_congr rfl fun A hA => ?_
      have : a ∉ A := fun h' => ha (Finset.mem_powerset.1 hA h')
      simp only [Finset.card_insert_of_notMem this]; push_cast; rfl
    rw [h1, pbE_add, pbE_one]
    ring

theorem pbE_sq {ι : Type*} [DecidableEq ι] (s : Finset ι) (θ : ι → ℝ) (c : ℝ)
    (hV : pbE s θ (fun A => ((A.card : ℝ) - ∑ i ∈ s, θ i) ^ 2) = ∑ i ∈ s, θ i * (1 - θ i)) :
    pbE s θ (fun A => ((A.card : ℝ) - c) ^ 2) = ∑ i ∈ s, θ i * (1 - θ i) + (∑ i ∈ s, θ i - c) ^ 2 := by
  have h : ∀ A : Finset ι, ((A.card : ℝ) - c) ^ 2 =
      ((A.card : ℝ) - ∑ i ∈ s, θ i) ^ 2 + (2 * (∑ i ∈ s, θ i - c)) * ((A.card : ℝ) - ∑ i ∈ s, θ i)
        + (∑ i ∈ s, θ i - c) ^ 2 * 1 := fun A => by ring
  have hm : pbE s θ (fun A => (A.card : ℝ) - ∑ i ∈ s, θ i) = 0 := by
    have : (fun A : Finset ι => (A.card : ℝ) - ∑ i ∈ s, θ i) =
        fun A => (A.card : ℝ) + (-(∑ i ∈ s, θ i)) * 1 := by
      funext A; ring
    rw [this, pbE_add, pbE_const_mul, pbE_one, pbE_mean]; ring
  simp only [h]
  rw [pbE_add, pbE_add, pbE_const_mul, pbE_const_mul, pbE_one, hV, hm]
  ring

theorem pbE_var {ι : Type*} [DecidableEq ι] (s : Finset ι) (θ : ι → ℝ) :
    pbE s θ (fun A => ((A.card : ℝ) - ∑ i ∈ s, θ i) ^ 2) = ∑ i ∈ s, θ i * (1 - θ i) := by
  induction s using Finset.induction_on with
  | empty => simp [pbE, pbW]
  | insert a s ha ih =>
    rw [pbE_insert ha]
    have h1 : pbE s θ (fun A => (((insert a A).card : ℝ) - ∑ i ∈ insert a s, θ i) ^ 2) =
        pbE s θ (fun A => ((A.card : ℝ) - (∑ i ∈ insert a s, θ i - 1)) ^ 2) := by
      unfold pbE
      refine Finset.sum_congr rfl fun A hA => ?_
      have : a ∉ A := fun h' => ha (Finset.mem_powerset.1 hA h')
      simp only [Finset.card_insert_of_notMem this]; push_cast; ring_nf
    rw [h1, pbE_sq s θ _ ih, pbE_sq s θ _ ih, Finset.sum_insert ha, Finset.sum_insert ha]
    ring

/-- Chebyshev for a sum of independent Bernoulli variables (variance ≤ mean). -/
theorem poissonBinomial_tail_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (θ : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ θ i) (h1 : ∀ i ∈ s, θ i ≤ 1) (K : ℝ) (hK : K < ∑ i ∈ s, θ i) :
    ∑ A ∈ s.powerset.filter (fun A => (A.card : ℝ) < K), (∏ i ∈ A, θ i) * ∏ i ∈ s \ A, (1 - θ i) ≤
      (∑ i ∈ s, θ i) / ((∑ i ∈ s, θ i) - K) ^ 2 := by
  have hpos : 0 < (∑ i ∈ s, θ i) - K := sub_pos.2 hK
  have hw : ∀ A ∈ s.powerset, 0 ≤ pbW s θ A := by
    intro A hA
    have hAs := Finset.mem_powerset.1 hA
    refine mul_nonneg (Finset.prod_nonneg fun i hi => h0 i (hAs hi))
      (Finset.prod_nonneg fun i hi => ?_)
    have := Finset.mem_sdiff.1 hi
    exact sub_nonneg.2 (h1 i this.1)
  rw [le_div_iff₀ (by positivity), Finset.sum_mul]
  have hvar : ∑ i ∈ s, θ i * (1 - θ i) ≤ ∑ i ∈ s, θ i :=
    Finset.sum_le_sum fun i hi => by nlinarith [h0 i hi, h1 i hi]
  calc ∑ A ∈ s.powerset.filter (fun A => (A.card : ℝ) < K),
        ((∏ i ∈ A, θ i) * ∏ i ∈ s \ A, (1 - θ i)) * ((∑ i ∈ s, θ i) - K) ^ 2
      ≤ ∑ A ∈ s.powerset.filter (fun A => (A.card : ℝ) < K),
        pbW s θ A * ((A.card : ℝ) - ∑ i ∈ s, θ i) ^ 2 := by
        refine Finset.sum_le_sum fun A hA => ?_
        rw [Finset.mem_filter] at hA
        refine mul_le_mul_of_nonneg_left ?_ (hw A hA.1)
        nlinarith [hA.2]
    _ ≤ ∑ A ∈ s.powerset, pbW s θ A * ((A.card : ℝ) - ∑ i ∈ s, θ i) ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun A hA _ => ?_
        exact mul_nonneg (hw A hA) (sq_nonneg _)
    _ = ∑ i ∈ s, θ i * (1 - θ i) := pbE_var s θ
    _ ≤ ∑ i ∈ s, θ i := hvar

theorem prod_one_sub_le_exp_neg_sum {ι : Type*} (s : Finset ι) (θ : ι → ℝ)
    (h1 : ∀ i ∈ s, θ i ≤ 1) : ∏ i ∈ s, (1 - θ i) ≤ Real.exp (-∑ i ∈ s, θ i) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i hi => sub_nonneg.2 (h1 i hi)) fun i hi => ?_
  have := Real.add_one_le_exp (-θ i)
  linarith

/-- The divergent series of the proof of `div_gain`. -/
theorem tendsto_sum_inv_mul_log :
    Filter.Tendsto (fun d : ℕ => ∑ j ∈ Finset.range d, 1 / (((j : ℝ) + 2) * Real.log ((j : ℝ) + 2)))
      Filter.atTop Filter.atTop := by
  have hL : ∀ j : ℕ, 0 < Real.log ((j : ℝ) + 2) := fun j =>
    Real.log_pos (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith)
  have hstep : ∀ j : ℕ, Real.log (Real.log ((j + 1 : ℕ) + 2)) - Real.log (Real.log ((j : ℝ) + 2)) ≤
      1 / (((j : ℝ) + 2) * Real.log ((j : ℝ) + 2)) := by
    intro j
    have hj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have hlj := hL j
    have hlj1 := hL (j + 1)
    rw [← Real.log_div hlj1.ne' hlj.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hlj1 hlj)).trans ?_
    have hd : Real.log (((j + 1 : ℕ) : ℝ) + 2) - Real.log ((j : ℝ) + 2) ≤ 1 / ((j : ℝ) + 2) := by
      have : ((j + 1 : ℕ) : ℝ) + 2 = ((j : ℝ) + 2) * (1 + 1 / ((j : ℝ) + 2)) := by
        push_cast; field_simp; ring
      rw [this, Real.log_mul hj.ne' (by positivity)]
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / ((j : ℝ) + 2) by positivity)
      linarith
    rw [div_sub_one hlj.ne', one_div, mul_inv, mul_comm, ← one_div]
    rw [div_le_iff₀ hlj]
    calc _ ≤ (1 / ((j : ℝ) + 2)) := hd
      _ = _ := by field_simp
  have hsum : ∀ d : ℕ, Real.log (Real.log ((d : ℝ) + 2)) - Real.log (Real.log ((0 : ℕ) + 2 : ℝ)) ≤
      ∑ j ∈ Finset.range d, 1 / (((j : ℝ) + 2) * Real.log ((j : ℝ) + 2)) := by
    intro d
    have := Finset.sum_range_sub (fun j : ℕ => Real.log (Real.log ((j : ℝ) + 2))) d
    rw [← this]
    refine Finset.sum_le_sum fun j _ => ?_
    have := hstep j
    push_cast at this ⊢
    exact this
  have hlim : Filter.Tendsto
      (fun d : ℕ => Real.log (Real.log ((d : ℝ) + 2)) - Real.log (Real.log ((0 : ℕ) + 2 : ℝ)))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_add_const_right _ _ ?_
    refine Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp ?_)
    exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact Filter.tendsto_atTop_mono hsum hlim

/-- Summation by parts with partial sums at least half (used in the proof of `div_gain`). -/
theorem sum_Ico_le_two_mul_sum_mul {a f : ℕ → ℝ} {n₀ d : ℕ} (hn₀ : n₀ ≤ d) (ha : ∀ j, 0 ≤ a j)
    (hf : Antitone f) (hf0 : ∀ j, 0 ≤ f j)
    (hA : ∀ m, n₀ ≤ m → m ≤ d → (m : ℝ) ≤ 2 * ∑ j ∈ Finset.range m, a j) :
    ∑ m ∈ Finset.Ico n₀ d, f m ≤ 2 * ∑ j ∈ Finset.range d, a j * f j := by
  set A : ℕ → ℝ := fun m => ∑ j ∈ Finset.range m, a j with hAdef
  have hA0 : ∀ m, 0 ≤ A m := fun m => Finset.sum_nonneg fun j _ => ha j
  have habel : ∀ d : ℕ, ∑ j ∈ Finset.range d, a j * f j =
      A d * f d + ∑ j ∈ Finset.range d, A (j + 1) * (f j - f (j + 1)) := by
    intro d
    induction d with
    | zero => simp [hAdef]
    | succ d ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have : A (d + 1) = A d + a d := Finset.sum_range_succ _ _
      rw [this]; ring
  have hdiff : ∀ j, 0 ≤ f j - f (j + 1) := fun j => sub_nonneg.2 (hf (Nat.le_succ j))
  -- the auxiliary comparison sum
  have hg : ∀ d, n₀ ≤ d → ∑ m ∈ Finset.Ico n₀ d, f m ≤
      d * f d + ∑ j ∈ Finset.range d, (if n₀ ≤ j + 1 then ((j : ℝ) + 1) * (f j - f (j + 1)) else 0) := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base =>
      simp only [Finset.Ico_self, Finset.sum_empty]
      refine add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hf0 _)) (Finset.sum_nonneg fun j _ => ?_)
      split_ifs
      · exact mul_nonneg (by positivity) (hdiff j)
      · exact le_rfl
    | succ d hd ih =>
      rw [Finset.sum_Ico_succ_top hd, Finset.sum_range_succ, ite_eq_left (by omega)]
      push_cast
      nlinarith [ih]
  have hmain : (d : ℝ) * f d / 2 + ∑ j ∈ Finset.range d,
      (if n₀ ≤ j + 1 then ((j : ℝ) + 1) * (f j - f (j + 1)) else 0) / 2 ≤
      ∑ j ∈ Finset.range d, a j * f j := by
    rw [habel]
    have h1 : (d : ℝ) * f d / 2 ≤ A d * f d := by
      have := hA d hn₀ le_rfl
      nlinarith [hf0 d]
    have h2 : ∑ j ∈ Finset.range d,
        (if n₀ ≤ j + 1 then ((j : ℝ) + 1) * (f j - f (j + 1)) else 0) / 2 ≤
        ∑ j ∈ Finset.range d, A (j + 1) * (f j - f (j + 1)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjd : j + 1 ≤ d := Finset.mem_range.1 hj
      split_ifs with hc
      · have := hA (j + 1) hc hjd
        push_cast at this
        nlinarith [hdiff j]
      · simpa using mul_nonneg (hA0 (j + 1)) (hdiff j)
    linarith
  have := hg d hn₀
  rw [← Finset.sum_div] at hmain
  linarith

end AhlbergHoffman.Bigeo.Part2
