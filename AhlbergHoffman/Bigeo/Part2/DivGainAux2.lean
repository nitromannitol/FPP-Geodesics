/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part2.DivGainAux
public import AhlbergHoffman.Bigeo.Part2.SelectedAux

/-!
# Helpers for P2-17: bounds on the posterior success probabilities and their sums
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- `f j = 1 / ((j + 2) log (j + 2))`. -/
noncomputable def fGain (j : ℕ) : ℝ := 1 / (((j : ℝ) + 2) * Real.log ((j : ℝ) + 2))

theorem fGain_pos (j : ℕ) : 0 < fGain j := by
  have : 0 < Real.log ((j : ℝ) + 2) := Real.log_pos (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith)
  unfold fGain; positivity

theorem fGain_antitone : Antitone fGain := by
  intro a b hab
  have ha : 0 < Real.log ((a : ℝ) + 2) := Real.log_pos (by have : (0 : ℝ) ≤ a := Nat.cast_nonneg a; linarith)
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  unfold fGain
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact mul_le_mul (by linarith) (Real.log_le_log (by linarith) (by linarith)) ha.le (by positivity)

theorem δ_eq (S : PertSetup μ D₀) (h : ℕ) : S.δ h = S.η * fGain h := by
  unfold PertSetup.δ fGain; ring

theorem δ_pos (S : PertSetup μ D₀) (hη : 0 < S.η) (h : ℕ) : 0 < S.δ h := by
  rw [δ_eq]; exact mul_pos hη (fGain_pos h)

theorem δ_anti (S : PertSetup μ D₀) (hη : 0 < S.η) {h h' : ℕ} (hh : h ≤ h') : S.δ h' ≤ S.δ h := by
  rw [δ_eq, δ_eq]; exact mul_le_mul_of_nonneg_left (fGain_antitone hh) hη.le

theorem pb_nonneg (S : PertSetup μ D₀) (P : Measure Config) : 0 ≤ S.pb P := ENNReal.toReal_nonneg

theorem postProb_nonneg (S : PertSetup μ D₀) (P : Measure Config) (hη : 0 < S.η) (e : Edge) (t : ℝ≥0) :
    0 ≤ S.postProb P e t := by
  unfold PertSetup.postProb
  split_ifs
  · exact div_nonneg (δ_pos S hη _).le (add_nonneg (pb_nonneg S P) (δ_pos S hη _).le)
  · exact le_rfl

theorem postProb_le_one (S : PertSetup μ D₀) (P : Measure Config) (hη : 0 < S.η) (e : Edge) (t : ℝ≥0) :
    S.postProb P e t ≤ 1 := by
  unfold PertSetup.postProb
  split_ifs
  · have := δ_pos S hη (S.height e)
    have := pb_nonneg S P
    rw [div_le_one (by linarith)]; linarith
  · exact zero_le_one

/-- The constant `γ₀ = η / (p_b + δ₀)`. -/
noncomputable def gamma₀ (S : PertSetup μ D₀) (P : Measure Config) : ℝ := S.η / (S.pb P + S.δ 0)

theorem gamma₀_pos (S : PertSetup μ D₀) (P : Measure Config) (hη : 0 < S.η) : 0 < gamma₀ S P := by
  unfold gamma₀
  exact div_pos hη (by linarith [pb_nonneg S P, δ_pos S hη 0])

/-- Lower bound for the posterior probability of a weight-usable edge of height at most `n + 1`. -/
theorem postProb_lower (S : PertSetup μ D₀) (P : Measure Config) (hη : 0 < S.η) {e : Edge} {n : ℕ}
    (he : S.height e ≤ n + 1) {t : ℝ≥0} (ht : S.b₀ ≤ t) :
    gamma₀ S P * fGain (n + 1) ≤ S.postProb P e t := by
  unfold PertSetup.postProb
  rw [ite_eq_left ht]
  have h1 : S.δ (n + 1) ≤ S.δ (S.height e) := δ_anti S hη he
  have h0 : S.δ (S.height e) ≤ S.δ 0 := δ_anti S hη (Nat.zero_le _)
  have p0 := pb_nonneg S P
  have d1 := δ_pos S hη (n + 1)
  have d2 := δ_pos S hη (S.height e)
  have d0 := δ_pos S hη 0
  have hg : gamma₀ S P * fGain (n + 1) = S.δ (n + 1) / (S.pb P + S.δ 0) := by
    unfold gamma₀; rw [δ_eq S (n + 1)]; ring
  rw [hg]
  calc S.δ (n + 1) / (S.pb P + S.δ 0) ≤ S.δ (n + 1) / (S.pb P + S.δ (S.height e)) :=
        div_le_div_of_nonneg_left d1.le (by linarith) (by linarith)
    _ ≤ S.δ (S.height e) / (S.pb P + S.δ (S.height e)) :=
        div_le_div_of_nonneg_right h1 (by linarith)

/-- The lower bound `m_d`. -/
noncomputable def mGain (S : PertSetup μ D₀) (P : Measure Config) (d : ℕ) : ℝ :=
  gamma₀ S P / 2 * ∑ m ∈ Finset.Ico S.n₀ d, fGain (m + 1)

theorem tendsto_mGain (S : PertSetup μ D₀) (P : Measure Config) (hη : 0 < S.η) :
    Tendsto (mGain S P) atTop atTop := by
  have h1 := tendsto_sum_inv_mul_log
  have h2 : Tendsto (fun d : ℕ => ∑ m ∈ Finset.Ico S.n₀ d, fGain (m + 1)) atTop atTop := by
    have h3 : Tendsto (fun d : ℕ => ∑ j ∈ Finset.range (d + 1), fGain j) atTop atTop :=
      h1.comp (tendsto_add_atTop_nat 1)
    have h4 : ∀ d : ℕ, S.n₀ ≤ d →
        ∑ j ∈ Finset.range (d + 1), fGain j - (∑ j ∈ Finset.range (S.n₀ + 1), fGain j) =
          ∑ m ∈ Finset.Ico S.n₀ d, fGain (m + 1) := by
      intro d hd
      rw [Finset.sum_range_succ' _ d, Finset.sum_range_succ' _ S.n₀]
      have := Finset.sum_Ico_eq_sub (fun m => fGain (m + 1)) hd
      rw [this]; ring
    refine Tendsto.congr' ?_ (tendsto_atTop_add_const_right _ (-(∑ j ∈ Finset.range (S.n₀ + 1), fGain j)) h3)
    filter_upwards [eventually_ge_atTop S.n₀] with d hd
    rw [← h4 d hd]; ring
  exact h2.const_mul_atTop (div_pos (gamma₀_pos S P hη) two_pos)

/-- **Lower bound for the sum of the posterior probabilities along the first `d` edges.** -/
theorem sum_postProb_lower (S : PertSetup μ D₀) (P : Measure Config) (hη : 0 < S.η) (e : ℕ → Edge)
    (y : Config) {R d : ℕ} (hd : d ≤ R) (hn : S.n₀ ≤ d)
    (hh : ∀ n, n < R → S.height (e n) ≤ n + 1)
    (hu : ∀ m, S.n₀ ≤ m → m ≤ R →
      m ≤ 2 * ((Finset.range m).filter fun j => S.b₀ ≤ y (e j)).card) :
    mGain S P d ≤ ∑ j ∈ Finset.range d, S.postProb P (e j) (y (e j)) := by
  classical
  set a : ℕ → ℝ := fun j => if S.b₀ ≤ y (e j) then 1 else 0 with ha
  have hsum : ∀ m, ∑ j ∈ Finset.range m, a j = (((Finset.range m).filter fun j => S.b₀ ≤ y (e j)).card : ℝ) := by
    intro m
    simp [ha, Finset.sum_boole]
  have hA : ∀ m, S.n₀ ≤ m → m ≤ d → (m : ℝ) ≤ 2 * ∑ j ∈ Finset.range m, a j := by
    intro m h1 h2
    rw [hsum]
    exact_mod_cast hu m h1 (h2.trans hd)
  have hkey := sum_Ico_le_two_mul_sum_mul (a := a) (f := fun j => fGain (j + 1)) (n₀ := S.n₀) (d := d) hn
    (fun j => by simp only [ha]; split_ifs <;> norm_num) (fun x y hxy => fGain_antitone (Nat.succ_le_succ hxy))
    (fun j => (fGain_pos _).le) hA
  have hγ := gamma₀_pos S P hη
  have hle : ∑ j ∈ Finset.range d, gamma₀ S P * (a j * fGain (j + 1)) ≤
      ∑ j ∈ Finset.range d, S.postProb P (e j) (y (e j)) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hjR : j < R := lt_of_lt_of_le (Finset.mem_range.1 hj) hd
    by_cases hb : S.b₀ ≤ y (e j)
    · simp only [ha, hb, ite_true, one_mul]
      exact postProb_lower S P hη (hh j hjR) hb
    · simp only [ha, hb, ite_false, zero_mul, mul_zero]
      exact postProb_nonneg S P hη _ _
  rw [← Finset.mul_sum] at hle
  unfold mGain
  calc gamma₀ S P / 2 * ∑ m ∈ Finset.Ico S.n₀ d, fGain (m + 1)
      ≤ gamma₀ S P / 2 * (2 * ∑ j ∈ Finset.range d, a j * fGain (j + 1)) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = gamma₀ S P * ∑ j ∈ Finset.range d, a j * fGain (j + 1) := by ring
    _ ≤ _ := hle

end AhlbergHoffman.Bigeo.Part2
