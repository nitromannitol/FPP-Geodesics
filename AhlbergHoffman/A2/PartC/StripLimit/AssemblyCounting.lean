/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.StripLimit.AssemblyMarks
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Stationary marks bounded by a sublinear ray packing -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology Classical

namespace AhlbergHoffman.A2.PartC.StripLimit

theorem integrable_rayPacking {P : Measure Config} [IsProbabilityMeasure P]
    (hmeas : ∀ n, Measurable fun ω => rayPacking ω n) (n : ℕ) :
    Integrable (fun ω => (rayPacking ω n : ℝ)) P := by
  apply Integrable.of_mem_Icc 0 (((2 * n + 1) ^ 2 : ℕ) : ℝ)
    ((MeasurableEmbedding.natCast (α := ℝ)).measurable.comp (hmeas n)).aemeasurable
  filter_upwards [] with ω
  obtain ⟨g, hg, hd⟩ := exists_rayPacking ω n
  refine ⟨Nat.cast_nonneg _, ?_⟩
  change (rayPacking ω n : ℝ) ≤ (((2 * n + 1) ^ 2 : ℕ) : ℝ)
  exact_mod_cast le_sq_of_pairwise_disjoint g (fun i => (hg i).2.2) hd

theorem ae_no_marks_of_card_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Config} [IsProbabilityMeasure P]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {σ : Ω → Ω}
    (hσ : MeasurePreserving σ Q Q) {π : Ω → Config} (hπ : MeasurePreserving π Q P)
    {E : ℤ → Set Ω} (hE : ∀ i, MeasurableSet (E i))
    (hcov : ∀ w i, σ w ∈ E i ↔ w ∈ E (i + 1))
    {M : ℕ} (hM : 0 < M)
    (hmeas : ∀ n, Measurable fun ω => rayPacking ω n)
    (hsub : Tendsto (fun n : ℕ => (∫ ω, (rayPacking ω n : ℝ) ∂P) / n) atTop (𝓝 0))
    (hcount : ∀ n : ℕ, ∀ᵐ w ∂Q,
      ((Finset.range (n + 1)).filter fun j : ℕ => w ∈ E (j : ℤ)).card ≤
        rayPacking (π w) (n * M)) :
    ∀ᵐ w ∂Q, ∀ i, w ∉ E i := by
  classical
  have hstep (i : ℤ) : Q (E (i + 1)) = Q (E i) := by
    have he : σ ⁻¹' E i = E (i + 1) := Set.ext fun w => hcov w i
    rw [← he]
    exact hσ.measure_preimage (hE i).nullMeasurableSet
  have hprob (i : ℤ) : Q (E i) = Q (E 0) := by
    induction i using Int.induction_on with
    | zero => rfl
    | succ i ih => exact (hstep i).trans ih
    | pred i ih =>
      have he : Q (E (-(i : ℤ) - 1)) = Q (E (-(i : ℤ))) := by
        simpa only [sub_add_cancel] using (hstep (-(i : ℤ) - 1)).symm
      exact he.trans ih
  have hbound (n : ℕ) : ((n : ℝ) + 1) * Q.real (E 0) ≤
      ∫ ω, (rayPacking ω (n * M) : ℝ) ∂P := by
    let T := Finset.range (n + 1)
    let f : Ω → ℝ := fun w => ∑ j ∈ T, (E (j : ℤ)).indicator (fun _ : Ω => (1 : ℝ)) w
    have hf : Integrable f Q := integrable_finsetSum T fun j _ =>
      (integrable_const (1 : ℝ)).indicator (hE (j : ℤ))
    have hK := integrable_rayPacking (P := P) hmeas (n * M)
    have hKQ : Integrable (fun w => (rayPacking (π w) (n * M) : ℝ)) Q :=
      hπ.integrable_comp_of_integrable hK
    have hmono : f ≤ᵐ[Q] fun w => (rayPacking (π w) (n * M) : ℝ) := by
      filter_upwards [hcount n] with w hw
      have he : f w = (((T.filter fun j : ℕ => w ∈ E (j : ℤ)).card : ℕ) : ℝ) := by
        simp [f, Set.indicator_apply, Finset.sum_boole]
      rw [he]
      exact_mod_cast hw
    have hint : ∫ w, f w ∂Q = ((n : ℝ) + 1) * Q.real (E 0) := by
      dsimp [f]
      rw [integral_finsetSum T (fun j _ =>
        (integrable_const (1 : ℝ)).indicator (hE (j : ℤ)))]
      calc
        (∑ j ∈ T, ∫ w, (E (j : ℤ)).indicator (fun _ : Ω => (1 : ℝ)) w ∂Q) =
            ∑ _j ∈ T, Q.real (E 0) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [integral_indicator_const (1 : ℝ) (hE (j : ℤ)), smul_eq_mul, mul_one]
          exact congrArg ENNReal.toReal (hprob j)
        _ = ((n : ℝ) + 1) * Q.real (E 0) := by simp [T]
    have hcomp : ∫ w, (rayPacking (π w) (n * M) : ℝ) ∂Q =
        ∫ ω, (rayPacking ω (n * M) : ℝ) ∂P := by
      have hm := hK.aestronglyMeasurable
      rw [← hπ.map_eq] at hm
      rw [← hπ.map_eq]
      exact (integral_map hπ.measurable.aemeasurable hm).symm
    simpa only [hint, hcomp] using integral_mono_ae hf hKQ hmono
  have hzero : Q.real (E 0) = 0 := by
    by_contra hne
    have hp : 0 < Q.real (E 0) := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hevent : ∀ᶠ n : ℕ in atTop,
        (∫ ω, (rayPacking ω n : ℝ) ∂P) / n < Q.real (E 0) / (2 * (M : ℝ)) :=
      hsub.eventually (isOpen_Iio.mem_nhds (div_pos hp (by positivity)))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
    let n := max N 1
    have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    have hlarge : N ≤ n * M := (le_max_left N 1).trans
      (Nat.le_mul_of_pos_right n hM)
    have hsmall := hN (n * M) hlarge
    have hnMr : (0 : ℝ) < (n * M : ℕ) := by exact_mod_cast Nat.mul_pos hn hM
    have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
    have hlt := (div_lt_iff₀ hnMr).mp hsmall
    rw [Nat.cast_mul] at hlt
    have he : Q.real (E 0) / (2 * (M : ℝ)) * ((n : ℝ) * M) =
        Q.real (E 0) * (n : ℝ) / 2 := by field_simp
    rw [he] at hlt
    have hb := hbound n
    nlinarith only [hb, hlt, hp, hnreal]
  have hmeasure : Q (E 0) = 0 := by
    have ht : (Q (E 0)).toReal = 0 := hzero
    exact (ENNReal.toReal_eq_zero_iff _).mp ht |>.resolve_right (measure_ne_top Q (E 0))
  apply ae_all_iff.2
  intro i
  rw [ae_iff]
  simpa only [not_not, Set.ofPred_mem_eq] using (hprob i).trans hmeasure

end AhlbergHoffman.A2.PartC.StripLimit
