/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Helpers: the summing lemma (8.3)

The deterministic part is the chain bound along the marks: for a sequence `z` of terms in `[0, L]`, vanishing off
the marks, with `z i ≤ A i j` at consecutive marks `i < j` and `A` additive, the sum of `z` over `[0, N]` is at most
`A a c + L` for some `a ≤ c ≤ N`. The probabilistic part truncates `Z` at a natural number `L`, bounds the
averages along the orbit pathwise, and applies reverse Fatou to the averages, whose expectation is the
expectation of the truncation by invariance.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.SummingLemmaAux

/-- The chain bound along the marks. Induction on the length of the window, keeping the last mark `c` and the
first mark `a` of the window. -/
theorem sum_le_of_marks (mk : ℕ → Prop) (z : ℕ → ℝ) (L : ℝ) (A : ℕ → ℕ → ℝ)
    (hA : ∀ i j k, i ≤ j → j ≤ k → A i j + A j k = A i k)
    (hzL : ∀ i, z i ≤ L) (hzm : ∀ i, ¬ mk i → z i = 0)
    (hzA : ∀ i j, i < j → mk i → mk j → (∀ m, i < m → m < j → ¬ mk m) → z i ≤ A i j) (N : ℕ) :
    ∃ a c, a ≤ c ∧ c ≤ N ∧ ∑ i ∈ Finset.range (N + 1), z i ≤ A a c + L := by
  have hAdiag : ∀ i, A i i = 0 := fun i => by
    have := hA i i i le_rfl le_rfl
    linarith
  have key : ∀ N, ∃ a c, a ≤ c ∧ c ≤ N ∧ (∀ m, c < m → m ≤ N → ¬ mk m) ∧
      (mk c ∨ ∀ m ≤ N, ¬ mk m) ∧ ∑ i ∈ Finset.range (N + 1), z i ≤ A a c + z c := by
    intro N
    induction N with
    | zero =>
      refine ⟨0, 0, le_rfl, le_rfl, fun m h1 h2 => absurd h1 (by omega), ?_, ?_⟩
      · by_cases h : mk 0
        · exact Or.inl h
        · right
          intro m hm
          have : m = 0 := by omega
          subst this
          exact h
      · simp [hAdiag]
    | succ n ih =>
      obtain ⟨a, c, hac, hcn, hno, hmk, hsum⟩ := ih
      rw [Finset.sum_range_succ]
      by_cases hn : mk (n + 1)
      · rcases hmk with hc | hnone
        · refine ⟨a, n + 1, by omega, le_rfl, fun m h1 h2 => by omega, Or.inl hn, ?_⟩
          have h1 := hzA c (n + 1) (by omega) hc hn (fun m h1 h2 => hno m h1 (by omega))
          have h2 := hA a c (n + 1) hac (by omega)
          linarith
        · refine ⟨n + 1, n + 1, le_rfl, le_rfl, fun m h1 h2 => by omega, Or.inl hn, ?_⟩
          have h0 : ∑ i ∈ Finset.range (n + 1), z i = 0 :=
            Finset.sum_eq_zero fun i hi => hzm i (hnone i (by simpa [Nat.lt_succ_iff] using hi))
          rw [h0, hAdiag]
      · have hzn : z (n + 1) = 0 := hzm _ hn
        refine ⟨a, c, hac, by omega, fun m h1 h2 => ?_, ?_, ?_⟩
        · by_cases hmn : m ≤ n
          · exact hno m h1 hmn
          · have : m = n + 1 := by omega
            subst this
            exact hn
        · rcases hmk with hc | hnone
          · exact Or.inl hc
          · right
            intro m hm
            by_cases hmn : m ≤ n
            · exact hnone m hmn
            · have : m = n + 1 := by omega
              subst this
              exact hn
        · rw [hzn]
          linarith
  obtain ⟨a, c, hac, hcN, -, -, hsum⟩ := key N
  exact ⟨a, c, hac, hcN, by linarith [hzL c]⟩

/-- The pathwise bound on the truncated sums, from the chain bound and the linear growth of `A`. -/
theorem sum_trunc_le {Ω : Type*} (θ : Ω → Ω) (M : Set Ω) (Z : Ω → ℝ)
    (hZM : ∀ ω, ω ∉ M → Z ω = 0) (ω : Ω) (A : ℕ → ℕ → ℝ)
    (hA : ∀ i j k, i ≤ j → j ≤ k → A i j + A j k = A i k) (lam : ℝ) (hlam : 0 ≤ lam) (ε : ℕ → ℝ)
    (hε : ∀ N i j : ℕ, i ≤ j → j ≤ N → A i j ≤ ((j - i : ℕ) : ℝ) * lam + N * ε N)
    (hmark : ∀ i j : ℕ, i < j → θ^[i] ω ∈ M → θ^[j] ω ∈ M →
      (∀ m, i < m → m < j → θ^[m] ω ∉ M) → Z (θ^[i] ω) ≤ A i j)
    (L : ℝ) (hL : 0 ≤ L) (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), min (Z (θ^[i] ω)) L ≤ N * (lam + ε N) + L := by
  obtain ⟨a, c, hac, hcN, hsum⟩ := sum_le_of_marks (fun i => θ^[i] ω ∈ M)
    (fun i => min (Z (θ^[i] ω)) L) L A hA (fun i => min_le_right _ _)
    (fun i hi => by simp only [hZM _ hi]; exact min_eq_left hL)
    (fun i j hij hi hj hnone => (min_le_left _ _).trans (hmark i j hij hi hj hnone)) N
  have h1 := hε N a c hac hcN
  have h2 : ((c - a : ℕ) : ℝ) ≤ N := by exact_mod_cast (Nat.sub_le c a).trans hcN
  have h3 : ((c - a : ℕ) : ℝ) * lam ≤ N * lam := mul_le_mul_of_nonneg_right h2 hlam
  nlinarith

/-- The averages `u N = (N (λ + ε N) + L) / (N + 1)` of the bound tend to `λ`. -/
theorem tendsto_bound (lam L : ℝ) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ((N : ℝ) * (lam + ε N) + L) / ((N : ℝ) + 1)) atTop (𝓝 lam) := by
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop (1 : ℝ)
  have h2 : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h3 := (h1.mul ((tendsto_const_nhds (x := lam)).add hε)).add (h2.const_mul L)
  simp only [add_zero, one_mul, mul_zero] at h3
  refine h3.congr fun N => ?_
  have hN : ((N : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- The expectation of the truncation of `Z` at the natural number `L` is at most `λ`. Reverse Fatou for the
averages along the orbit, which have the expectation of the truncation by invariance of `P` under `θ`. -/
theorem lintegral_trunc_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Ω → Ω) (hθ : MeasurePreserving θ P P) (M : Set Ω) (Z : Ω → ℝ)
    (hZ : Measurable Z) (hZ0 : ∀ ω, 0 ≤ Z ω) (hZM : ∀ ω, ω ∉ M → Z ω = 0) (A : Ω → ℕ → ℕ → ℝ)
    (hA : ∀ ω i j k, i ≤ j → j ≤ k → A ω i j + A ω j k = A ω i k) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlin : ∀ᵐ ω ∂P, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ N i j : ℕ, i ≤ j → j ≤ N → A ω i j ≤ ((j - i : ℕ) : ℝ) * lam + N * ε N)
    (hmark : ∀ᵐ ω ∂P, ∀ i j : ℕ, i < j → θ^[i] ω ∈ M → θ^[j] ω ∈ M →
      (∀ m, i < m → m < j → θ^[m] ω ∉ M) → Z (θ^[i] ω) ≤ A ω i j)
    (L : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (min (Z ω) (L : ℝ)) ∂P ≤ ENNReal.ofReal lam := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hθi : ∀ i, Measurable θ^[i] := fun i => hθ.measurable.iterate i
  have hgm : Measurable fun ω => min (Z ω) (L : ℝ) := hZ.min measurable_const
  have hg0 : ∀ ω, 0 ≤ min (Z ω) (L : ℝ) := fun ω => le_min (hZ0 ω) hL
  set F : ℕ → Ω → ℝ≥0∞ := fun N ω => ENNReal.ofReal
    ((∑ i ∈ Finset.range (N + 1), min (Z (θ^[i] ω)) (L : ℝ)) / ((N : ℝ) + 1)) with hFdef
  have hFm : ∀ N, Measurable (F N) := fun N => by
    refine ENNReal.measurable_ofReal.comp (Measurable.div_const (Finset.measurable_sum _ fun i _ => ?_) _)
    exact hgm.comp (hθi i)
  have hFeq : ∀ N ω, F N ω = (∑ i ∈ Finset.range (N + 1), ENNReal.ofReal (min (Z (θ^[i] ω)) (L : ℝ))) *
      ((N : ℝ≥0∞) + 1)⁻¹ := fun N ω => by
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hsum : 0 ≤ ∑ i ∈ Finset.range (N + 1), min (Z (θ^[i] ω)) (L : ℝ) :=
      Finset.sum_nonneg fun i _ => hg0 _
    simp only [hFdef]
    rw [div_eq_mul_inv, ENNReal.ofReal_mul hsum, ENNReal.ofReal_sum_of_nonneg (fun i _ => hg0 _),
      ENNReal.ofReal_inv_of_pos hpos]
    congr 2
    rw [show ((N : ℝ) + 1) = ((N + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
    push_cast
    rfl
  have hFint : ∀ N, ∫⁻ ω, F N ω ∂P = ∫⁻ ω, ENNReal.ofReal (min (Z ω) (L : ℝ)) ∂P := fun N => by
    have hterm : ∀ i, Measurable fun ω => ENNReal.ofReal (min (Z (θ^[i] ω)) (L : ℝ)) := fun i =>
      ENNReal.measurable_ofReal.comp (hgm.comp (hθi i))
    have hsm : Measurable fun ω => ∑ i ∈ Finset.range (N + 1), ENNReal.ofReal (min (Z (θ^[i] ω)) (L : ℝ)) :=
      Finset.measurable_sum _ fun i _ => hterm i
    simp_rw [hFeq]
    rw [lintegral_mul_const _ hsm, lintegral_finsetSum _ fun i _ => hterm i]
    have hi : ∀ i ∈ Finset.range (N + 1), ∫⁻ ω, ENNReal.ofReal (min (Z (θ^[i] ω)) (L : ℝ)) ∂P =
        ∫⁻ ω, ENNReal.ofReal (min (Z ω) (L : ℝ)) ∂P := fun i _ =>
      (hθ.iterate i).lintegral_comp (ENNReal.measurable_ofReal.comp hgm)
    rw [Finset.sum_congr rfl hi, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_right_comm]
    have h1 : ((N + 1 : ℕ) : ℝ≥0∞) * ((N : ℝ≥0∞) + 1)⁻¹ = 1 := by
      push_cast
      exact ENNReal.mul_inv_cancel (by simp) (by simp)
    rw [h1, one_mul]
  have hFle : ∀ N, F N ≤ᵐ[P] fun _ => ENNReal.ofReal (L : ℝ) := fun N =>
    Eventually.of_forall fun ω => by
      refine ENNReal.ofReal_le_ofReal ?_
      have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hpos]
      calc ∑ i ∈ Finset.range (N + 1), min (Z (θ^[i] ω)) (L : ℝ)
          ≤ ∑ i ∈ Finset.range (N + 1), (L : ℝ) := Finset.sum_le_sum fun i _ => min_le_right _ _
        _ = (L : ℝ) * ((N : ℝ) + 1) := by simp [mul_comm]
  have hlim : ∀ᵐ ω ∂P, limsup (fun N => F N ω) atTop ≤ ENNReal.ofReal lam := by
    filter_upwards [hlin, hmark] with ω ⟨ε, hε, hε'⟩ hm
    have hbd : ∀ N, F N ω ≤ ENNReal.ofReal
        (((N : ℝ) * (lam + ε N) + L) / ((N : ℝ) + 1)) := fun N => by
      refine ENNReal.ofReal_le_ofReal ?_
      have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      exact div_le_div_of_nonneg_right
        (sum_trunc_le θ M Z hZM ω (A ω) (hA ω) lam hlam ε hε' hm (L : ℝ) hL N) hpos.le
    calc limsup (fun N => F N ω) atTop
        ≤ limsup (fun N : ℕ => ENNReal.ofReal
            (((N : ℝ) * (lam + ε N) + L) / ((N : ℝ) + 1))) atTop := limsup_le_limsup (Eventually.of_forall hbd)
      _ = ENNReal.ofReal lam :=
          ((ENNReal.tendsto_ofReal (tendsto_bound lam (L : ℝ) ε hε))).limsup_eq
  have hfin : ∫⁻ _, ENNReal.ofReal (L : ℝ) ∂P ≠ ∞ := by simp
  calc ∫⁻ ω, ENNReal.ofReal (min (Z ω) (L : ℝ)) ∂P
      = limsup (fun N => ∫⁻ ω, F N ω ∂P) atTop := by
        simp_rw [hFint]
        exact (limsup_const _).symm
    _ ≤ ∫⁻ ω, limsup (fun N => F N ω) atTop ∂P := limsup_lintegral_le _ hFm hFle hfin
    _ ≤ ∫⁻ _, ENNReal.ofReal lam ∂P := lintegral_mono_ae hlim
    _ = ENNReal.ofReal lam := by simp

/-- The summing lemma (8.3): let the truncation level tend to infinity in `lintegral_trunc_le`. -/
theorem lintegral_ofReal_le_aux {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Ω → Ω) (hθ : MeasurePreserving θ P P) (M : Set Ω) (Z : Ω → ℝ)
    (hZ : Measurable Z) (hZ0 : ∀ ω, 0 ≤ Z ω) (hZM : ∀ ω, ω ∉ M → Z ω = 0) (A : Ω → ℕ → ℕ → ℝ)
    (hA : ∀ ω i j k, i ≤ j → j ≤ k → A ω i j + A ω j k = A ω i k) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlin : ∀ᵐ ω ∂P, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ N i j : ℕ, i ≤ j → j ≤ N → A ω i j ≤ ((j - i : ℕ) : ℝ) * lam + N * ε N)
    (hmark : ∀ᵐ ω ∂P, ∀ i j : ℕ, i < j → θ^[i] ω ∈ M → θ^[j] ω ∈ M →
      (∀ m, i < m → m < j → θ^[m] ω ∉ M) → Z (θ^[i] ω) ≤ A ω i j) :
    ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P ≤ ENNReal.ofReal lam := by
  have hmono : Monotone fun (L : ℕ) (ω : Ω) => ENNReal.ofReal (min (Z ω) (L : ℝ)) :=
    fun L L' h ω => ENNReal.ofReal_le_ofReal (min_le_min le_rfl (by exact_mod_cast h))
  have hsup : ∀ ω, ENNReal.ofReal (Z ω) = ⨆ L : ℕ, ENNReal.ofReal (min (Z ω) (L : ℝ)) := fun ω => by
    refine le_antisymm ?_ (iSup_le fun L => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨n, hn⟩ := exists_nat_ge (Z ω)
    calc ENNReal.ofReal (Z ω) = ENNReal.ofReal (min (Z ω) (n : ℝ)) := by rw [min_eq_left hn]
      _ ≤ _ := le_iSup (fun L : ℕ => ENNReal.ofReal (min (Z ω) (L : ℝ))) n
  rw [lintegral_congr hsup, lintegral_iSup (f := fun (L : ℕ) (ω : Ω) => ENNReal.ofReal (min (Z ω) (L : ℝ)))
    (fun L => ENNReal.measurable_ofReal.comp (hZ.min measurable_const)) hmono]
  exact iSup_le fun L => lintegral_trunc_le P θ hθ M Z hZ hZ0 hZM A hA lam hlam hlin hmark L

end AhlbergHoffman.Ordinary.SummingLemmaAux
