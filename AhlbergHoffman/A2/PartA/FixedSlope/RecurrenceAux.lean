/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Ergodic.TwoSided
public import AhlbergHoffman.A2.PartA.FixedSlope.BasicAux
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fixed-slope uniqueness: recurrence estimate for ordered discrepancies

The proof below is an abstract measure argument. It uses two-sided conditional Birkhoff averages,
dominated convergence, and the pull-out property of conditional expectation.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology MeasureTheory

namespace AhlbergHoffman.A2.PartA

/-- Integer powers of a measure-preserving measurable equivalence preserve the measure. -/
theorem measurePreserving_zpow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T P P) (i : ℤ) :
    MeasurePreserving (fun ω => (T.toEquiv ^ i) ω) P P := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg i
  · rw [show (fun ω => (T.toEquiv ^ (n : ℤ)) ω) = T^[n] from
      funext (AhlbergHoffman.zpow_natCast_apply T n)]
    exact hT.iterate n
  · have hTs : MeasurePreserving T.symm P P := hT.symm T
    rw [show (fun ω => (T.toEquiv ^ (-(n : ℤ))) ω) = T.symm^[n] from
      funext (AhlbergHoffman.zpow_neg_natCast_apply T n)]
    exact hTs.iterate n

theorem measure_eq_zero_of_fixed_ordered_discrepancies
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T P P)
    (A : Set Ω) (hA : MeasurableSet A) (ε : ℝ) (hε : 0 < ε)
    (d : Ω → ℤ → ℤ → ℝ) (hd : ∀ i k, Measurable (fun ω => d ω i k))
    (hcov : ∀ᵐ ω ∂P, ∀ l i k : ℤ,
      d ((T.toEquiv ^ l) ω) i k = d ω (i + l) (k + l))
    (hcol : ∀ᵐ ω ∂P, ∀ i : ℤ, (T.toEquiv ^ i) ω ∈ A →
      (∀ k : ℤ, 0 ≤ d ω i k) ∧ ε < d ω i i ∧
      Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc (-(N : ℤ)) N, d ω i k) / (2 * N + 1))
        atTop (𝓝 0))
    (horder : ∀ᵐ ω ∂P, ∀ i j : ℤ,
      (T.toEquiv ^ i) ω ∈ A → (T.toEquiv ^ j) ω ∈ A →
      (∀ k : ℤ, d ω i k ≤ d ω j k) ∨ (∀ k : ℤ, d ω j k ≤ d ω i k)) :
    P A = 0 := by
  classical
  let shift : ℤ → Ω → Ω := fun i ω => (T.toEquiv ^ i) ω
  let E : ℤ → Set Ω := fun k =>
    A ∩ ((shift k ⁻¹' A) ∩ {ω | ∀ l : ℤ, d ω k l ≤ d ω 0 l})
  let F : ℤ → Set Ω := fun k =>
    A ∩ ((shift k ⁻¹' A) ∩ {ω | ∀ l : ℤ, d ω 0 l ≤ d ω k l})
  let C : ℤ → Set Ω := fun k => A ∩ (shift k ⁻¹' A)
  let denom : ℕ → ℝ := fun N => 2 * (N : ℝ) + 1

  have hshift_meas (i : ℤ) : Measurable (shift i) := by
    exact AhlbergHoffman.measurable_zpow T i
  have hshift_mp (i : ℤ) : MeasurePreserving (shift i) P P := by
    exact measurePreserving_zpow T hT i
  have hE_meas (k : ℤ) : MeasurableSet (E k) := by
    change MeasurableSet (A ∩ (shift k ⁻¹' A ∩ {ω | ∀ l : ℤ, d ω k l ≤ d ω 0 l}))
    exact hA.inter ((hA.preimage (hshift_meas k)).inter
      (by
        convert MeasurableSet.iInter (fun l : ℤ => measurableSet_le (hd k l) (hd 0 l)) using 1
        ext ω
        simp))
  have hF_meas (k : ℤ) : MeasurableSet (F k) := by
    change MeasurableSet (A ∩ (shift k ⁻¹' A ∩ {ω | ∀ l : ℤ, d ω 0 l ≤ d ω k l}))
    exact hA.inter ((hA.preimage (hshift_meas k)).inter
      (by
        convert MeasurableSet.iInter (fun l : ℤ => measurableSet_le (hd 0 l) (hd k l)) using 1
        ext ω
        simp))
  have hC_meas (k : ℤ) : MeasurableSet (C k) := by
    exact hA.inter (hA.preimage (hshift_meas k))

  let b : ℕ → Ω → ℝ := fun N ω =>
    (∑ k ∈ Finset.Icc (-(N : ℤ)) N, (E k).indicator (fun _ => (1 : ℝ)) ω) /
      denom N
  have hb_meas (N : ℕ) : Measurable (b N) := by
    apply Measurable.div_const
    refine Finset.measurable_sum _ fun k hk => ?_
    exact (measurable_const.indicator (hE_meas k))
  have hdenom_pos (N : ℕ) : 0 < denom N := by
    dsimp [denom]
    positivity
  have hcard_denom (N : ℕ) :
      ((Finset.Icc (-(N : ℤ)) N).card : ℝ) = denom N := by
    simpa [denom] using AhlbergHoffman.card_Icc_neg N

  have hb_range (N : ℕ) (ω : Ω) : 0 ≤ b N ω ∧ b N ω ≤ 1 := by
    have hsum_nonneg :
        0 ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (E k).indicator (fun _ => (1 : ℝ)) ω :=
      Finset.sum_nonneg fun k hk => Set.indicator_nonneg (fun _ _ => zero_le_one) ω
    have hsum_le :
        (∑ k ∈ Finset.Icc (-(N : ℤ)) N, (E k).indicator (fun _ => (1 : ℝ)) ω) ≤
          (Finset.Icc (-(N : ℤ)) N).card := by
      calc
        _ ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro k hk
          exact Set.indicator_le_self' (fun _ _ => zero_le_one) _
        _ = (Finset.Icc (-(N : ℤ)) N).card := by simp
    constructor
    · exact div_nonneg hsum_nonneg (le_of_lt (hdenom_pos N))
    · rw [div_le_one (hdenom_pos N)]
      rw [← hcard_denom N]
      exact hsum_le

  have hb_tendsto : ∀ᵐ ω ∂P, Tendsto (fun N => b N ω) atTop (𝓝 0) := by
    filter_upwards [hcol] with ω hcolω
    by_cases hωA : ω ∈ A
    · obtain ⟨hrow_nonneg, _, hrow_lim⟩ := hcolω 0 (by simpa [shift] using hωA)
      have hbound (N : ℕ) :
          0 ≤ b N ω ∧ b N ω ≤
            ((∑ k ∈ Finset.Icc (-(N : ℤ)) N, d ω 0 k) / denom N) / ε := by
        have hsum_le :
            (∑ k ∈ Finset.Icc (-(N : ℤ)) N, (E k).indicator (fun _ => (1 : ℝ)) ω) ≤
              (∑ k ∈ Finset.Icc (-(N : ℤ)) N, d ω 0 k) / ε := by
          calc
            _ ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, d ω 0 k / ε := by
              apply Finset.sum_le_sum
              intro k hk
              by_cases he : ω ∈ E k
              · have he' : d ω 0 k > ε := by
                  change ω ∈ A ∩ (shift k ⁻¹' A ∩ {ω | ∀ l : ℤ, d ω k l ≤ d ω 0 l}) at he
                  rcases he with ⟨_, ⟨heA, hdom⟩⟩
                  obtain ⟨_, hdiagk, _⟩ := hcolω k (by simpa [shift] using heA)
                  exact lt_of_lt_of_le hdiagk (hdom k)
                simp [Set.indicator, he]
                simpa using (one_le_div hε).2 (le_of_lt he')
              · have hnonneg := hrow_nonneg k
                simp [Set.indicator, he]
                exact div_nonneg hnonneg (le_of_lt hε)
            _ = (∑ k ∈ Finset.Icc (-(N : ℤ)) N, d ω 0 k) / ε := by
              rw [Finset.sum_div]
        constructor
        · exact (hb_range N ω).1
        · dsimp [b]
          calc
            _ ≤ ((∑ k ∈ Finset.Icc (-(N : ℤ)) N, d ω 0 k) / ε) / denom N :=
              div_le_div_of_nonneg_right hsum_le (le_of_lt (hdenom_pos N))
            _ = ((∑ k ∈ Finset.Icc (-(N : ℤ)) N, d ω 0 k) / denom N) / ε := by
              ring
      have hrow_lim' :
          Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc (-(N : ℤ)) N, d ω 0 k) / denom N)
            atTop (𝓝 0) := by
        simpa [denom] using hrow_lim
      have hupper : Tendsto
          (fun N : ℕ => ((∑ k ∈ Finset.Icc (-(N : ℤ)) N, d ω 0 k) / denom N) / ε)
          atTop (𝓝 0) := by
        simpa using hrow_lim'.div_const ε
      exact squeeze_zero (fun N => (hbound N).1) (fun N => (hbound N).2) hupper
    · have hzero (N : ℕ) : b N ω = 0 := by
        have hsum :
            (∑ k ∈ Finset.Icc (-(N : ℤ)) N, (E k).indicator (fun _ => (1 : ℝ)) ω) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hnot : ω ∉ E k := by
            intro he
            change ω ∈ A ∩ (shift k ⁻¹' A ∩ {ω | ∀ l : ℤ, d ω k l ≤ d ω 0 l}) at he
            exact hωA he.1
          simp [Set.indicator, hnot]
        simp [b, hsum]
      simp [hzero]

  have hb_integral_lim : Tendsto (fun N => ∫ ω, b N ω ∂P) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_of_dominated_convergence (F := b) (f := fun _ => (0 : ℝ))
        (fun _ => (1 : ℝ))
        (fun N => (hb_meas N).aestronglyMeasurable)
        (integrable_const 1)
        (fun N => by
          filter_upwards [] with ω
          rcases hb_range N ω with ⟨hn, hle⟩
          rw [Real.norm_of_nonneg hn]
          exact hle)
        hb_tendsto)

  have hb_integral_eq (N : ℕ) :
      (∫ ω, b N ω ∂P) =
        (∑ k ∈ Finset.Icc (-(N : ℤ)) N, P.real (E k)) / denom N := by
    dsimp [b]
    rw [integral_div, integral_finsetSum]
    · congr 1
      apply Finset.sum_congr rfl
      intro k hk
      exact integral_indicator_one (hE_meas k)
    · intro k hk
      exact (integrable_const 1).indicator (hE_meas k)

  have hE_average_lim :
      Tendsto (fun N : ℕ =>
        (Finset.sum (Finset.Icc (-(N : ℤ)) N) (fun k => P.real (E k))) / denom N)
        atTop (𝓝 0) := by
    have heq :
        (fun N : ℕ => (Finset.sum (Finset.Icc (-(N : ℤ)) N) (fun k => P.real (E k))) / denom N) =
          (fun N => ∫ ω, b N ω ∂P) := funext fun N => (hb_integral_eq N).symm
    rw [heq]
    exact hb_integral_lim

  have hC_average_lim :
      Tendsto (fun N : ℕ =>
        (Finset.sum (Finset.Icc (-(N : ℤ)) N) (fun k => P.real (C k))) / denom N)
        atTop (𝓝 (∫ ω, (A.indicator (fun _ => (1 : ℝ)) ω) *
          P[A.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.invariants (T : Ω → Ω)] ω ∂P)) := by
    let f : Ω → ℝ := A.indicator (fun _ => (1 : ℝ))
    let p : Ω → ℝ := P[f | MeasurableSpace.invariants (T : Ω → Ω)]
    let cavg : ℕ → Ω → ℝ := fun N ω =>
      (∑ k ∈ Finset.Icc (-(N : ℤ)) N, f ((T.toEquiv ^ k) ω)) / denom N
    let prodAvg : ℕ → Ω → ℝ := fun N ω => f ω * cavg N ω
    have hf_meas : Measurable f := by
      exact measurable_const.indicator hA
    have hf_int : Integrable f P := by
      exact (integrable_const 1).indicator hA
    have hf_nonneg : ∀ ω, 0 ≤ f ω := by
      intro ω
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
    have hcavg_meas (N : ℕ) : Measurable (cavg N) := by
      apply Measurable.div_const
      refine Finset.measurable_sum _ fun k hk => ?_
      exact hf_meas.comp (hshift_meas k)
    have hprod_meas (N : ℕ) : Measurable (prodAvg N) := by
      exact hf_meas.mul (hcavg_meas N)
    have hcavg_range (N : ℕ) (ω : Ω) : 0 ≤ cavg N ω ∧ cavg N ω ≤ 1 := by
      have hsum_nonneg :
          0 ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f ((T.toEquiv ^ k) ω) :=
        Finset.sum_nonneg fun k hk => hf_nonneg ((T.toEquiv ^ k) ω)
      have hsum_le :
          (∑ k ∈ Finset.Icc (-(N : ℤ)) N, f ((T.toEquiv ^ k) ω)) ≤
            (Finset.Icc (-(N : ℤ)) N).card := by
        calc
          _ ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro k hk
            exact Set.indicator_le_self' (fun _ _ => zero_le_one) _
          _ = (Finset.Icc (-(N : ℤ)) N).card := by simp
      constructor
      · exact div_nonneg hsum_nonneg (le_of_lt (hdenom_pos N))
      · rw [div_le_one (hdenom_pos N), ← hcard_denom N]
        exact hsum_le
    have hprod_bound (N : ℕ) : ∀ᵐ ω ∂P, ‖prodAvg N ω‖ ≤ 1 := by
      filter_upwards [] with ω
      have hf01 : f ω = 0 ∨ f ω = 1 := by
        by_cases hω : ω ∈ A <;> simp [f, hω]
      rcases hf01 with hf0 | hf1
      · simp [prodAvg, hf0]
      · have hp := hcavg_range N ω
        simp [prodAvg, hf1, abs_of_nonneg hp.1]
        exact hp.2
    have hbir : ∀ᵐ ω ∂P,
        Tendsto (fun N : ℕ =>
          (∑ k ∈ Finset.Icc (-(N : ℤ)) N, f ((T.toEquiv ^ k) ω)) / denom N)
          atTop (𝓝 (p ω)) := by
      filter_upwards [AhlbergHoffman.ae_tendsto_sum_zpow_div_condExp hT hf_int] with ω hω
      exact hω
    have hprod_lim : ∀ᵐ ω ∂P,
        Tendsto (fun N => prodAvg N ω) atTop (𝓝 (f ω * p ω)) := by
      filter_upwards [hbir] with ω hω
      have hmul := hω.const_mul (f ω)
      simpa [prodAvg, cavg, f, p] using hmul
    have hprod_integral_lim :
        Tendsto (fun N => ∫ ω, prodAvg N ω ∂P) atTop (𝓝 (∫ ω, f ω * p ω ∂P)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      · intro N
        exact (hprod_meas N).aestronglyMeasurable
      · exact integrable_const 1
      · exact hprod_bound
      · exact hprod_lim
    have hprod_integral_eq (N : ℕ) :
        (∫ ω, prodAvg N ω ∂P) =
          (∑ k ∈ Finset.Icc (-(N : ℤ)) N, P.real (C k)) / denom N := by
      dsimp [prodAvg, cavg]
      have hrepr :
          (fun ω => f ω *
            ((∑ k ∈ Finset.Icc (-(N : ℤ)) N, f ((T.toEquiv ^ k) ω)) / denom N)) =
            (fun ω =>
              (∑ k ∈ Finset.Icc (-(N : ℤ)) N, f ω * f ((T.toEquiv ^ k) ω)) / denom N) := by
        funext ω
        calc
          f ω * ((∑ k ∈ Finset.Icc (-(N : ℤ)) N, f ((T.toEquiv ^ k) ω)) / denom N) =
              (f ω * (∑ k ∈ Finset.Icc (-(N : ℤ)) N, f ((T.toEquiv ^ k) ω))) / denom N := by ring
          _ = (∑ k ∈ Finset.Icc (-(N : ℤ)) N, f ω * f ((T.toEquiv ^ k) ω)) / denom N := by
            rw [Finset.mul_sum]
      rw [show (fun ω => f ω *
            ((∑ k ∈ Finset.Icc (-(N : ℤ)) N, f ((T.toEquiv ^ k) ω)) / denom N)) =
          (fun ω =>
            (∑ k ∈ Finset.Icc (-(N : ℤ)) N, f ω * f ((T.toEquiv ^ k) ω)) / denom N)
          from hrepr]
      rw [integral_div, integral_finsetSum]
      · congr 1
        apply Finset.sum_congr rfl
        intro k hk
        have heq : (fun ω => f ω * f ((T.toEquiv ^ k) ω)) =
            (C k).indicator (fun _ => (1 : ℝ)) := by
          funext ω
          by_cases h0 : ω ∈ A <;> by_cases hk' : (T.toEquiv ^ k) ω ∈ A <;>
            simp [f, C, shift, Set.indicator, h0, hk']
        rw [heq]
        exact integral_indicator_one (hC_meas k)
      · intro k hk
        have hcomp : Integrable (fun ω => f ω * f ((T.toEquiv ^ k) ω)) P := by
          exact hf_int.mul_bdd (f := f) (g := fun ω => f ((T.toEquiv ^ k) ω)) (c := 1)
            ((hf_meas.comp (hshift_meas k)).aestronglyMeasurable)
            (by
              filter_upwards [] with ω
              by_cases hω : (T.toEquiv ^ k) ω ∈ A <;> simp [f, hω])
        exact hcomp
    have heq :
        (fun N : ℕ => (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), P.real (C k)) / denom N) =
          (fun N : ℕ => ∫ ω, prodAvg N ω ∂P) := funext fun N => (hprod_integral_eq N).symm
    rw [heq]
    simpa [f, p] using hprod_integral_lim

  have hF_eq_E_neg (k : ℤ) : P.real (F k) = P.real (E (-k)) := by
    let Pre : Set Ω := shift k ⁻¹' E (-k)
    have hPre_meas : MeasurableSet Pre := (hE_meas (-k)).preimage (hshift_meas k)
    have hrel : ∀ᵐ ω ∂P, ω ∈ F k ↔ ω ∈ Pre := by
      filter_upwards [hcov] with ω hcovω
      have hinv : shift (-k) (shift k ω) = ω := by
        dsimp [shift]
        change ((T.toEquiv ^ (-k) * T.toEquiv ^ k) ω) = ω
        rw [← zpow_add, neg_add_cancel, zpow_zero]
        rfl
      constructor
      · intro hω
        change ω ∈ A ∩ (shift k ⁻¹' A ∩ {ω | ∀ l : ℤ, d ω 0 l ≤ d ω k l}) at hω
        rcases hω with ⟨hAω, ⟨hAk, horderω⟩⟩
        change shift k ω ∈ A ∧ shift (-k) (shift k ω) ∈ A ∧
          ∀ m : ℤ, d (shift k ω) (-k) m ≤ d (shift k ω) 0 m
        refine ⟨hAk, ?_, ?_⟩
        · simpa [hinv]
        · intro m
          have hc₁ := hcovω k 0 m
          have hc₂ := hcovω k (-k) m
          rw [hc₁, hc₂]
          simpa using horderω (m + k)
      · intro hω
        change shift k ω ∈ A ∧ shift (-k) (shift k ω) ∈ A ∧
          ∀ m : ℤ, d (shift k ω) (-k) m ≤ d (shift k ω) 0 m at hω
        rcases hω with ⟨hAk, hrest⟩
        rcases hrest with ⟨hinA, horderω⟩
        have hAω : ω ∈ A := by simpa [hinv] using hinA
        change ω ∈ A ∩ (shift k ⁻¹' A ∩ {ω | ∀ l : ℤ, d ω 0 l ≤ d ω k l})
        refine ⟨hAω, ⟨hAk, ?_⟩⟩
        · intro l
          have hc₁ := hcovω k 0 (l - k)
          have hc₂ := hcovω k (-k) (l - k)
          have hindex : (l - k) + k = l := by omega
          calc
            d ω 0 l = d (shift k ω) (-k) (l - k) := by
              rw [hc₂]
              simp [hindex]
            _ ≤ d (shift k ω) 0 (l - k) := horderω (l - k)
            _ = d ω k l := by
              rw [hc₁]
              simp [hindex]
    have hInd :
        (F k).indicator (fun _ => (1 : ℝ)) =ᵐ[ P ] Pre.indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [hrel] with ω hω
      simp [Set.indicator, hω]
    calc
      P.real (F k) = ∫ ω, (F k).indicator (fun _ => (1 : ℝ)) ω ∂P :=
        (integral_indicator_one (hF_meas k)).symm
      _ = ∫ ω, Pre.indicator (fun _ => (1 : ℝ)) ω ∂P := integral_congr_ae hInd
      _ = P.real Pre := integral_indicator_one hPre_meas
      _ = P.real (E (-k)) := by
        dsimp [Pre]
        rw [measureReal_def, measureReal_def, (hshift_mp k).measure_preimage
          (hE_meas (-k)).nullMeasurableSet]

  have hcomparison (k : ℤ) : P.real (C k) ≤ P.real (E k) + P.real (E (-k)) := by
    have hCi : Integrable ((C k).indicator (fun _ => (1 : ℝ))) P :=
      (integrable_const 1).indicator (hC_meas k)
    have hEi : Integrable ((E k).indicator (fun _ => (1 : ℝ))) P :=
      (integrable_const 1).indicator (hE_meas k)
    have hFi : Integrable ((F k).indicator (fun _ => (1 : ℝ))) P :=
      (integrable_const 1).indicator (hF_meas k)
    have hpoint :
        (C k).indicator (fun _ => (1 : ℝ)) ≤ᵐ[P]
          (E k).indicator (fun _ => (1 : ℝ)) + (F k).indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [horder] with ω horderω
      by_cases hc : ω ∈ C k
      · change ω ∈ A ∩ (shift k ⁻¹' A) at hc
        rcases hc with ⟨hAω, hAk⟩
        rcases horderω 0 k (by simpa [shift] using hAω) (by simpa [shift] using hAk) with hle | hge
        · have hf : ω ∈ F k := ⟨hAω, ⟨hAk, hle⟩⟩
          have hCval : (C k).indicator (fun _ => (1 : ℝ)) ω = 1 := by
            simp [Set.indicator, C, hAω, hAk]
          have hFval : (F k).indicator (fun _ => (1 : ℝ)) ω = 1 := by
            simp [Set.indicator, hf]
          change (C k).indicator (fun _ => (1 : ℝ)) ω ≤
            (E k).indicator (fun _ => (1 : ℝ)) ω + (F k).indicator (fun _ => (1 : ℝ)) ω
          rw [hCval, hFval]
          exact le_add_of_nonneg_left (Set.indicator_nonneg (s := E k)
            (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) ω)
        · have he : ω ∈ E k := ⟨hAω, ⟨hAk, hge⟩⟩
          have hCval : (C k).indicator (fun _ => (1 : ℝ)) ω = 1 := by
            simp [Set.indicator, C, hAω, hAk]
          have hEval : (E k).indicator (fun _ => (1 : ℝ)) ω = 1 := by
            simp [Set.indicator, he]
          change (C k).indicator (fun _ => (1 : ℝ)) ω ≤
            (E k).indicator (fun _ => (1 : ℝ)) ω + (F k).indicator (fun _ => (1 : ℝ)) ω
          rw [hCval, hEval]
          exact le_add_of_nonneg_right (Set.indicator_nonneg (s := F k)
            (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) ω)
      · have hE_nonneg := Set.indicator_nonneg (s := E k)
          (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) ω
        have hF_nonneg := Set.indicator_nonneg (s := F k)
          (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) ω
        rw [Set.indicator_of_notMem hc]
        exact add_nonneg hE_nonneg hF_nonneg
    have hmono := integral_mono_ae hCi (hEi.add hFi) hpoint
    calc
      P.real (C k) = ∫ ω, (C k).indicator (fun _ => (1 : ℝ)) ω ∂P :=
        (integral_indicator_one (hC_meas k)).symm
      _ ≤ ∫ ω, (E k).indicator (fun _ => (1 : ℝ)) ω ∂P +
          ∫ ω, (F k).indicator (fun _ => (1 : ℝ)) ω ∂P := by
        calc
          _ ≤ ∫ ω, ((E k).indicator (fun _ => (1 : ℝ)) ω +
              (F k).indicator (fun _ => (1 : ℝ)) ω) ∂P := by
            simpa only [Pi.add_apply] using hmono
          _ = _ := integral_add hEi hFi
      _ = P.real (E k) + P.real (F k) := by
        exact congrArg₂ (· + ·) (integral_indicator_one (μ := P) (hE_meas k))
          (integral_indicator_one (μ := P) (hF_meas k))
      _ = P.real (E k) + P.real (E (-k)) := by rw [hF_eq_E_neg k]

  have hsum_neg (N : ℕ) :
      (∑ k ∈ Finset.Icc (-(N : ℤ)) N, P.real (E (-k))) =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) N, P.real (E k) := by
    apply Finset.sum_bij (fun k hk => -k)
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      exact neg_inj.mp heq
    · intro k hk
      refine ⟨-k, ?_, by simp⟩
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k hk
      rfl

  have hCavg_le (N : ℕ) :
      (Finset.sum (Finset.Icc (-(N : ℤ)) N) (fun k => P.real (C k))) / denom N ≤
        2 * ((∑ k ∈ Finset.Icc (-(N : ℤ)) N, P.real (E k)) / denom N) := by
    have hsum : (∑ k ∈ Finset.Icc (-(N : ℤ)) N, P.real (C k)) ≤
        Finset.sum (Finset.Icc (-(N : ℤ)) N)
          (fun k => P.real (E k) + P.real (E (-k))) := by
      apply Finset.sum_le_sum
      intro k hk
      exact hcomparison k
    have hsum' :
        (∑ k ∈ Finset.Icc (-(N : ℤ)) N, P.real (C k)) ≤
          (∑ k ∈ Finset.Icc (-(N : ℤ)) N, P.real (E k)) +
            (∑ k ∈ Finset.Icc (-(N : ℤ)) N, P.real (E (-k))) := by
      simpa [Finset.sum_add_distrib] using hsum
    rw [hsum_neg N] at hsum'
    have hden := hdenom_pos N
    calc
      _ ≤ ((∑ k ∈ Finset.Icc (-(N : ℤ)) N, P.real (E k)) +
        (∑ k ∈ Finset.Icc (-(N : ℤ)) N, P.real (E k))) / denom N :=
          div_le_div_of_nonneg_right hsum' (le_of_lt hden)
      _ = 2 * ((∑ k ∈ Finset.Icc (-(N : ℤ)) N, P.real (E k)) / denom N) := by ring

  have hCavg_nonneg (N : ℕ) :
      0 ≤ (Finset.sum (Finset.Icc (-(N : ℤ)) N) (fun k => P.real (C k))) / denom N := by
    apply div_nonneg _ (le_of_lt (hdenom_pos N))
    exact Finset.sum_nonneg fun k hk => ENNReal.toReal_nonneg

  have hCavg_zero :
      Tendsto (fun N : ℕ =>
        (Finset.sum (Finset.Icc (-(N : ℤ)) N) (fun k => P.real (C k))) / denom N)
        atTop (𝓝 0) :=
    squeeze_zero hCavg_nonneg hCavg_le (by simpa using hE_average_lim.const_mul 2)

  have hCavg_limit_eq_zero :
      (∫ ω, (A.indicator (fun _ => (1 : ℝ)) ω) *
        P[A.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.invariants (T : Ω → Ω)] ω ∂P) = 0 :=
    tendsto_nhds_unique hC_average_lim hCavg_zero

  let f : Ω → ℝ := A.indicator (fun _ => (1 : ℝ))
  let p : Ω → ℝ := P[f | MeasurableSpace.invariants (T : Ω → Ω)]
  have hm : MeasurableSpace.invariants (T : Ω → Ω) ≤ ‹MeasurableSpace Ω› :=
    MeasurableSpace.invariants_le (T : Ω → Ω)
  have hf_int : Integrable f P := (integrable_const 1).indicator hA
  have hp_int : Integrable p P := integrable_condExp
  have hp_nonneg : 0 ≤ᵐ[P] p := by
    exact condExp_nonneg (m := MeasurableSpace.invariants (T : Ω → Ω)) (μ := P)
      (Eventually.of_forall fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  have hp_le_one : p ≤ᵐ[P] fun _ => (1 : ℝ) := by
    exact condExp_le_nonneg_const (m := MeasurableSpace.invariants (T : Ω → Ω))
      (μ := P) (c := 1) (by norm_num)
      (Eventually.of_forall fun ω => Set.indicator_le_self' (fun _ _ => zero_le_one) ω)
  have hp_range : ∀ᵐ ω ∂P, 0 ≤ p ω ∧ p ω ≤ 1 := by
    filter_upwards [hp_nonneg, hp_le_one] with ω hn hp
    exact ⟨hn, hp⟩
  have hc_measure : 0 ≤ P.real A := measureReal_nonneg
  have hp_integral : (∫ ω, p ω ∂P) = P.real A := by
    calc
      (∫ ω, p ω ∂P) = ∫ ω, P[f | MeasurableSpace.invariants (T : Ω → Ω)] ω ∂P := rfl
      _ = ∫ ω, f ω ∂P := integral_condExp hm
      _ = P.real A := integral_indicator_one hA
  have hcross :
      (∫ ω, f ω * p ω ∂P) = ∫ ω, p ω * p ω ∂P := by
    have hpstrong : StronglyMeasurable[MeasurableSpace.invariants (T : Ω → Ω)] p := by
      exact stronglyMeasurable_condExp
    have hmul_int : Integrable (fun ω => p ω * f ω) P := by
      exact hp_int.mul_bdd (f := p) (g := f) (c := 1) hf_int.aestronglyMeasurable
        (by
          filter_upwards [] with ω
          by_cases hω : ω ∈ A <;> simp [f, hω])
    have hpull := condExp_mul_of_stronglyMeasurable_left
      (m := MeasurableSpace.invariants (T : Ω → Ω)) hpstrong hmul_int hf_int
    calc
      _ = ∫ ω, p ω * f ω ∂P :=
        integral_congr_ae (Eventually.of_forall fun ω => by ring)
      _ = ∫ ω, P[fun ω' => p ω' * f ω' |
          MeasurableSpace.invariants (T : Ω → Ω)] ω ∂P :=
        (integral_condExp (μ := P)
          (m := MeasurableSpace.invariants (T : Ω → Ω))
          (f := fun ω => p ω * f ω) hm).symm
      _ = ∫ ω, p ω * P[f | MeasurableSpace.invariants (T : Ω → Ω)] ω ∂P :=
        integral_congr_ae hpull
      _ = ∫ ω, p ω * p ω ∂P := by rfl

  have hcenter_int : Integrable (fun ω => p ω - P.real A) P :=
    hp_int.sub (integrable_const (P.real A))
  have hcenter_bound :
      ∀ᵐ ω ∂P, ‖p ω - P.real A‖ ≤ 1 + P.real A := by
    filter_upwards [hp_range] with ω ⟨hp0, hp1⟩
    calc
      ‖p ω - P.real A‖ ≤ ‖p ω‖ + ‖P.real A‖ := norm_sub_le _ _
      _ = p ω + P.real A := by rw [Real.norm_of_nonneg hp0, Real.norm_of_nonneg hc_measure]
      _ ≤ 1 + P.real A := by nlinarith
  have hcenter_sq_int :
      Integrable (fun ω => (p ω - P.real A) * (p ω - P.real A)) P :=
    hcenter_int.bdd_mul hcenter_int.aestronglyMeasurable hcenter_bound
  have hvar_nonneg :
      0 ≤ ∫ ω, (p ω - P.real A) * (p ω - P.real A) ∂P :=
    integral_nonneg_of_ae (Eventually.of_forall fun ω => mul_self_nonneg _)
  have hvar_eq :
      (∫ ω, (p ω - P.real A) * (p ω - P.real A) ∂P) =
        (∫ ω, p ω * p ω ∂P) - (P.real A) ^ 2 := by
    have hpp_int : Integrable (fun ω => p ω * p ω) P := by
      apply hp_int.bdd_mul (c := 1) hp_int.aestronglyMeasurable
      filter_upwards [hp_range] with ω ⟨hp0, hp1⟩
      rw [Real.norm_of_nonneg hp0]
      exact hp1
    have hlin_int : Integrable (fun ω => (2 * P.real A) * p ω) P :=
      hp_int.const_mul _
    calc
      _ = ∫ ω, (p ω * p ω - (2 * P.real A) * p ω) + (P.real A) ^ 2 ∂P :=
        integral_congr_ae (Eventually.of_forall fun ω => by ring)
      _ = (∫ ω, p ω * p ω - (2 * P.real A) * p ω ∂P) +
          ∫ _, (P.real A) ^ 2 ∂P :=
        integral_add (hpp_int.sub hlin_int) (integrable_const _)
      _ = ((∫ ω, p ω * p ω ∂P) - ∫ ω, (2 * P.real A) * p ω ∂P) +
          ∫ _, (P.real A) ^ 2 ∂P := by
        rw [integral_sub hpp_int hlin_int]
      _ = (∫ ω, p ω * p ω ∂P) - (P.real A) ^ 2 := by
        rw [integral_const_mul, integral_const, hp_integral]
        simp
        ring

  have hmeasure_real_zero : P.real A = 0 := by
    rw [hvar_eq, ← hcross, hCavg_limit_eq_zero] at hvar_nonneg
    nlinarith [sq_nonneg (P.real A)]
  have hmeasure_zero : P A = 0 := by
    by_contra hne
    have htop : P A ≠ ⊤ := measure_ne_top P A
    have hpos : 0 < P.real A := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos hne htop
    exact (ne_of_gt hpos) hmeasure_real_zero
  exact hmeasure_zero

end AhlbergHoffman.A2.PartA
