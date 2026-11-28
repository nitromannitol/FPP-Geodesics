/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The first success and Cauchy-Schwarz on its level sets

Auxiliary lemmas for `integral_le_add_tsum_of_firstSuccess`. For measurable events `W l` the first success
`J` is the least `l` with `ω ∈ W l`. The level set `{J = l}` is `firstSet W l = W l ∩ ⋂_{k<l} (W k)ᶜ`; these
sets are measurable, pairwise disjoint, have union `⋃ l, W l`, and `{J = l}` is contained in the event of no
success before `l`. If no success among the first `L` has probability at most `q^L`, then `{J = ∞}` is null.
On `{J = l}` a Cauchy-Schwarz bound `∫_A g ≤ ‖g‖₂ P(A)^{1/2}` is used for the large values of `l`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.Ordinary.FirstSuccessAux

variable {Ω : Type*}

/-! ### The level sets of the first success -/

/-- The level set `{J = l}` of the first success: `ω ∈ W l` and `ω ∉ W k` for every `k < l`. -/
def firstSet (W : ℕ → Set Ω) (l : ℕ) : Set Ω :=
  W l ∩ ⋂ k ∈ Finset.range l, (W k)ᶜ

lemma measurableSet_firstSet [MeasurableSpace Ω] {W : ℕ → Set Ω} (hW : ∀ l, MeasurableSet (W l))
    (l : ℕ) :
    MeasurableSet (firstSet W l) :=
  (hW l).inter (Finset.measurableSet_biInter _ fun k _ => (hW k).compl)

lemma firstSet_subset_biInter (W : ℕ → Set Ω) (l : ℕ) :
    firstSet W l ⊆ ⋂ k ∈ Finset.range l, (W k)ᶜ :=
  Set.inter_subset_right

lemma firstSet_subset (W : ℕ → Set Ω) (l : ℕ) : firstSet W l ⊆ W l :=
  Set.inter_subset_left

lemma disjoint_firstSet_of_lt (W : ℕ → Set Ω) {i j : ℕ} (hij : i < j) :
    Disjoint (firstSet W i) (firstSet W j) := by
  rw [Set.disjoint_left]
  intro ω hi hj
  have hj' := firstSet_subset_biInter W j hj
  simp only [Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff] at hj'
  exact hj' i hij (firstSet_subset W i hi)

lemma pairwise_disjoint_firstSet (W : ℕ → Set Ω) :
    Pairwise (Function.onFun Disjoint (firstSet W)) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact disjoint_firstSet_of_lt W h
  · exact (disjoint_firstSet_of_lt W h).symm

lemma iUnion_firstSet (W : ℕ → Set Ω) : ⋃ l, firstSet W l = ⋃ l, W l := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_mono fun l => firstSet_subset W l
  · intro ω hω
    have hex : ∃ l, ω ∈ W l := Set.mem_iUnion.1 hω
    classical
    refine Set.mem_iUnion.2 ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    simp only [Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff]
    exact fun k hk => Nat.find_min hex hk

/-! ### Null event of no success -/

lemma measure_iInter_compl_eq_zero [MeasurableSpace Ω] (P : Measure Ω) (W : ℕ → Set Ω) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hmiss : ∀ L : ℕ, P (⋂ l ∈ Finset.range L, (W l)ᶜ) ≤ ENNReal.ofReal (q ^ L)) :
    P (⋃ l, W l)ᶜ = 0 := by
  have hlim : Tendsto (fun L : ℕ => ENNReal.ofReal (q ^ L)) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1))
    simpa using this
  have hle : P (⋃ l, W l)ᶜ ≤ 0 := by
    refine ge_of_tendsto' hlim fun L => (measure_mono ?_).trans (hmiss L)
    intro ω hω
    simp only [Set.compl_iUnion, Set.mem_iInter, Set.mem_compl_iff] at hω ⊢
    exact fun l _ => hω l
  exact nonpos_iff_eq_zero.1 hle

lemma toReal_measure_firstSet_le [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (W : ℕ → Set Ω) (q : ℝ) (hq0 : 0 ≤ q)
    (hmiss : ∀ L : ℕ, P (⋂ l ∈ Finset.range L, (W l)ᶜ) ≤ ENNReal.ofReal (q ^ L)) (l : ℕ) :
    (P (firstSet W l)).toReal ≤ q ^ l :=
  ENNReal.toReal_le_of_le_ofReal (pow_nonneg hq0 l)
    ((measure_mono (firstSet_subset_biInter W l)).trans (hmiss l))

/-! ### Cauchy-Schwarz on a level set -/

/-- Cauchy-Schwarz: for `g ≥ 0` with `‖g‖₂ ≤ c`, `∫_A g ≤ c * P(A)^{1/2}`. -/
lemma setIntegral_le_mul_sqrt [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {g : Ω → ℝ} (hgm : AEStronglyMeasurable g P) (hg0 : ∀ ω, 0 ≤ g ω) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : eLpNorm g 2 P ≤ ENNReal.ofReal c) (A : Set Ω) :
    ∫ ω in A, g ω ∂P ≤ c * Real.sqrt (P A).toReal := by
  have hgmA : AEStronglyMeasurable g (P.restrict A) := hgm.restrict
  have h1 : ∫ ω in A, g ω ∂P = (eLpNorm g 1 (P.restrict A)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg0) hgmA,
      eLpNorm_one_eq_lintegral_enorm hgmA]
    congr 2
    ext ω
    rw [Real.enorm_eq_ofReal (hg0 ω)]
  have h2 : eLpNorm g 1 (P.restrict A) ≤
      eLpNorm g 2 (P.restrict A) *
        (P.restrict A) Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hgmA
  have h3 : eLpNorm g 2 (P.restrict A) ≤ ENNReal.ofReal c :=
    (eLpNorm_mono_measure g Measure.restrict_le_self).trans hc
  have hexp : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = 1 / 2 := by
    norm_num
  rw [hexp, Measure.restrict_apply_univ] at h2
  have h4 : eLpNorm g 1 (P.restrict A) ≤ ENNReal.ofReal c * P A ^ (1 / 2 : ℝ) :=
    h2.trans (by gcongr)
  have hne : ENNReal.ofReal c * P A ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top P A))
  rw [h1]
  calc (eLpNorm g 1 (P.restrict A)).toReal
      ≤ (ENNReal.ofReal c * P A ^ (1 / 2 : ℝ)).toReal := ENNReal.toReal_mono hne h4
    _ = c * Real.sqrt (P A).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0, ← ENNReal.toReal_rpow,
        Real.sqrt_eq_rpow]

/-! ### Bound on a single level set -/

lemma setIntegral_firstSet_le_small [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℕ → Set Ω) (hW : ∀ l, MeasurableSet (W l)) (q : ℝ) (hq0 : 0 ≤ q)
    (hmiss : ∀ L : ℕ, P (⋂ l ∈ Finset.range L, (W l)ᶜ) ≤ ENNReal.ofReal (q ^ L))
    (X : Ω → ℝ) (hX : Integrable X P) (Θ : ℕ → Ω → ℝ) (ν : ℕ → ℝ) (hΘ0 : ∀ l ω, 0 ≤ Θ l ω)
    (hΘi : ∀ l, Integrable (Θ l) P) (hν0 : ∀ l, 0 ≤ ν l)
    (hXΘ : ∀ l, ∀ ω ∈ W l, X ω ≤ Θ l ω + ν l) (l : ℕ) :
    ∫ ω in firstSet W l, X ω ∂P ≤ ∫ ω, Θ l ω ∂P + ν l * q ^ l := by
  have hΘ'i : Integrable (fun ω => Θ l ω + ν l) P := (hΘi l).add (integrable_const _)
  have h1 : ∫ ω in firstSet W l, X ω ∂P ≤ ∫ ω in firstSet W l, (Θ l ω + ν l) ∂P :=
    setIntegral_mono_on hX.integrableOn hΘ'i.integrableOn (measurableSet_firstSet hW l)
      fun ω hω => hXΘ l ω (firstSet_subset W l hω)
  have h2 : ∫ ω in firstSet W l, (Θ l ω + ν l) ∂P =
      ∫ ω in firstSet W l, Θ l ω ∂P + (P (firstSet W l)).toReal * ν l := by
    rw [integral_add (hΘi l).integrableOn (integrable_const _).integrableOn, setIntegral_const,
      Measure.real, smul_eq_mul]
  have h3 : ∫ ω in firstSet W l, Θ l ω ∂P ≤ ∫ ω, Θ l ω ∂P :=
    setIntegral_le_integral (hΘi l) (Eventually.of_forall (hΘ0 l))
  have h4 : (P (firstSet W l)).toReal * ν l ≤ q ^ l * ν l :=
    mul_le_mul_of_nonneg_right (toReal_measure_firstSet_le P W q hq0 hmiss l) (hν0 l)
  linarith

lemma setIntegral_firstSet_le_large [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℕ → Set Ω) (hW : ∀ l, MeasurableSet (W l)) (q : ℝ) (hq0 : 0 ≤ q)
    (hmiss : ∀ L : ℕ, P (⋂ l ∈ Finset.range L, (W l)ᶜ) ≤ ENNReal.ofReal (q ^ L))
    (X : Ω → ℝ) (hX : Integrable X P) (Θ : ℕ → Ω → ℝ) (ν c : ℕ → ℝ)
    (hΘ0 : ∀ l ω, 0 ≤ Θ l ω) (hΘi : ∀ l, Integrable (Θ l) P)
    (hν0 : ∀ l, 0 ≤ ν l) (hc0 : ∀ l, 0 ≤ c l) (hXΘ : ∀ l, ∀ ω ∈ W l, X ω ≤ Θ l ω + ν l)
    (hL2 : ∀ l, eLpNorm (fun ω => Θ l ω + ν l) 2 P ≤ ENNReal.ofReal (c l)) (l : ℕ) :
    ∫ ω in firstSet W l, X ω ∂P ≤ Real.sqrt q ^ l * c l := by
  have hΘ'i : Integrable (fun ω => Θ l ω + ν l) P := (hΘi l).add (integrable_const _)
  have h1 : ∫ ω in firstSet W l, X ω ∂P ≤ ∫ ω in firstSet W l, (Θ l ω + ν l) ∂P :=
    setIntegral_mono_on hX.integrableOn hΘ'i.integrableOn (measurableSet_firstSet hW l)
      fun ω hω => hXΘ l ω (firstSet_subset W l hω)
  have h2 : ∫ ω in firstSet W l, (Θ l ω + ν l) ∂P ≤
      c l * Real.sqrt (P (firstSet W l)).toReal :=
    setIntegral_le_mul_sqrt P hΘ'i.aestronglyMeasurable (fun ω => add_nonneg (hΘ0 l ω) (hν0 l))
      (hc0 l) (hL2 l) _
  have h3 : Real.sqrt (P (firstSet W l)).toReal ≤ Real.sqrt q ^ l := by
    calc Real.sqrt (P (firstSet W l)).toReal ≤ Real.sqrt (q ^ l) :=
          Real.sqrt_le_sqrt (toReal_measure_firstSet_le P W q hq0 hmiss l)
      _ = Real.sqrt q ^ l := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_mul hq0, ← Real.rpow_mul hq0, mul_comm]
  calc ∫ ω in firstSet W l, X ω ∂P ≤ c l * Real.sqrt (P (firstSet W l)).toReal := h1.trans h2
    _ ≤ c l * Real.sqrt q ^ l := mul_le_mul_of_nonneg_left h3 (hc0 l)
    _ = Real.sqrt q ^ l * c l := mul_comm _ _

/-! ### Assembly -/

/-- The integral bound at the first success. -/
theorem integral_le_add_tsum [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℕ → Set Ω) (hW : ∀ l, MeasurableSet (W l)) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hmiss : ∀ L : ℕ, P (⋂ l ∈ Finset.range L, (W l)ᶜ) ≤ ENNReal.ofReal (q ^ L))
    (X : Ω → ℝ) (hX : Integrable X P) (Θ : ℕ → Ω → ℝ) (ν c : ℕ → ℝ)
    (_hΘm : ∀ l, Measurable (Θ l)) (hΘ0 : ∀ l ω, 0 ≤ Θ l ω) (hΘi : ∀ l, Integrable (Θ l) P)
    (hν0 : ∀ l, 0 ≤ ν l) (hc0 : ∀ l, 0 ≤ c l) (hXΘ : ∀ l, ∀ ω ∈ W l, X ω ≤ Θ l ω + ν l)
    (hL2 : ∀ l, eLpNorm (fun ω => Θ l ω + ν l) 2 P ≤ ENNReal.ofReal (c l))
    (hsum : Summable fun l : ℕ => Real.sqrt q ^ l * c l) (L₀ : ℕ) :
    ∫ ω, X ω ∂P ≤ ∑ l ∈ Finset.range L₀, (∫ ω, Θ l ω ∂P + ν l * q ^ l) +
      ∑' l : ℕ, Real.sqrt q ^ (l + L₀) * c (l + L₀) := by
  have hnull := measure_iInter_compl_eq_zero P W q hq0 hq1 hmiss
  have hsplit : ∫ ω, X ω ∂P = ∫ ω in ⋃ l, firstSet W l, X ω ∂P := by
    rw [iUnion_firstSet, ← integral_add_compl (MeasurableSet.iUnion hW) hX,
      setIntegral_measure_zero _ hnull, add_zero]
  have hHas := hasSum_integral_iUnion (f := X) (μ := P) (measurableSet_firstSet hW)
    (pairwise_disjoint_firstSet W) hX.integrableOn
  rw [← hsplit] at hHas
  have hsumX : Summable fun l => ∫ ω in firstSet W l, X ω ∂P := hHas.summable
  have hdecomp := hHas.tsum_eq
  rw [← hdecomp, ← hsumX.sum_add_tsum_nat_add L₀]
  refine add_le_add (Finset.sum_le_sum fun l _ => ?_) ?_
  · exact setIntegral_firstSet_le_small P W hW q hq0 hmiss X hX Θ ν hΘ0 hΘi hν0 hXΘ l
  · exact ((summable_nat_add_iff L₀).2 hsumX).tsum_le_tsum
      (fun l => setIntegral_firstSet_le_large P W hW q hq0 hmiss X hX Θ ν c hΘ0 hΘi hν0 hc0 hXΘ
        hL2 (l + L₀))
      ((summable_nat_add_iff L₀).2 hsum)

end AhlbergHoffman.Ordinary.FirstSuccessAux
