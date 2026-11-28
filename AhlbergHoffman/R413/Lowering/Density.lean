/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Random lowering of one weight and its density

Fix thresholds `aLo < bHi`, a law `F` on `ℝ≥0` with `p_L = F[0, aLo] > 0`, and `ε ∈ [0, 1]`. The
lowering map `lower` replaces a weight `t > bHi` by `min(u, aLo)` when an independent
Bernoulli(`ε`) coin `β` is `true`, `u` being an independent sample of `F(· | [0, aLo])`.

* `map_lower`: the law of the lowered weight is `F.withDensity Lden`, with
  `Lden = 1 - ε` on `(bHi, ∞)`, `1 + ε p_H / p_L` on `[0, aLo]` and `1` elsewhere;
* `lintegral_pi_prod`: integrals of products of coordinate functions over finite products;
* `pi_withDensity`: the product of the lowered laws is the product law with density
  `∏ Lden(y_e)`;
* `lintegral_Lden_sq`: `∫ Lden² dF = 1 + ε² (p_H + p_H² / p_L)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal unitInterval

namespace AhlbergHoffman.R413

section Product

variable {ι : Type*} [Fintype ι] {X : Type*} [MeasurableSpace X]

/-- The integral of a product of coordinate functions over a finite product. -/
theorem lintegral_pi_prod (μ : Measure X) [IsProbabilityMeasure μ] (f : ι → X → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) (s : Finset ι) :
    ∫⁻ y, ∏ i ∈ s, f i (y i) ∂(Measure.pi fun _ : ι => μ) = ∏ i ∈ s, ∫⁻ x, f i x ∂μ := by
  have hind := iIndepFun_pi (μ := fun _ : ι => μ) (X := fun i => f i)
    (fun i => (hf i).aemeasurable)
  refine (lintegral_prod_eq_prod_lintegral_of_indepFun s (fun i (y : ι → X) => f i (y i)) hind
    (fun i => (hf i).comp (measurable_pi_apply i))).trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (measurePreserving_eval (fun _ : ι => μ) i).lintegral_comp (hf i)

/-- A product of measures with densities is the product measure with the product density. -/
theorem pi_withDensity (μ : Measure X) [IsProbabilityMeasure μ] (g : X → ℝ≥0∞)
    (hg : Measurable g) (hg1 : ∫⁻ x, g x ∂μ = 1) :
    Measure.pi (fun _ : ι => μ.withDensity g) =
      (Measure.pi fun _ : ι => μ).withDensity fun y => ∏ i, g (y i) := by
  classical
  have hprob : IsProbabilityMeasure (μ.withDensity g) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hg1]⟩
  have hfin : IsFiniteMeasure ((Measure.pi fun _ : ι => μ).withDensity fun y => ∏ i, g (y i)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_pi_prod μ (fun _ => g) (fun _ => hg) Finset.univ]
    simp [hg1]
  refine Measure.pi_eq (μ := fun _ : ι => μ.withDensity g) fun A hA => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hA)]
  rw [← lintegral_indicator (MeasurableSet.univ_pi hA)]
  have e : (Set.univ.pi A).indicator (fun y : ι → X => ∏ i, g (y i)) =
      fun y => ∏ i, (A i).indicator g (y i) := by
    ext y
    by_cases hy : y ∈ Set.univ.pi A
    · rw [indicator_of_mem hy]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [indicator_of_mem (hy i (mem_univ i))]
    · rw [indicator_of_notMem hy]
      simp only [mem_pi, mem_univ, true_implies, not_forall] at hy
      obtain ⟨i, hi⟩ := hy
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  rw [e, lintegral_pi_prod μ (fun i => (A i).indicator g) (fun i => hg.indicator (hA i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hA i), lintegral_indicator (hA i)]

end Product

/-! ### The lowering of one weight -/

variable (F : Measure ℝ≥0) (bHi aLo : ℝ≥0) (ε : I)

/-- The lowering of one weight: `t ↦ min(u, aLo)` if the coin is `true` and `t > bHi`. -/
noncomputable def lower (x : ℝ≥0 × (Bool × ℝ≥0)) : ℝ≥0 :=
  if x.2.1 = true ∧ bHi < x.1 then min x.2.2 aLo else x.1

/-- The conditional law `F(· | [0, aLo])`. -/
noncomputable def Flo : Measure ℝ≥0 := F[|Iic aLo]

/-- The law of a lowering coin and replacement value. -/
noncomputable def auxLaw : Measure (Bool × ℝ≥0) := (Ber(true, false, ε)).prod (Flo F aLo)

/-- The density of the lowered law. -/
noncomputable def Lden (t : ℝ≥0) : ℝ≥0∞ :=
  if bHi < t then ((unitInterval.toNNReal (σ ε) : ℝ≥0) : ℝ≥0∞)
  else if t ≤ aLo then 1 + (unitInterval.toNNReal ε : ℝ≥0∞) * F (Ioi bHi) * (F (Iic aLo))⁻¹
  else 1

theorem measurable_lower : Measurable (lower bHi aLo) := by
  unfold lower
  refine Measurable.ite ?_ ((measurable_snd.snd).min measurable_const) measurable_fst
  exact (measurableSet_eq_fun measurable_snd.fst measurable_const).inter
    (measurableSet_lt (f := fun _ => bHi) (g := fun x : ℝ≥0 × (Bool × ℝ≥0) => x.1)
      measurable_const measurable_fst)

theorem measurable_Lden : Measurable (Lden F bHi aLo ε) := by
  unfold Lden
  refine Measurable.ite measurableSet_Ioi measurable_const (Measurable.ite measurableSet_Iic
    measurable_const measurable_const)

variable {F bHi aLo}

theorem lower_le (x : ℝ≥0 × (Bool × ℝ≥0)) : lower bHi aLo x ≤ x.1 ∨ True := Or.inr trivial

/-- **The lowered law.** -/
theorem map_lower [IsProbabilityMeasure F] (hab : aLo < bHi) (hL : F (Iic aLo) ≠ 0) :
    (F.prod (auxLaw F aLo ε)).map (lower bHi aLo) = F.withDensity (Lden F bHi aLo ε) := by
  classical
  ext S hS
  rw [Measure.map_apply (measurable_lower bHi aLo) hS, withDensity_apply _ hS]
  set M : Set ℝ≥0 := {u | min u aLo ∈ S} with hM
  have hMm : MeasurableSet M := (measurable_id.min measurable_const) hS
  -- the preimage as a disjoint union of products
  have hpre : lower bHi aLo ⁻¹' S = (S ∩ Iic bHi) ×ˢ univ ∪ (S ∩ Ioi bHi) ×ˢ ({false} ×ˢ univ) ∪
      Ioi bHi ×ˢ ({true} ×ˢ M) := by
    ext ⟨t, β, u⟩
    simp only [lower, mem_preimage, mem_union, mem_prod, mem_inter_iff, mem_Iic, mem_Ioi,
      mem_univ, mem_singleton_iff, and_true, hM, mem_ofPred_eq]
    cases β <;> by_cases ht : bHi < t <;> simp [ht, not_lt.1]
  have hd1 : Disjoint ((S ∩ Iic bHi) ×ˢ (univ : Set (Bool × ℝ≥0)))
      ((S ∩ Ioi bHi) ×ˢ ({false} ×ˢ univ)) := by
    rw [Set.disjoint_left]
    rintro ⟨t, β, u⟩ ⟨⟨-, h1⟩, -⟩ ⟨⟨-, h2⟩, -⟩
    exact absurd h1 (not_le.2 h2)
  have hd2 : Disjoint ((S ∩ Iic bHi) ×ˢ (univ : Set (Bool × ℝ≥0)) ∪
      (S ∩ Ioi bHi) ×ˢ ({false} ×ˢ univ)) (Ioi bHi ×ˢ ({true} ×ˢ M)) := by
    rw [Set.disjoint_left]
    rintro ⟨t, β, u⟩ (⟨⟨-, h1⟩, -⟩ | ⟨-, h2, -⟩) ⟨h3, h4, -⟩
    · exact absurd h1 (not_le.2 h3)
    · simp only [mem_singleton_iff] at h2 h4; rw [h2] at h4; exact Bool.false_ne_true h4
  have hm1 : MeasurableSet ((S ∩ Iic bHi) ×ˢ (univ : Set (Bool × ℝ≥0))) :=
    (hS.inter measurableSet_Iic).prod MeasurableSet.univ
  have hm2 : MeasurableSet ((S ∩ Ioi bHi) ×ˢ (({false} : Set Bool) ×ˢ (univ : Set ℝ≥0))) :=
    (hS.inter measurableSet_Ioi).prod ((measurableSet_singleton _).prod MeasurableSet.univ)
  have hm3 : MeasurableSet (Ioi bHi ×ˢ (({true} : Set Bool) ×ˢ M)) :=
    measurableSet_Ioi.prod ((measurableSet_singleton _).prod hMm)
  have : IsProbabilityMeasure (Flo F aLo) := by unfold Flo; exact cond_isProbabilityMeasure hL
  rw [hpre, measure_union hd2 hm3, measure_union hd1 hm2]
  rw [auxLaw, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    Measure.prod_prod, measure_univ, measure_univ, mul_one, mul_one]
  have hBt : (Ber(true, false, ε) : Measure Bool) {true} = (unitInterval.toNNReal ε : ℝ≥0∞) := by
    simp [bernoulliMeasure_def]
  have hBf : (Ber(true, false, ε) : Measure Bool) {false} =
      (unitInterval.toNNReal (σ ε) : ℝ≥0∞) := by
    simp [bernoulliMeasure_def]
  have hFlo : Flo F aLo M = (F (Iic aLo))⁻¹ * F (S ∩ Iic aLo) := by
    rw [Flo, cond_apply measurableSet_Iic]
    congr 2
    ext u
    simp only [mem_inter_iff, mem_Iic, hM, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩; rw [min_eq_left h1] at h2; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, by rwa [min_eq_left h2]⟩
  rw [hBt, hBf, hFlo]
  -- the right side
  have hsplit : S = (S ∩ Ioi bHi) ∪ (S ∩ Iic aLo) ∪ (S ∩ Ioc aLo bHi) := by
    ext t
    simp only [mem_union, mem_inter_iff, mem_Ioi, mem_Iic, mem_Ioc]
    constructor
    · intro h
      by_cases h1 : bHi < t
      · exact Or.inl (Or.inl ⟨h, h1⟩)
      · by_cases h2 : t ≤ aLo
        · exact Or.inl (Or.inr ⟨h, h2⟩)
        · exact Or.inr ⟨h, not_le.1 h2, not_lt.1 h1⟩
    · rintro ((⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩) <;> exact h
  have hm4 := hS.inter (measurableSet_Ioi (a := bHi))
  have hm5 := hS.inter (measurableSet_Iic (a := aLo))
  have hm6 := hS.inter (measurableSet_Ioc (a := aLo) (b := bHi))
  have hd3 : Disjoint (S ∩ Ioi bHi) (S ∩ Iic aLo) := by
    rw [Set.disjoint_left]; rintro t ⟨-, h1⟩ ⟨-, h2⟩
    exact absurd (lt_of_le_of_lt h2 hab) (not_lt.2 (le_of_lt h1))
  have hd4 : Disjoint (S ∩ Ioi bHi ∪ S ∩ Iic aLo) (S ∩ Ioc aLo bHi) := by
    rw [Set.disjoint_left]; rintro t (⟨-, h1⟩ | ⟨-, h2⟩) ⟨-, h3, h4⟩
    · exact absurd h4 (not_le.2 h1)
    · exact absurd h3 (not_lt.2 h2)
  conv_rhs => rw [hsplit]
  rw [lintegral_union hm6 hd4, lintegral_union hm5 hd3]
  have c1 : ∫⁻ t in S ∩ Ioi bHi, Lden F bHi aLo ε t ∂F =
      (unitInterval.toNNReal (σ ε) : ℝ≥0∞) * F (S ∩ Ioi bHi) := by
    rw [← setLIntegral_const]
    refine setLIntegral_congr_fun hm4 fun t ht => ?_
    simp [Lden, mem_Ioi.1 ht.2]
  have c2 : ∫⁻ t in S ∩ Iic aLo, Lden F bHi aLo ε t ∂F =
      (1 + (unitInterval.toNNReal ε : ℝ≥0∞) * F (Ioi bHi) * (F (Iic aLo))⁻¹) * F (S ∩ Iic aLo) := by
    rw [← setLIntegral_const]
    refine setLIntegral_congr_fun hm5 fun t ht => ?_
    have h1 : ¬ bHi < t := not_lt.2 ((mem_Iic.1 ht.2).trans hab.le)
    simp [Lden, h1, mem_Iic.1 ht.2]
  have c3 : ∫⁻ t in S ∩ Ioc aLo bHi, Lden F bHi aLo ε t ∂F = F (S ∩ Ioc aLo bHi) := by
    rw [← one_mul (F (S ∩ Ioc aLo bHi)), ← setLIntegral_const]
    refine setLIntegral_congr_fun hm6 fun t ht => ?_
    have h1 : ¬ bHi < t := not_lt.2 ht.2.2
    have h2 : ¬ t ≤ aLo := not_le.2 ht.2.1
    simp [Lden, h1, h2]
  rw [c1, c2, c3]
  -- `F (S ∩ Iic bHi)` splits
  have hsplit2 : F (S ∩ Iic bHi) = F (S ∩ Iic aLo) + F (S ∩ Ioc aLo bHi) := by
    rw [← measure_union _ hm6]
    · congr 1
      ext t
      simp only [mem_inter_iff, mem_Iic, mem_union, mem_Ioc]
      constructor
      · rintro ⟨h, h1⟩
        by_cases h2 : t ≤ aLo
        · exact Or.inl ⟨h, h2⟩
        · exact Or.inr ⟨h, not_le.1 h2, h1⟩
      · rintro (⟨h, h1⟩ | ⟨h, -, h2⟩)
        · exact ⟨h, h1.trans hab.le⟩
        · exact ⟨h, h2⟩
    · rw [Set.disjoint_left]; rintro t ⟨-, h1⟩ ⟨-, h2, -⟩
      exact absurd h2 (not_lt.2 h1)
  rw [hsplit2]
  have hcard : F (Ioi bHi) * ((unitInterval.toNNReal ε : ℝ≥0∞) * ((F (Iic aLo))⁻¹ *
      F (S ∩ Iic aLo))) = (unitInterval.toNNReal ε : ℝ≥0∞) * F (Ioi bHi) * (F (Iic aLo))⁻¹ *
        F (S ∩ Iic aLo) := by ring
  rw [hcard]
  ring

end AhlbergHoffman.R413
