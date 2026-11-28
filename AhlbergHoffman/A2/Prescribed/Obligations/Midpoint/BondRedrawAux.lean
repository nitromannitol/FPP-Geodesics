/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.Statements.Config
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Helpers for the one-bond redraw kernel

Helpers for `exists_bondRedraw_kernel` (Part III, Section 4.4). We disintegrate the
configuration law over the weights of all edges except one (the technique of
`A2.PartB.condExp_indicator_eq_condDistrib`, whose API is private), and build the redraw kernel
from the conditional law `λ_η` of the edge weight.

* `sweepAcRestrict lam B`: the conditional law restricted and normalised to `B`, with the default
  `δ₀` where `lam x B = 0`;
* `sweepAcKernel e t ρ`: keep the configuration when `ω_e ≤ t`, otherwise redraw `ω_e` from `ρ`
  given the other weights;
* `sweepAc_measure_eq_lintegral`: the disintegration `P S = ∫ λ_{ω'}(S section) dP`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- The weights of all edges other than `e`. -/
abbrev SweepAcOther (e : Edge) := {f : Edge // f ≠ e} → ℝ≥0

/-- Restriction of a configuration to the edges other than `e`. -/
def sweepAcOther (e : Edge) (ω : Config) : SweepAcOther e :=
  fun f => ω f.1

/-- The configuration with other weights `x` and weight `s` on `e`. -/
def sweepAcRebuild (e : Edge) (x : SweepAcOther e) (s : ℝ≥0) : Config :=
  fun f => if h : f = e then s else x ⟨f, h⟩

/-- The set of weights `s` of `e` such that the configuration with other weights `x` and weight
`s` on `e` lies in `S`. -/
def sweepAcSection (e : Edge) (S : Set Config) (x : SweepAcOther e) : Set ℝ≥0 :=
  {s | sweepAcRebuild e x s ∈ S}

/-- The set of weights below the real number `c`. -/
def sweepAcLow (c : ℝ) : Set ℝ≥0 := {s | (s : ℝ) < c}

theorem sweepAc_measurable_other (e : Edge) : Measurable (sweepAcOther e) :=
  measurable_pi_iff.2 fun f => measurable_pi_apply f.1

theorem sweepAc_otherEdges_eq_comap (e : Edge) :
    otherEdges e = MeasurableSpace.comap (sweepAcOther e) inferInstance := by
  simp only [otherEdges, MeasurableSpace.pi, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp]
  rfl

theorem sweepAc_measurable_rebuild (e : Edge) :
    Measurable (fun p : SweepAcOther e × ℝ≥0 => sweepAcRebuild e p.1 p.2) := by
  apply measurable_pi_iff.2
  intro f
  by_cases h : f = e
  · simp [sweepAcRebuild, h]
    exact measurable_snd
  · simp [sweepAcRebuild, h]
    exact (measurable_pi_apply (⟨f, h⟩ : {f : Edge // f ≠ e})).comp measurable_fst

theorem sweepAc_measurable_rebuild_right (e : Edge) (x : SweepAcOther e) :
    Measurable (sweepAcRebuild e x) :=
  (sweepAc_measurable_rebuild e).comp (measurable_const.prodMk measurable_id)

theorem sweepAc_rebuild_other (e : Edge) (ω : Config) :
    sweepAcRebuild e (sweepAcOther e ω) (ω e) = ω := by
  funext f
  by_cases h : f = e
  · subst f
    simp [sweepAcRebuild]
  · simp [sweepAcRebuild, sweepAcOther, h]

theorem sweepAc_rebuild_self (e : Edge) (x : SweepAcOther e) (s : ℝ≥0) :
    sweepAcRebuild e x s e = s := by
  simp [sweepAcRebuild]

theorem sweepAc_rebuild_ne (e : Edge) (x : SweepAcOther e) (s : ℝ≥0) {f : Edge} (h : f ≠ e) :
    sweepAcRebuild e x s f = x ⟨f, h⟩ := by
  simp [sweepAcRebuild, h]

theorem sweepAc_measurableSet_section (e : Edge) {S : Set Config} (hS : MeasurableSet S)
    (x : SweepAcOther e) : MeasurableSet (sweepAcSection e S x) :=
  hS.preimage (sweepAc_measurable_rebuild_right e x)

theorem sweepAc_measurableSet_low (c : ℝ) : MeasurableSet (sweepAcLow c) :=
  measurableSet_lt measurable_coe_nnreal_real measurable_const

theorem sweepAc_section_low (e : Edge) (c : ℝ) (x : SweepAcOther e) :
    sweepAcSection e {ω : Config | (ω e : ℝ) < c} x = sweepAcLow c := by
  ext s
  simp [sweepAcSection, sweepAcLow, sweepAc_rebuild_self]

theorem sweepAc_condExp_indicator_eq_condDistrib
    (P : Measure Config) [IsProbabilityMeasure P] (e : Edge)
    {S : Set Config} (hS : MeasurableSet S) :
    (fun ω => (condDistrib (fun ω : Config => ω e) (sweepAcOther e) P
      (sweepAcOther e ω)).real (sweepAcSection e S (sweepAcOther e ω))) =ᵐ[P]
        condExp (otherEdges e) P (S.indicator fun _ => (1 : ℝ)) := by
  let X := sweepAcOther e
  let Y := fun ω : Config => ω e
  let κ := condDistrib Y X P
  let f : SweepAcOther e × ℝ≥0 → ℝ := fun p =>
    S.indicator (fun _ => (1 : ℝ)) (sweepAcRebuild e p.1 p.2)
  have hX : Measurable X := sweepAc_measurable_other e
  have hY : Measurable Y := measurable_pi_apply e
  have hf : StronglyMeasurable f := by
    exact ((measurable_const.indicator hS).comp (sweepAc_measurable_rebuild e)).stronglyMeasurable
  have hfun : (fun ω => f (X ω, Y ω)) = S.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    change S.indicator (fun _ => (1 : ℝ))
      (sweepAcRebuild e (sweepAcOther e ω) (ω e)) = _
    rw [sweepAc_rebuild_other]
  have hfintegrable : Integrable (fun ω => f (X ω, Y ω)) P := by
    rw [hfun]
    exact (integrable_const (1 : ℝ)).indicator hS
  have hformula := condExp_prod_ae_eq_integral_condDistrib hX hY.aemeasurable hf hfintegrable
  rw [hfun] at hformula
  have hmeas (ω : Config) :
      MeasurableSet (sweepAcSection e S (X ω)) :=
    sweepAc_measurableSet_section e hS (X ω)
  have hintegral (ω : Config) :
      (∫ s, f (X ω, s) ∂κ (X ω)) =
        (κ (X ω)).real (sweepAcSection e S (X ω)) := by
    change (∫ s, (sweepAcSection e S (X ω)).indicator (fun _ => (1 : ℝ)) s ∂κ (X ω)) = _
    rw [integral_indicator_const (1 : ℝ) (hmeas ω), smul_eq_mul, mul_one]
  rw [sweepAc_otherEdges_eq_comap e]
  filter_upwards [hformula] with ω hω
  change (κ (X ω)).real (sweepAcSection e S (X ω)) = _
  calc
    (κ (X ω)).real (sweepAcSection e S (X ω)) =
        ∫ s, f (X ω, s) ∂κ (X ω) := (hintegral ω).symm
    _ = condExp (MeasurableSpace.comap X inferInstance) P
        (S.indicator fun _ => (1 : ℝ)) ω := hω.symm

/-- The lowering hypothesis forces `t - δ > 0`. -/
theorem sweepAc_sub_pos (P : Measure Config) [IsProbabilityMeasure P] (e : Edge) (t δ : ℝ)
    (hδ : 0 < δ)
    (hlow : ∀ᵐ ω ∂P, δ < condExp (otherEdges e) P
      ({ω' : Config | (ω' e : ℝ) < t - δ}.indicator fun _ => (1 : ℝ)) ω) :
    0 < t - δ := by
  obtain ⟨ω, hω⟩ := hlow.exists
  by_contra h
  have hempty : {ω' : Config | (ω' e : ℝ) < t - δ} = ∅ := by
    ext ω'
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    linarith [NNReal.coe_nonneg (ω' e)]
  rw [hempty] at hω
  simp at hω
  linarith

/-- Almost surely the conditional law gives mass more than `δ` to `[0, t - δ)`. -/
theorem sweepAc_low_ae (P : Measure Config) [IsProbabilityMeasure P] (e : Edge) (t δ : ℝ)
    (hδ : 0 < δ)
    (hlow : ∀ᵐ ω ∂P, δ < condExp (otherEdges e) P
      ({ω' : Config | (ω' e : ℝ) < t - δ}.indicator fun _ => (1 : ℝ)) ω) :
    ∀ᵐ ω ∂P, ENNReal.ofReal δ <
      condDistrib (fun ω : Config => ω e) (sweepAcOther e) P (sweepAcOther e ω)
        (sweepAcLow (t - δ)) := by
  have hL : MeasurableSet {ω : Config | (ω e : ℝ) < t - δ} :=
    measurableSet_lt ((measurable_pi_apply e).coe_nnreal_real) measurable_const
  filter_upwards [hlow, sweepAc_condExp_indicator_eq_condDistrib P e hL] with ω h1 h2
  rw [sweepAc_section_low] at h2
  rw [← h2] at h1
  rw [ENNReal.ofReal_lt_iff_lt_toReal hδ.le (measure_ne_top _ _)]
  exact h1

/-- Disintegration of `P` over the weights of the other edges. -/
theorem sweepAc_measure_eq_lintegral (P : Measure Config) [IsProbabilityMeasure P] (e : Edge)
    {S : Set Config} (hS : MeasurableSet S) :
    P S = ∫⁻ ω, condDistrib (fun ω : Config => ω e) (sweepAcOther e) P (sweepAcOther e ω)
      (sweepAcSection e S (sweepAcOther e ω)) ∂P := by
  have hX : Measurable (sweepAcOther e) := sweepAc_measurable_other e
  have hY : Measurable (fun ω : Config => ω e) := measurable_pi_apply e
  have hT : MeasurableSet {p : SweepAcOther e × ℝ≥0 | sweepAcRebuild e p.1 p.2 ∈ S} :=
    hS.preimage (sweepAc_measurable_rebuild e)
  have h1 := compProd_map_condDistrib (μ := P) (X := sweepAcOther e)
    (Y := fun ω : Config => ω e) hX.aemeasurable hY.aemeasurable
  have h2 : P S = (P.map fun a => (sweepAcOther e a, a e))
      {p : SweepAcOther e × ℝ≥0 | sweepAcRebuild e p.1 p.2 ∈ S} := by
    rw [Measure.map_apply (hX.prodMk hY) hT]
    congr 1
    ext ω
    simp [sweepAc_rebuild_other]
  rw [h2, ← h1, Measure.compProd_apply hT,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hT) hX]
  rfl

/-- The conditional law `lam x` restricted and normalised to `B`; the default `δ₀` is used where
`lam x B = 0`. -/
noncomputable def sweepAcRestrict {β : Type*} [MeasurableSpace β] (lam : Kernel β ℝ≥0)
    (B : Set ℝ≥0) (hB : MeasurableSet B) : Kernel β ℝ≥0 where
  toFun x := if 0 < lam x B then (lam x)[|B] else Measure.dirac 0
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    have hpos : MeasurableSet {x | 0 < lam x B} :=
      measurableSet_lt measurable_const (Kernel.measurable_coe lam hB)
    have hmeas : Measurable fun x => if 0 < lam x B then ((lam x)[|B]) S else
        (Measure.dirac (0 : ℝ≥0)) S := by
      refine Measurable.ite hpos ?_ ?_
      · simp_rw [cond_apply hB]
        exact (Kernel.measurable_coe lam hB).inv.mul (Kernel.measurable_coe lam (hB.inter hS))
      · exact measurable_const
    convert hmeas using 2 with x
    split_ifs <;> rfl

theorem sweepAcRestrict_apply_of_pos {β : Type*} [MeasurableSpace β] (lam : Kernel β ℝ≥0)
    (B : Set ℝ≥0) (hB : MeasurableSet B) {x : β} (hx : 0 < lam x B) :
    sweepAcRestrict lam B hB x = (lam x)[|B] := by
  simp [sweepAcRestrict, hx]

theorem sweepAcRestrict_apply_of_not_pos {β : Type*} [MeasurableSpace β] (lam : Kernel β ℝ≥0)
    (B : Set ℝ≥0) (hB : MeasurableSet B) {x : β} (hx : ¬ 0 < lam x B) :
    sweepAcRestrict lam B hB x = Measure.dirac 0 := by
  simp [sweepAcRestrict, hx]

instance sweepAcRestrict_isMarkovKernel {β : Type*} [MeasurableSpace β] (lam : Kernel β ℝ≥0)
    [IsMarkovKernel lam] (B : Set ℝ≥0) (hB : MeasurableSet B) :
    IsMarkovKernel (sweepAcRestrict lam B hB) where
  isProbabilityMeasure x := by
    by_cases hx : 0 < lam x B
    · rw [sweepAcRestrict_apply_of_pos lam B hB hx]
      exact cond_isProbabilityMeasure hx.ne'
    · rw [sweepAcRestrict_apply_of_not_pos lam B hB hx]
      infer_instance

theorem sweepAcRestrict_ae_mem {β : Type*} [MeasurableSpace β] (lam : Kernel β ℝ≥0)
    (B : Set ℝ≥0) (hB : MeasurableSet B) (h0 : (0 : ℝ≥0) ∈ B) (x : β) :
    ∀ᵐ s ∂(sweepAcRestrict lam B hB x), s ∈ B := by
  by_cases hx : 0 < lam x B
  · rw [sweepAcRestrict_apply_of_pos lam B hB hx]
    exact ae_cond_mem hB
  · rw [sweepAcRestrict_apply_of_not_pos lam B hB hx]
    exact (ae_dirac_iff (p := fun s => s ∈ B) hB).2 h0

theorem sweepAcRestrict_apply_le {β : Type*} [MeasurableSpace β] (lam : Kernel β ℝ≥0)
    (B : Set ℝ≥0) (hB : MeasurableSet B) {x : β} {r : ℝ≥0∞} (hx : r < lam x B)
    (T : Set ℝ≥0) :
    sweepAcRestrict lam B hB x T ≤ r⁻¹ * lam x T := by
  have hpos : 0 < lam x B := lt_of_le_of_lt (by simp) hx
  rw [sweepAcRestrict_apply_of_pos lam B hB hpos, cond_apply hB]
  exact mul_le_mul' (ENNReal.inv_le_inv.2 hx.le) (measure_mono inter_subset_right)

/-- Keep the configuration when `ω_e ≤ t`; otherwise redraw the weight of `e` from `ρ` given the
other weights. -/
noncomputable def sweepAcKernel (e : Edge) (t : ℝ) (ρ : Kernel (SweepAcOther e) ℝ≥0)
    [IsSFiniteKernel ρ] :
    Kernel Config Config where
  toFun ω := if (ω e : ℝ) ≤ t then Measure.dirac ω else
    (ρ (sweepAcOther e ω)).map (sweepAcRebuild e (sweepAcOther e ω))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    have hle : MeasurableSet {ω : Config | (ω e : ℝ) ≤ t} :=
      measurableSet_le ((measurable_pi_apply e).coe_nnreal_real) measurable_const
    have hT : MeasurableSet {p : SweepAcOther e × ℝ≥0 | sweepAcRebuild e p.1 p.2 ∈ S} :=
      hS.preimage (sweepAc_measurable_rebuild e)
    have hmeas : Measurable fun ω : Config => if (ω e : ℝ) ≤ t then (Measure.dirac ω) S else
        ((ρ (sweepAcOther e ω)).map (sweepAcRebuild e (sweepAcOther e ω))) S := by
      refine Measurable.ite hle ?_ ?_
      · simp_rw [Measure.dirac_apply' _ hS]
        exact measurable_one.indicator hS
      · have : ∀ ω : Config, ((ρ (sweepAcOther e ω)).map
            (sweepAcRebuild e (sweepAcOther e ω))) S =
            ρ (sweepAcOther e ω) (Prod.mk (sweepAcOther e ω) ⁻¹'
              {p : SweepAcOther e × ℝ≥0 | sweepAcRebuild e p.1 p.2 ∈ S}) := fun ω => by
          rw [Measure.map_apply (sweepAc_measurable_rebuild_right e _) hS]
          rfl
        simp_rw [this]
        exact (Kernel.measurable_kernel_prodMk_left hT).comp (sweepAc_measurable_other e)
    convert hmeas using 2 with ω
    split_ifs <;> rfl

theorem sweepAcKernel_apply_of_le (e : Edge) (t : ℝ) (ρ : Kernel (SweepAcOther e) ℝ≥0)
    [IsSFiniteKernel ρ]
    {ω : Config} (h : (ω e : ℝ) ≤ t) : sweepAcKernel e t ρ ω = Measure.dirac ω := by
  simp [sweepAcKernel, h]

theorem sweepAcKernel_apply_of_lt (e : Edge) (t : ℝ) (ρ : Kernel (SweepAcOther e) ℝ≥0)
    [IsSFiniteKernel ρ]
    {ω : Config} (h : t < (ω e : ℝ)) : sweepAcKernel e t ρ ω =
      (ρ (sweepAcOther e ω)).map (sweepAcRebuild e (sweepAcOther e ω)) := by
  simp [sweepAcKernel, not_le.2 h]

instance sweepAcKernel_isMarkovKernel (e : Edge) (t : ℝ) (ρ : Kernel (SweepAcOther e) ℝ≥0)
    [IsMarkovKernel ρ] : IsMarkovKernel (sweepAcKernel e t ρ) where
  isProbabilityMeasure ω := by
    by_cases h : (ω e : ℝ) ≤ t
    · rw [sweepAcKernel_apply_of_le e t ρ h]
      infer_instance
    · rw [sweepAcKernel_apply_of_lt e t ρ (not_le.1 h)]
      infer_instance

/-- The pathwise properties of the redraw kernel. -/
theorem sweepAcKernel_ae (e : Edge) (t δ : ℝ) (hδ : 0 < δ) (ρ : Kernel (SweepAcOther e) ℝ≥0)
    [IsSFiniteKernel ρ] (hρ : ∀ x, ∀ᵐ s ∂(ρ x), s ∈ sweepAcLow (t - δ)) (ω : Config) :
    ∀ᵐ ω' ∂(sweepAcKernel e t ρ ω), (∀ f : Edge, f ≠ e → ω' f = ω f) ∧ ω' e ≤ ω e ∧
      (t < (ω e : ℝ) → (ω' e : ℝ) < t - δ) := by
  by_cases h : (ω e : ℝ) ≤ t
  · rw [sweepAcKernel_apply_of_le e t ρ h, ae_dirac_eq, Filter.eventually_pure]
    exact ⟨fun _ _ => rfl, le_rfl, fun h' => absurd h (not_le.2 h')⟩
  · have hlt := not_le.1 h
    rw [sweepAcKernel_apply_of_lt e t ρ hlt]
    have h1 : MeasurableSet {ω' : Config | ∀ f : Edge, f ≠ e → ω' f = ω f} := by
      have : {ω' : Config | ∀ f : Edge, f ≠ e → ω' f = ω f} =
          ⋂ f : Edge, ⋂ (_ : f ≠ e), {ω' | ω' f = ω f} := by
        ext; simp
      rw [this]
      exact MeasurableSet.iInter fun f => MeasurableSet.iInter fun _ =>
        (measurableSet_singleton (ω f)).preimage (measurable_pi_apply f)
    have h2 : MeasurableSet {ω' : Config | ω' e ≤ ω e} :=
      measurableSet_le (measurable_pi_apply e) measurable_const
    have h3 : MeasurableSet {ω' : Config | (ω' e : ℝ) < t - δ} :=
      measurableSet_lt ((measurable_pi_apply e).coe_nnreal_real) measurable_const
    have hset : MeasurableSet {ω' : Config | (∀ f : Edge, f ≠ e → ω' f = ω f) ∧ ω' e ≤ ω e ∧
        (ω' e : ℝ) < t - δ} := h1.inter (h2.inter h3)
    have hae : ∀ᵐ ω' ∂((ρ (sweepAcOther e ω)).map
        (sweepAcRebuild e (sweepAcOther e ω))), (∀ f : Edge, f ≠ e → ω' f = ω f) ∧
          ω' e ≤ ω e ∧ (ω' e : ℝ) < t - δ := by
      rw [ae_map_iff (sweepAc_measurable_rebuild_right e _).aemeasurable hset]
      filter_upwards [hρ (sweepAcOther e ω)] with s hs
      have hs' : (s : ℝ) < t - δ := hs
      refine ⟨fun f hf => ?_, ?_, ?_⟩
      · rw [sweepAc_rebuild_ne e _ s hf]
        rfl
      · rw [sweepAc_rebuild_self, ← NNReal.coe_le_coe]
        linarith
      · rw [sweepAc_rebuild_self]
        exact hs'
    filter_upwards [hae] with ω' h
    exact ⟨h.1, h.2.1, fun _ => h.2.2⟩

/-- **One redrawn bond has absolutely continuous output** (the statement of
`exists_bondRedraw_kernel`). -/
theorem sweepAc_exists_kernel (P : Measure Config) [IsProbabilityMeasure P] (e : Edge) (t δ : ℝ)
    (hδ : 0 < δ)
    (hlow : ∀ᵐ ω ∂P, δ < condExp (otherEdges e) P
      ({ω' : Config | (ω' e : ℝ) < t - δ}.indicator fun _ => (1 : ℝ)) ω) :
    ∃ κ : ProbabilityTheory.Kernel Config Config, ProbabilityTheory.IsMarkovKernel κ ∧
      (∀ ω, ∀ᵐ ω' ∂(κ ω), (∀ f : Edge, f ≠ e → ω' f = ω f) ∧ ω' e ≤ ω e ∧
        (t < (ω e : ℝ) → (ω' e : ℝ) < t - δ)) ∧
      ∀ (C : ℝ≥0∞), C ≠ ⊤ → ∀ ν : Measure Config, ν ≤ C • P →
        ν.bind κ ≤ (C * ENNReal.ofReal (1 + δ⁻¹)) • P := by
  classical
  have hpos : 0 < t - δ := sweepAc_sub_pos P e t δ hδ hlow
  set lam := condDistrib (fun ω : Config => ω e) (sweepAcOther e) P with hlam
  have hB : MeasurableSet (sweepAcLow (t - δ)) := sweepAc_measurableSet_low _
  have h0 : (0 : ℝ≥0) ∈ sweepAcLow (t - δ) := by simp [sweepAcLow, hpos]
  set ρ := sweepAcRestrict lam (sweepAcLow (t - δ)) hB with hρ
  refine ⟨sweepAcKernel e t ρ, inferInstance, ?_, ?_⟩
  · exact sweepAcKernel_ae e t δ hδ ρ (sweepAcRestrict_ae_mem lam _ hB h0)
  intro C hC ν hν
  rw [Measure.le_iff]
  intro S hS
  have hlowae := sweepAc_low_ae P e t δ hδ hlow
  have hT : MeasurableSet {p : SweepAcOther e × ℝ≥0 | sweepAcRebuild e p.1 p.2 ∈ S} :=
    hS.preimage (sweepAc_measurable_rebuild e)
  have hmeasLam : Measurable fun ω : Config =>
      lam (sweepAcOther e ω) (sweepAcSection e S (sweepAcOther e ω)) :=
    (Kernel.measurable_kernel_prodMk_left hT).comp (sweepAc_measurable_other e)
  have hbound : ∀ᵐ ω ∂P, sweepAcKernel e t ρ ω S ≤ S.indicator 1 ω +
      ENNReal.ofReal δ⁻¹ * lam (sweepAcOther e ω) (sweepAcSection e S (sweepAcOther e ω)) := by
    filter_upwards [hlowae] with ω hω
    by_cases h : (ω e : ℝ) ≤ t
    · rw [sweepAcKernel_apply_of_le e t ρ h, Measure.dirac_apply' _ hS]
      exact le_self_add
    · rw [sweepAcKernel_apply_of_lt e t ρ (not_le.1 h),
        Measure.map_apply (sweepAc_measurable_rebuild_right e _) hS]
      have := sweepAcRestrict_apply_le lam (sweepAcLow (t - δ)) hB hω
        (sweepAcSection e S (sweepAcOther e ω))
      rw [← ENNReal.ofReal_inv_of_pos hδ] at this
      exact this.trans le_add_self
  have hmeasInd : Measurable (S.indicator (1 : Config → ℝ≥0∞)) := measurable_one.indicator hS
  have hnu : ∫⁻ ω, sweepAcKernel e t ρ ω S ∂ν ≤
      ∫⁻ ω, sweepAcKernel e t ρ ω S ∂(C • P) := lintegral_mono' hν le_rfl
  calc (ν.bind (sweepAcKernel e t ρ)) S
      = ∫⁻ ω, sweepAcKernel e t ρ ω S ∂ν :=
        Measure.bind_apply hS (sweepAcKernel e t ρ).measurable.aemeasurable
    _ ≤ ∫⁻ ω, sweepAcKernel e t ρ ω S ∂(C • P) := hnu
    _ = C * ∫⁻ ω, sweepAcKernel e t ρ ω S ∂P := lintegral_smul_measure _ _
    _ ≤ C * ∫⁻ ω, (S.indicator 1 ω + ENNReal.ofReal δ⁻¹ *
          lam (sweepAcOther e ω) (sweepAcSection e S (sweepAcOther e ω))) ∂P := by
        exact mul_le_mul_right (lintegral_mono_ae hbound) C
    _ = C * ((1 + ENNReal.ofReal δ⁻¹) * P S) := by
        rw [lintegral_add_left hmeasInd, lintegral_const_mul _ hmeasLam,
          ← sweepAc_measure_eq_lintegral P e hS, lintegral_indicator_one hS]
        ring
    _ = ((C * ENNReal.ofReal (1 + δ⁻¹)) • P) S := by
        rw [Measure.smul_apply, smul_eq_mul,
          ENNReal.ofReal_add zero_le_one (inv_nonneg.2 hδ.le), ENNReal.ofReal_one]
        ring

end AhlbergHoffman.A2.Prescribed
