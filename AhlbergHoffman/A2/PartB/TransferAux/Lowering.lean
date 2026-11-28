/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.Statements.Config
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Conditional single-edge lowering

Disintegrate the configuration law over all edges except one and compare the
sections of two measurable events under the resulting conditional law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.A2.PartB

private abbrev OtherWeights (e : Edge) := {f : Edge // f ≠ e} → ℝ≥0

private def otherWeights (e : Edge) (ω : Config) : OtherWeights e :=
  fun f => ω f.1

private def rebuild (e : Edge) (x : OtherWeights e) (s : ℝ≥0) : Config :=
  fun f => if h : f = e then s else x ⟨f, h⟩

private def sectionSet (e : Edge) (S : Set Config) (x : OtherWeights e) : Set (ℝ≥0) :=
  {s | rebuild e x s ∈ S}

private theorem measurable_otherWeights (e : Edge) : Measurable (otherWeights e) :=
  measurable_pi_iff.2 fun f => measurable_pi_apply f.1

private theorem otherEdges_eq_comap (e : Edge) :
    otherEdges e = MeasurableSpace.comap (otherWeights e) inferInstance := by
  simp only [otherEdges, MeasurableSpace.pi, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp]
  rfl

private theorem measurable_rebuild (e : Edge) :
    Measurable (fun p : OtherWeights e × ℝ≥0 => rebuild e p.1 p.2) := by
  apply measurable_pi_iff.2
  intro f
  by_cases h : f = e
  · simp [rebuild, h]
    exact measurable_snd
  · simp [rebuild, h]
    exact (measurable_pi_apply (⟨f, h⟩ : {f : Edge // f ≠ e})).comp measurable_fst

private theorem rebuild_otherWeights (e : Edge) (ω : Config) :
    rebuild e (otherWeights e ω) (ω e) = ω := by
  funext f
  by_cases h : f = e
  · subst f
    simp [rebuild]
  · simp [rebuild, otherWeights, h]

private theorem update_rebuild (e : Edge) (x : OtherWeights e) (s₀ s : ℝ≥0) :
    Function.update (rebuild e x s₀) e s = rebuild e x s := by
  funext f
  by_cases h : f = e
  · subst f
    simp [rebuild]
  · simp [rebuild, h]

private theorem condExp_indicator_eq_condDistrib
    (P : Measure Config) [IsProbabilityMeasure P] (e : Edge)
    {S : Set Config} (hS : MeasurableSet S) :
    (fun ω => (condDistrib (fun ω : Config => ω e) (otherWeights e) P
      (otherWeights e ω)).real (sectionSet e S (otherWeights e ω))) =ᵐ[P]
        condExp (otherEdges e) P (S.indicator fun _ => (1 : ℝ)) := by
  let X := otherWeights e
  let Y := fun ω : Config => ω e
  let κ := condDistrib Y X P
  let f : OtherWeights e × ℝ≥0 → ℝ := fun p =>
    S.indicator (fun _ => (1 : ℝ)) (rebuild e p.1 p.2)
  have hX : Measurable X := measurable_otherWeights e
  have hY : Measurable Y := measurable_pi_apply e
  have hf : StronglyMeasurable f := by
    exact ((measurable_const.indicator hS).comp (measurable_rebuild e)).stronglyMeasurable
  have hfun : (fun ω => f (X ω, Y ω)) = S.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    change S.indicator (fun _ => (1 : ℝ))
      (rebuild e (otherWeights e ω) (ω e)) = _
    rw [rebuild_otherWeights]
  have hfintegrable : Integrable (fun ω => f (X ω, Y ω)) P := by
    rw [hfun]
    exact (integrable_const (1 : ℝ)).indicator hS
  have hformula := condExp_prod_ae_eq_integral_condDistrib hX hY.aemeasurable hf hfintegrable
  rw [hfun] at hformula
  have hmeas (ω : Config) :
      MeasurableSet (sectionSet e S (X ω)) := by
    change MeasurableSet ((fun s => rebuild e (X ω) s) ⁻¹' S)
    have hp : Measurable (fun s : ℝ≥0 => ((X ω), s)) :=
      measurable_const.prodMk measurable_id
    exact hS.preimage ((measurable_rebuild e).comp hp)
  have hintegral (ω : Config) :
      (∫ s, f (X ω, s) ∂κ (X ω)) =
        (κ (X ω)).real (sectionSet e S (X ω)) := by
    change (∫ s, (sectionSet e S (X ω)).indicator (fun _ => (1 : ℝ)) s ∂κ (X ω)) = _
    rw [integral_indicator_const (1 : ℝ) (hmeas ω), smul_eq_mul, mul_one]
  rw [otherEdges_eq_comap e]
  filter_upwards [hformula] with ω hω
  change (κ (X ω)).real (sectionSet e S (X ω)) = _
  calc
    (κ (X ω)).real (sectionSet e S (X ω)) =
        ∫ s, f (X ω, s) ∂κ (X ω) := (hintegral ω).symm
    _ = condExp (MeasurableSpace.comap X inferInstance) P
        (S.indicator fun _ => (1 : ℝ)) ω := hω.symm

/-- Conditional lowering: if lowering the weight of `e` below `c` (keeping all other weights) sends every configuration
of `I` into `R`, and the conditional probability of `ω_e < c` given the other edges exceeds `δ`, then
`δ · P(I | σ(ω_f : f ≠ e)) ≤ P(R | σ(ω_f : f ≠ e))` almost surely. -/
theorem condExp_indicator_le_of_lower (P : Measure Config) [IsProbabilityMeasure P] (e : Edge)
    {c δ : ℝ}
    (hlow : ∀ᵐ ω ∂P, δ < condExp (otherEdges e) P
      ({ω' : Config | (ω' e : ℝ) < c}.indicator fun _ => (1 : ℝ)) ω)
    {I R : Set Config} (hI : MeasurableSet I) (hR : MeasurableSet R)
    (hIR : ∀ ω ∈ I, ∀ s : ℝ≥0, (s : ℝ) < c → Function.update ω e s ∈ R) :
    (fun ω => δ * P[I.indicator (fun _ => (1 : ℝ)) | otherEdges e] ω) ≤ᵐ[P]
      P[R.indicator (fun _ => (1 : ℝ)) | otherEdges e] := by
  let X := otherWeights e
  let Y := fun ω : Config => ω e
  let κ := condDistrib Y X P
  let L : Set Config := {ω | (ω e : ℝ) < c}
  have hL : MeasurableSet L :=
    measurableSet_lt ((measurable_pi_apply e).coe_nnreal_real) measurable_const
  have hlowFormula := condExp_indicator_eq_condDistrib P e hL
  have hIFormula := condExp_indicator_eq_condDistrib P e hI
  have hRFormula := condExp_indicator_eq_condDistrib P e hR
  have hlow' : ∀ᵐ ω ∂P,
      δ < (κ (X ω)).real (sectionSet e L (X ω)) := by
    filter_upwards [hlow, hlowFormula] with ω hω heq
    have hω' : δ < condExp (otherEdges e) P (L.indicator fun _ => (1 : ℝ)) ω := by
      simpa [L] using hω
    rw [← heq] at hω'
    exact hω'
  have hfiber (ω : Config)
      (hδ : δ < (κ (X ω)).real (sectionSet e L (X ω))) :
      δ * (κ (X ω)).real (sectionSet e I (X ω)) ≤
        (κ (X ω)).real (sectionSet e R (X ω)) := by
    by_cases hδnonneg : 0 ≤ δ
    · by_cases hIsection : (sectionSet e I (X ω)).Nonempty
      · obtain ⟨s₀, hs₀⟩ := hIsection
        have hlowSub : sectionSet e L (X ω) ⊆ sectionSet e R (X ω) := by
          intro s hs
          have hsLow : (s : ℝ) < c := by
            simpa [sectionSet, L, rebuild] using hs
          have hR' := hIR (rebuild e (X ω) s₀) hs₀ s hsLow
          rw [update_rebuild] at hR'
          exact hR'
        have hmass :
            (κ (X ω)).real (sectionSet e L (X ω)) ≤
              (κ (X ω)).real (sectionSet e R (X ω)) :=
          measureReal_mono hlowSub
        have hprob : (κ (X ω)).real (sectionSet e I (X ω)) ≤ 1 := by
          calc
            (κ (X ω)).real (sectionSet e I (X ω)) ≤ (κ (X ω)).real Set.univ :=
              measureReal_mono (subset_univ _)
            _ = 1 := by simp
        calc
          δ * (κ (X ω)).real (sectionSet e I (X ω)) ≤ δ * 1 :=
            mul_le_mul_of_nonneg_left hprob hδnonneg
          _ = δ := by ring
          _ ≤ (κ (X ω)).real (sectionSet e L (X ω)) := le_of_lt hδ
          _ ≤ (κ (X ω)).real (sectionSet e R (X ω)) := hmass
      · have hIempty : sectionSet e I (X ω) = ∅ := by
          exact Set.not_nonempty_iff_eq_empty.mp hIsection
        simp [hIempty, measureReal_nonneg]
    · have hI_nonneg : 0 ≤ (κ (X ω)).real (sectionSet e I (X ω)) :=
        measureReal_nonneg
      have hR_nonneg : 0 ≤ (κ (X ω)).real (sectionSet e R (X ω)) :=
        measureReal_nonneg
      calc
        δ * (κ (X ω)).real (sectionSet e I (X ω)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hδnonneg) hI_nonneg
        _ ≤ (κ (X ω)).real (sectionSet e R (X ω)) := hR_nonneg
  filter_upwards [hlow', hIFormula, hRFormula] with ω hω hIeq hReq
  change δ * condExp (otherEdges e) P (I.indicator fun _ => (1 : ℝ)) ω ≤
      condExp (otherEdges e) P (R.indicator fun _ => (1 : ℝ)) ω
  rw [← hIeq, ← hReq]
  exact hfiber ω hω

end AhlbergHoffman.A2.PartB
