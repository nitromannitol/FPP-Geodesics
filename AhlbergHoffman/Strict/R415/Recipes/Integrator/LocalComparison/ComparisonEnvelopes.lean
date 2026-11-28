/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Auxiliary
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.PhaseAverage

/-! # The three-road error envelope and its phase-uniform mean -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

def labelEnvelope (I : Run P p S) (l : I.Λ) (b : Fin (I.plan.phaseSize : ℕ)) : I.Ω → ℝ :=
  phaseEnvelope hPF hp hMoment hμ I (labelWorld l) l.2.1 b (l.2.2.1-8) (l.2.2.1+8)

def comparisonEnvelope (I : Run P p S) (l l' : I.Λ)
    (b b' : Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) : ℝ :=
  labelEnvelope hPF hp hMoment hμ I l b ω + labelEnvelope hPF hp hMoment hμ I l' b' ω +
    auxEnvelope hPF hp hMoment hμ I l ω

theorem integrable_comparisonEnvelope (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (l l' : I.Λ)
    (b b' : Fin (I.plan.phaseSize : ℕ)) :
    Integrable (comparisonEnvelope hPF hp hMoment hμ I l l' b b') (I.Q F) :=
  ((integrable_phaseEnvelope hPF hp hMoment hμ I hdiv _ _ _ _ _).add
    (integrable_phaseEnvelope hPF hp hMoment hμ I hdiv _ _ _ _ _)).add
    (integrable_auxEnvelope hPF hp hMoment hμ I l)

theorem spatialMeasurable_comparisonEnvelope (I : Run P p S) (l l' : I.Λ)
    (b b' : Fin (I.plan.phaseSize : ℕ)) :
    Measurable[spatialSigma I] (comparisonEnvelope hPF hp hMoment hμ I l l' b b') :=
  ((spatialMeasurable_phaseEnvelope hPF hp hMoment hμ I _ _ _ _ _).add
    (spatialMeasurable_phaseEnvelope hPF hp hMoment hμ I _ _ _ _ _)).add
    (spatialMeasurable_auxEnvelope hPF hp hMoment hμ I l)

theorem integral_comparisonEnvelope_le (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (l l' : I.Λ)
    (b b' : Fin (I.plan.phaseSize : ℕ)) :
    (∫ ω, comparisonEnvelope hPF hp hMoment hμ I l l' b b' ω ∂I.Q F) ≤ 51 * I.β := by
  have card (k : ℤ) : (Finset.Icc (k-8) (k+8)).card = 17 := by
    rw [Int.card_Icc]
    omega
  have h1 := integral_phaseEnvelope_le hPF hp hMoment hμ I hdiv (labelWorld l) l.2.1 b (l.2.2.1-8) (l.2.2.1+8)
  have h2 := integral_phaseEnvelope_le hPF hp hMoment hμ I hdiv (labelWorld l') l'.2.1 b' (l'.2.2.1-8) (l'.2.2.1+8)
  rw [card, Nat.cast_ofNat] at h1 h2
  have h3 := integral_auxEnvelope_le hPF hp hMoment hμ I l
  have hi1 : Integrable (labelEnvelope hPF hp hMoment hμ I l b) (I.Q F) :=
    integrable_phaseEnvelope hPF hp hMoment hμ I hdiv _ _ _ _ _
  have hi2 : Integrable (labelEnvelope hPF hp hMoment hμ I l' b') (I.Q F) :=
    integrable_phaseEnvelope hPF hp hMoment hμ I hdiv _ _ _ _ _
  have hi12 : Integrable (fun ω => labelEnvelope hPF hp hMoment hμ I l b ω +
      labelEnvelope hPF hp hMoment hμ I l' b' ω) (I.Q F) := hi1.add hi2
  change (∫ ω, labelEnvelope hPF hp hMoment hμ I l b ω ∂I.Q F) ≤ 17 * I.β at h1
  change (∫ ω, labelEnvelope hPF hp hMoment hμ I l' b' ω ∂I.Q F) ≤ 17 * I.β at h2
  unfold comparisonEnvelope
  rw [integral_add hi12 (integrable_auxEnvelope hPF hp hMoment hμ I l), integral_add hi1 hi2]
  linarith only [h1,h2,h3]

def centeredValue (h : Plane →L[ℝ] ℝ) (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (e : Config) (R : ParametrizedWalk) (u : ℝ) : ℝ := occurrencePotential B e R u - h (walkPoint R u)

theorem centeredValue_eq_of_vertex_eq (h : Plane →L[ℝ] ℝ)
    (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (e : Config)
    (R S' : ParametrizedWalk) (i j : ℤ) (hij : R.1.1 i = S'.1.1 j) :
    centeredValue h B e R i = centeredValue h B e S' j := by
  simp only [centeredValue, occurrencePotential, interpolateSequence_int, walkPoint_int, hij]

theorem two_interval_error {a b u v t E₁ E₂ : ℝ}
    (h1 : |a-t+u| ≤ E₁) (h2 : |b-t+v| ≤ E₂) : |a-b-(v-u)| ≤ E₁+E₂ := by
  have he : a-b-(v-u) = (a-t+u)-(b-t+v) := by ring
  rw [he]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

theorem three_interval_error {a b c u v t t' E₁ E₂ E₃ : ℝ}
    (h1 : |a-t+u| ≤ E₁) (h2 : |b-t'+v| ≤ E₂) (h3 : |c-t'+t| ≤ E₃) :
    |a+c-b-(v-u)| ≤ E₁+E₂+E₃ := by
  have he : a+c-b-(v-u) = ((a-t+u)+(c-t'+t))-(b-t'+v) := by ring
  rw [he]
  exact (abs_sub _ _).trans
    ((add_le_add ((abs_add_le _ _).trans (add_le_add h1 h3)) h2).trans_eq (by ring))

theorem ae_auxInterval_error (I : Run P p S) (l : I.Λ) :
    ∀ᵐ ω ∂I.Q F, ∀ u v : ℝ,
      (auxRoad I l ω).1.2 u ∈ Icc (-8 : ℝ) 8 → (auxRoad I l ω).1.2 v ∈ Icc (-8 : ℝ) 8 →
      |signedCost I.f.h (Gauges.environment I (labelWorld l) ω) (auxRoad I l ω) u v -
        centeredValue I.f.h (Gauges.calibration hPF hp hMoment hμ I.f)
          (Gauges.environment I (labelWorld l) ω) (auxRoad I l ω) v +
        centeredValue I.f.h (Gauges.calibration hPF hp hMoment hμ I.f)
          (Gauges.environment I (labelWorld l) ω) (auxRoad I l ω) u| ≤ auxEnvelope hPF hp hMoment hμ I l ω := by
  filter_upwards [ae_signedCost_error_le hPF hp hMoment hμ I (auxDirection I l)
    (labelWorld l) l.2.1 (nominalSite I l) (a := -8) (b := 8) (by norm_num)] with ω hω
  intro u v hu hv
  have hlo (t : ℝ) (ht : (auxRoad I l ω).1.2 t ∈ Icc (-8 : ℝ) 8) :
      cutParameter (auxRoad I l ω) (-8) ≤ t := (P1.cutParameter_le_iff _ _ _).mpr ht.1
  have hhi (t : ℝ) (ht : (auxRoad I l ω).1.2 t ∈ Icc (-8 : ℝ) 8) :
      t ≤ cutParameter (auxRoad I l ω) ((8 : ℤ)+1) :=
    ((P1.lt_cutParameter_iff _ _ _).mpr (ht.2.trans_lt (by norm_num))).le
  dsimp only [auxRoad] at hlo hhi
  exact hω u v (by simpa only [Int.cast_neg, Int.cast_ofNat] using hlo u hu)
    (by simpa only [Int.cast_add, Int.cast_ofNat, Int.cast_one] using hhi u hu)
    (by simpa only [Int.cast_neg, Int.cast_ofNat] using hlo v hv)
    (by simpa only [Int.cast_add, Int.cast_ofNat, Int.cast_one] using hhi v hv)

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
