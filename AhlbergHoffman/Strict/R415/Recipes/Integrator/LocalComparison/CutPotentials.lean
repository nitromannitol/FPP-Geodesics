/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Tracking
import Mathlib.MeasureTheory.Function.Floor

/-! # Integrable cuts in a different comparison environment

Finite sets give integrability without a joint independence assumption
between a road and the comparison world's calibration.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

def centeredOccurrence (I : Run P p S) (w : WorldKey)
    (R : I.Ω → ParametrizedWalk) (u : I.Ω → ℝ) (ω : I.Ω) : ℝ :=
  occurrencePotential (Gauges.calibration hPF hp hMoment hμ I.f)
    (Gauges.environment I w ω) (R ω) (u ω) - I.f.h (walkPoint (R ω) (u ω))

theorem integrable_centeredOccurrence_finite (I : Run P p S) (w : WorldKey)
    (R : I.Ω → ParametrizedWalk) (hR : Measurable (fun ω => (R ω).1))
    (u : I.Ω → ℝ) (hu : Measurable u) (V : Finset (ℤ × ℤ))
    (hV : ∀ᵐ ω ∂I.Q F,
      (R ω).1.1 ⌊u ω⌋ ∈ V ∧ (R ω).1.1 (⌊u ω⌋ + 1) ∈ V) :
    Integrable (centeredOccurrence hPF hp hMoment hμ I w R u) (I.Q F) := by
  let θ : I.Ω → ℝ := fun ω => u ω - (⌊u ω⌋ : ℤ)
  have hf := Int.measurable_floor.comp hu
  have hθ : Measurable θ := hu.sub ((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp hf)
  have ht0 (ω : I.Ω) : 0 ≤ θ ω := occurrenceFraction_nonneg _
  have ht1 (ω : I.Ω) : θ ω ≤ 1 := occurrenceFraction_le_one _
  have h0 := Recipes.Integrator.integrable_vertexPotential_finite hPF hp hMoment hμ I w V
    (fun ω => (R ω).1.1 ⌊u ω⌋) (measurable_walkVertex hR hf)
    (hV.mono fun _ h => h.1)
  have h1 := Recipes.Integrator.integrable_vertexPotential_finite hPF hp hMoment hμ I w V
    (fun ω => (R ω).1.1 (⌊u ω⌋ + 1)) (measurable_walkVertex hR (hf.add_const 1))
    (hV.mono fun _ h => h.2)
  have ha := h0.bdd_mul (measurable_const.sub hθ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => show ‖1 - θ ω‖ ≤ (1 : ℝ) by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (ht1 ω))]
      linarith only [ht0 ω])
  have hb := h1.bdd_mul hθ.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => show ‖θ ω‖ ≤ (1 : ℝ) by
      rw [Real.norm_eq_abs, abs_of_nonneg (ht0 ω)]; exact ht1 ω)
  apply (ha.add hb).congr
  filter_upwards [] with ω
  simp only [centeredOccurrence, occurrencePotential, interpolateSequence, walkPoint,
    map_add, map_smul, smul_eq_mul, Pi.add_apply, Pi.sub_apply]
  dsimp only [θ, Pi.sub_apply]
  ring

include hPF in
theorem exists_worldCut_vertices_finite (I : Run P p S) {d : Plane} {ρ : ℝ}
    (R : AdmissibleRoad P I.n I.plan.g.frame d ρ I.U)
    (T : Set Edge) (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize)
    (z : ℤ × ℤ) (t : ℝ) :
    ∃ V : Finset (ℤ × ℤ), ∀ᵐ ω ∂I.Q F,
      let W := World.road R T w r z ω
      W.1.1 ⌊cutParameter W t⌋ ∈ V ∧ W.1.1 (⌊cutParameter W t⌋ + 1) ∈ V := by
  let := I.U.sampleMeasurable
  obtain ⟨N, hN⟩ := exists_ae_cut_vertices_mem_box R t
  have hm := World.measurePreserving_translated_input (U := I.U) hPF T w r z
  refine ⟨(Calibration.vertexBox N).image (fun x => x + z), ?_⟩
  filter_upwards [hm.quasiMeasurePreserving.ae hN] with ω hω
  intro W
  have hc : cutParameter W t = cutParameter (R.rule (World.input T w r z ω)) t :=
    P1.cutParameter_translate _ _ _
  constructor
  · rw [hc]
    exact Finset.mem_image_of_mem (fun x => x + z) hω.1
  · rw [hc]
    exact Finset.mem_image_of_mem (fun x => x + z) hω.2

/-- Integrability in any comparison completion, while the road keeps its
original completion and private copy. -/
theorem integrable_worldCenteredCut (I : Run P p S) {d : Plane} {ρ : ℝ}
    (R : AdmissibleRoad P I.n I.plan.g.frame d ρ I.U)
    (T : Set Edge) (w v : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize)
    (z : ℤ × ℤ) (t : ℝ) :
    Integrable (centeredOccurrence hPF hp hMoment hμ I v (World.road R T w r z)
      (fun ω => cutParameter (World.road R T w r z ω) t)) (I.Q F) := by
  obtain ⟨V, hV⟩ := exists_worldCut_vertices_finite hPF I R T w r z t
  have hR := World.measurable_road R T w r z
  apply integrable_centeredOccurrence_finite hPF hp hMoment hμ I v _
    ((P1.measurable_road_rule_iff _).mp hR) _ ?_ V hV
  exact P1.measurable_cutParameter.comp (hR.prodMk measurable_const)

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
