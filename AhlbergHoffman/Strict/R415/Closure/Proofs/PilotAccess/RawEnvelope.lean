/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessWindow
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope.RawMoments
import Mathlib.Tactic

/-! # Raw window costs of the template roads

The raw window estimates of the access world, for the template world `o`. At a phase template a
complete raw period of a template road is the signed period of the
input road, so it is integrable with mean at most `β` (`templatePeriod_moments`). Tracking puts the
marked block in a translated MI box, where every forward subinterval has raw cost at least minus the
vertex deficit; so every window cost is at most the block cost plus four deficits
(`ae_template_window_bound`). Past the MI threshold of the plan the deficit has mean at most
`2 n^α + 2 μ_max` (`templateDeficit_moments`, MI at any exponent `q`). Summing over the near labels
gives `raw_cost_envelope`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope
  AhlbergHoffman.Strict.Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-! ### Complete periods -/

/-- A complete raw period of a template road. -/
def templatePeriod (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel) (k : ℤ) (ω : I.Ω) : ℝ :=
  let R := RealizedAccess.road I o ℓ ω
  P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o ω) R (cutParameter R k)
    (cutParameter R (k + 1))

theorem templatePeriod_withPhases_eq (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel) (k : ℤ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    (fun ω => templatePeriod I o ℓ k (withPhases I π ω)) =
      let r := RealizedAccess.copy I o ℓ
      let a := fixedPhase I r π
      let z := Gauges.nominalOrigin I r +
        Gauges.offsetVector I (I.periods (Gauges.copyOrientation I r)) a
      Integrator.LocalComparison.rawSignedPeriod I
        (Integrator.LocalComparison.inputRoad I (Gauges.copyOrientation I r))
        (Gauges.retained I (RealizedAccess.world o)) (RealizedAccess.world o)
        (Gauges.seedCopy I r z) z k := by
  let r := RealizedAccess.copy I o ℓ
  let a := fixedPhase I r π
  let z := Gauges.nominalOrigin I r +
    Gauges.offsetVector I (I.periods (Gauges.copyOrientation I r)) a
  change (fun ω => templatePeriod I o ℓ k (withPhases I π ω)) =
    Integrator.LocalComparison.rawSignedPeriod I
      (Integrator.LocalComparison.inputRoad I (Gauges.copyOrientation I r))
      (Gauges.retained I (RealizedAccess.world o)) (RealizedAccess.world o)
      (Gauges.seedCopy I r z) z k
  funext ω
  have hcw : r.1.1 = RealizedAccess.world o := by
    show (RealizedAccess.copy I o ℓ).1.1 = RealizedAccess.world o
    unfold RealizedAccess.copy
    split_ifs <;> rfl
  have hw : Gauges.inputWorld I (RealizedAccess.world o) r = RealizedAccess.world o := by
    have h := Integrator.LocalComparison.inputWorld_self I r
    rw [hcw] at h
    exact h
  have hr : RealizedAccess.road I o ℓ (withPhases I π ω) =
      World.road (Integrator.LocalComparison.inputRoad I (Gauges.copyOrientation I r))
        (Gauges.retained I (RealizedAccess.world o)) (RealizedAccess.world o)
        (Gauges.seedCopy I r z) z ω := by
    change Gauges.road I (RealizedAccess.world o) r (withPhases I π ω) = _
    rw [road_withPhases, Integrator.LocalComparison.roadAtPhase_eq_raw, hw]
  dsimp only [templatePeriod]
  rw [hr]
  change P2.rawOccurrenceCost I.f.h (World.environment (Gauges.retained I (RealizedAccess.world o))
    (RealizedAccess.world o) (withPhases I π ω)) _ _ _ = _
  rw [environment_withPhases, P2.rawOccurrenceCost_eq _ _ _
    (monotone_cutParameter _ (by exact_mod_cast (show k ≤ k + 1 by omega)))]
  rfl

/-- **Complete raw periods of the template roads are integrable with mean at most `β`.** -/
theorem templatePeriod_moments (hPF : IsIIDWeights P F) (I : Run P p S) (o : Fin 2)
    (ℓ : RoadLabel) (k : ℤ) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    Integrable (fun ω => templatePeriod I o ℓ k (withPhases I π ω)) (I.Q F) ∧
      ∫ ω, templatePeriod I o ℓ k (withPhases I π ω) ∂I.Q F ≤ I.β := by
  rw [templatePeriod_withPhases_eq]
  refine ⟨Integrator.LocalComparison.integrable_rawSignedPeriod hPF I _ _ _ _ _ _, ?_⟩
  rw [Integrator.LocalComparison.integral_rawSignedPeriod hPF]
  exact Integrator.LocalComparison.integral_inputRoad_signedPeriod_le I _

/-! ### Blocks, deficits and the window bound -/

/-- The phase origin of a template road at the template `π`. -/
def templatePhaseOrigin (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) : ℤ × ℤ :=
  let r := RealizedAccess.copy I o ℓ
  Gauges.nominalOrigin I r + Gauges.offsetVector I (I.periods (Gauges.copyOrientation I r))
    (fixedPhase I r π)

/-- The nominal point of the first marked period of the block. -/
def templateBlockOrigin (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (A : ℤ) : ℤ × ℤ :=
  templatePhaseOrigin I o ℓ π + A • I.periods (Gauges.copyOrientation I (RealizedAccess.copy I o ℓ))

/-- The raw cost of the marked block `[A, A + M + 1]`, as a sum of complete periods. -/
def templateBlock (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (A : ℤ) (M : ℕ) (ω : I.Ω) : ℝ :=
  ∑ k ∈ Finset.Icc A (A + M), templatePeriod I o ℓ k (withPhases I π ω)

/-- The vertex deficit of the translated MI box of the block. -/
def templateDeficit (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (A : ℤ) (M : ℕ) (ω : I.Ω) : ℝ :=
  allPairsLowerDeficit μ (Shape.shift (templateBlockOrigin I o ℓ π A)
    (Gauges.environment I (RealizedAccess.world o) ω)) (I.n : ℕ) 2 (4 * roadRadius I M + 1)

/-- The block cost plus four deficits. -/
def templateBound (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (A : ℤ) (M : ℕ) (ω : I.Ω) : ℝ :=
  templateBlock I o ℓ π A M ω + 4 * templateDeficit I o ℓ π A M ω

theorem templateBlock_eq (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (A : ℤ) (M : ℕ) (ω : I.Ω) :
    templateBlock I o ℓ π A M ω =
      let σ := withPhases I π ω
      let R := RealizedAccess.road I o ℓ σ
      P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o σ) R
        (cutParameter R A) (cutParameter R (A + M + 1 : ℤ)) := by
  let σ := withPhases I π ω
  let R := RealizedAccess.road I o ℓ σ
  change (∑ k ∈ Finset.Icc A (A + M), templatePeriod I o ℓ k σ) = _
  have he (k : ℤ) : templatePeriod I o ℓ k σ =
      P2.signedOccurrencePrimitive I.f.h (RealizedAccess.environment I o σ) R
          (cutParameter R (k + 1 : ℤ)) -
        P2.signedOccurrencePrimitive I.f.h (RealizedAccess.environment I o σ) R
          (cutParameter R k) := by
    simp only [templatePeriod, P2.rawOccurrenceCost, Int.cast_add, Int.cast_one, R]
  simp_rw [he]
  exact sum_Icc_telescope (fun k : ℤ =>
    P2.signedOccurrencePrimitive I.f.h (RealizedAccess.environment I o σ) R (cutParameter R k))
    (by omega)

/-- **One event controls every pair of occurrences whose levels lie in the marked block.** -/
theorem ae_template_window_bound (hPF : IsIIDWeights P F) (I : Run P p S) (o : Fin 2)
    (ℓ : RoadLabel) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (A : ℤ) (M : ℕ)
    (hn : roadRadius I M ≤ (I.n : ℝ)) :
    ∀ᵐ ω ∂I.Q F, ∀ u v,
      let σ := withPhases I π ω
      let R := RealizedAccess.road I o ℓ σ
      R.1.2 u ∈ Icc (A : ℝ) ((A + M : ℤ) : ℝ) →
      R.1.2 v ∈ Icc (A : ℝ) ((A + M : ℤ) : ℝ) →
      |P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o σ) R u v| ≤
        templateBound I o ℓ π A M ω := by
  let r := RealizedAccess.copy I o ℓ
  let a := fixedPhase I r π
  let o' := Gauges.copyOrientation I r
  filter_upwards [Recipes.Integrator.ae_roadAtPhase_tracking hPF I (RealizedAccess.world o) r a]
    with ω hω
  intro u v σ R hu hv
  have hr : R = Gauges.roadAtPhase I (RealizedAccess.world o) r a ω := road_withPhases I _ r π ω
  have htrack : ∀ t, ‖I.plan.g.frame ((1 / (I.n : ℝ)) •
      (walkPoint R t - toPlane (templatePhaseOrigin I o ℓ π)) -
        R.1.2 t • Integrator.LocalComparison.direction I o')‖ ≤ (I.plan.g.s : ℝ) / 1000 := by
    intro t
    rw [hr]
    simpa only [Integrator.LocalComparison.copyDirection_eq, templatePhaseOrigin, r, a, o']
      using hω t
  let Z := templateBlockOrigin I o ℓ π A
  let R' := P1.translateRoad R (-Z)
  have hbox : InRoadBox R' (cutParameter R' A) (cutParameter R' (A + M + 1 : ℤ))
      (I.n : ℕ) 2 (4 * roadRadius I M + 1) := by
    simpa only [R', Z, templateBlockOrigin, o', P1.cutParameter_translate] using
      translated_road_in_box I M o' R (templatePhaseOrigin I o ℓ π) A htrack hn
  have hC : 0 ≤ 4 * roadRadius I M + 1 := by have := roadRadius_pos I M; linarith
  have ht := raw_window_bound_of_box I.f
    (Shape.shift Z (Gauges.environment I (RealizedAccess.world o) ω)) R' A M (I.n : ℕ) 2
    (4 * roadRadius I M + 1) hC hbox hu hv
  change |P2.rawOccurrenceCost I.f.h _ (P1.translateRoad R (-Z)) u v| ≤ _ at ht
  dsimp only [R'] at ht
  simp only [rawOccurrenceCost_recenter, P1.cutParameter_translate] at ht
  have henv : RealizedAccess.environment I o σ = Gauges.environment I (RealizedAccess.world o) ω :=
    environment_withPhases I _ _ π ω
  have hq : templateBlock I o ℓ π A M ω = P2.rawOccurrenceCost I.f.h
      (Gauges.environment I (RealizedAccess.world o) ω) R (cutParameter R A)
      (cutParameter R (A + M + 1 : ℤ)) := by
    rw [templateBlock_eq]
    exact congrArg (fun e => P2.rawOccurrenceCost I.f.h e R (cutParameter R A)
      (cutParameter R (A + M + 1 : ℤ))) henv
  rw [← hq] at ht
  rw [henv]
  simpa only [templateBound, templateDeficit] using ht

/-- The bound is nonnegative on the same tracking event. -/
theorem ae_templateBound_nonneg (hPF : IsIIDWeights P F) (I : Run P p S) (o : Fin 2)
    (ℓ : RoadLabel) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (A : ℤ) (M : ℕ)
    (hn : roadRadius I M ≤ (I.n : ℝ)) : 0 ≤ᵐ[I.Q F] templateBound I o ℓ π A M := by
  filter_upwards [ae_template_window_bound hPF I o ℓ π A M hn] with ω hω
  let R := RealizedAccess.road I o ℓ (withPhases I π ω)
  have hc : R.1.2 (cutParameter R A) ∈ Icc (A : ℝ) ((A + M : ℤ) : ℝ) := by
    rw [P1.clock_cutParameter]
    exact ⟨le_rfl, by exact_mod_cast (show A ≤ A + M by omega)⟩
  change 0 ≤ templateBound I o ℓ π A M ω
  simpa only [P2.rawOccurrenceCost, sub_self, abs_zero] using hω _ _ hc hc

/-! ### Moments -/

theorem templateBlock_moments (hPF : IsIIDWeights P F) (I : Run P p S) (o : Fin 2)
    (ℓ : RoadLabel) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (A : ℤ) (M : ℕ) :
    Integrable (templateBlock I o ℓ π A M) (I.Q F) ∧
      ∫ ω, templateBlock I o ℓ π A M ω ∂I.Q F ≤ ((M : ℝ) + 1) * I.β := by
  have hi (k : ℤ) := (templatePeriod_moments hPF I o ℓ k π).1
  refine ⟨integrable_finsetSum _ (fun k _ => hi k), ?_⟩
  unfold templateBlock
  rw [integral_finsetSum _ (fun k _ => hi k)]
  calc _ ≤ ∑ _k ∈ Finset.Icc A (A + M), I.β :=
      Finset.sum_le_sum (fun k _ => (templatePeriod_moments hPF I o ℓ k π).2)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : (Finset.Icc A (A + M)).card = M + 1 := by rw [Int.card_Icc]; omega
      rw [hc, Nat.cast_add, Nat.cast_one]

theorem templateDeficit_moments (hPF : IsIIDWeights P F) {q : ℝ} (hMI : MIAllPairsLower P μ q)
    (I : Run P p S) (M : ℕ) {α : ℝ} (hα : chi q < α) (hα1 : α < 1)
    (hn : metricThreshold hMI I.plan M hα hα1 ≤ (I.n : ℕ)) (o : Fin 2) (ℓ : RoadLabel)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (A : ℤ) :
    Integrable (templateDeficit I o ℓ π A M) (I.Q F) ∧
      ∫ ω, templateDeficit I o ℓ π A M ω ∂I.Q F ≤ 2 * (I.n : ℝ) ^ α + 2 * muMax μ := by
  obtain ⟨hKi, hKm⟩ :=
    Classical.choose_spec (exists_metric_mean_threshold hMI I.plan M hα hα1) (I.n : ℕ) hn
  have hm := (Shape.measurePreserving_shift hPF (templateBlockOrigin I o ℓ π A)).comp
    (Recipes.Integrator.measurePreserving_environment hPF I (RealizedAccess.world o))
  refine ⟨hm.integrable_comp_of_integrable hKi, ?_⟩
  have he := integral_map hm.measurable.aemeasurable
    (f := fun env => allPairsLowerDeficit μ env (I.n : ℕ) 2 (4 * roadRadius I M + 1))
    (μ := I.Q F) (by rw [hm.map_eq]; exact hKi.aestronglyMeasurable)
  rw [hm.map_eq] at he
  exact he.symm.le.trans hKm

theorem templateBound_moments (hPF : IsIIDWeights P F) {q : ℝ} (hMI : MIAllPairsLower P μ q)
    (I : Run P p S) (M : ℕ) {α : ℝ} (hα : chi q < α) (hα1 : α < 1)
    (hn : metricThreshold hMI I.plan M hα hα1 ≤ (I.n : ℕ)) (o : Fin 2) (ℓ : RoadLabel)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (A : ℤ) :
    Integrable (templateBound I o ℓ π A M) (I.Q F) ∧
      ∫ ω, templateBound I o ℓ π A M ω ∂I.Q F ≤
        ((M : ℝ) + 1) * I.β + 8 * (I.n : ℝ) ^ α + 8 * muMax μ := by
  obtain ⟨hqi, hqm⟩ := templateBlock_moments hPF I o ℓ π A M
  obtain ⟨hKi, hKm⟩ := templateDeficit_moments hPF hMI I M hα hα1 hn o ℓ π A
  refine ⟨hqi.add (hKi.const_mul 4), ?_⟩
  unfold templateBound
  rw [integral_add hqi (hKi.const_mul 4), integral_const_mul]
  linarith only [hqm, hKm]

/-! ### The near labels -/

theorem card_nearLabels_le (R : ℕ) (c : ℤ × ℤ) : (nearLabels R c).card ≤ 2 * (2 * R + 1) := by
  unfold nearLabels
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  omega

/-- The constant of the raw cost estimate: the number of near labels times the per-label budget. -/
def rawConstant (D : AccessDesign) (μ : PlaneNorm) : ℝ :=
  ((2 * (2 * D.labelRadius + 1) : ℕ) : ℝ) *
    ((((windowSpan D.window : ℕ) : ℝ) + 1) + 8 + 8 * muMax μ)

theorem rawConstant_pos (D : AccessDesign) (μ : PlaneNorm) : 0 < rawConstant D μ := by
  unfold rawConstant
  have hmu := AllPairs.muMax_nonneg μ
  have hw : (0 : ℝ) ≤ ((windowSpan D.window : ℕ) : ℝ) := Nat.cast_nonneg _
  exact mul_pos (by positivity) (by linarith)

/-- **The raw window envelope of one run.** -/
theorem raw_cost_envelope_le (hPF : IsIIDWeights P F) {q : ℝ} (hq : 1 < q)
    (hMI : MIAllPairsLower P μ q) (D : AccessDesign) {α : ℝ} (hα : chi q < α) (hα1 : α < 1)
    (I : Run P p S) (hN1 : metricThreshold hMI I.plan (windowSpan D.window) hα hα1 ≤ (I.n : ℕ))
    (hN2 : roadRadius I (windowSpan D.window) ≤ (I.n : ℝ)) (o : Fin 2) (c : ℤ × ℤ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    ∫⁻ ω, (∑ ℓ ∈ nearLabels D.labelRadius c, ⨆ (u : ℝ) (t : ℝ)
      (_ : RealizedAccess.InWindow I o D.window ℓ c (withPhases I π ω) u ∧
        RealizedAccess.InWindow I o D.window ℓ c (withPhases I π ω) t),
      ENNReal.ofReal |P2.rawOccurrenceCost I.f.h
        (RealizedAccess.environment I o (withPhases I π ω))
        (RealizedAccess.road I o ℓ (withPhases I π ω)) u t|) ∂I.Q F ≤
      ENNReal.ofReal (rawConstant D μ * (I.β + ((I.n : ℕ) : ℝ) ^ α)) := by
  have hα0 : 0 < α := lt_trans (by unfold chi; exact div_pos (by norm_num) (by linarith)) hα
  have hmu := AllPairs.muMax_nonneg μ
  have hn1 : (1 : ℝ) ≤ ((I.n : ℕ) : ℝ) := by exact_mod_cast I.n.pos
  have hpow : 1 ≤ ((I.n : ℕ) : ℝ) ^ α := Real.one_le_rpow hn1 hα0.le
  have hβ := I.β_pos.le
  let A : RoadLabel → ℤ := fun ℓ => RealizedAccess.envelopeWindowStart I o D.window ℓ c π
  have hall : ∀ᵐ ω ∂I.Q F, ∀ ℓ ∈ nearLabels D.labelRadius c,
      (∀ u v,
        (RealizedAccess.road I o ℓ (withPhases I π ω)).1.2 u ∈
          Icc (A ℓ : ℝ) ((A ℓ + windowSpan D.window : ℤ) : ℝ) →
        (RealizedAccess.road I o ℓ (withPhases I π ω)).1.2 v ∈
          Icc (A ℓ : ℝ) ((A ℓ + windowSpan D.window : ℤ) : ℝ) →
        |P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o (withPhases I π ω))
          (RealizedAccess.road I o ℓ (withPhases I π ω)) u v| ≤
            templateBound I o ℓ π (A ℓ) (windowSpan D.window) ω) ∧
      0 ≤ templateBound I o ℓ π (A ℓ) (windowSpan D.window) ω := by
    rw [Filter.eventually_all_finset]
    intro ℓ _
    filter_upwards [ae_template_window_bound hPF I o ℓ π (A ℓ) (windowSpan D.window) hN2,
      ae_templateBound_nonneg hPF I o ℓ π (A ℓ) (windowSpan D.window) hN2] with ω h1 h2
    exact ⟨h1, h2⟩
  have hi : ∀ ℓ ∈ nearLabels D.labelRadius c,
      Integrable (templateBound I o ℓ π (A ℓ) (windowSpan D.window)) (I.Q F) :=
    fun ℓ _ => (templateBound_moments hPF hMI I (windowSpan D.window) hα hα1 hN1 o ℓ π (A ℓ)).1
  have hsumI : Integrable (fun ω => ∑ ℓ ∈ nearLabels D.labelRadius c,
      templateBound I o ℓ π (A ℓ) (windowSpan D.window) ω) (I.Q F) :=
    integrable_finsetSum _ hi
  have hsum0 : 0 ≤ᵐ[I.Q F] fun ω => ∑ ℓ ∈ nearLabels D.labelRadius c,
      templateBound I o ℓ π (A ℓ) (windowSpan D.window) ω := by
    filter_upwards [hall] with ω hω
    exact Finset.sum_nonneg fun ℓ hℓ => (hω ℓ hℓ).2
  have hx0 : 0 ≤ (((windowSpan D.window : ℕ) : ℝ) + 1) * I.β + 8 * ((I.n : ℕ) : ℝ) ^ α +
      8 * muMax μ := by positivity
  have hxK : (((windowSpan D.window : ℕ) : ℝ) + 1) * I.β + 8 * ((I.n : ℕ) : ℝ) ^ α +
      8 * muMax μ ≤ ((((windowSpan D.window : ℕ) : ℝ) + 1) + 8 + 8 * muMax μ) *
        (I.β + ((I.n : ℕ) : ℝ) ^ α) := by
    have hw : (0 : ℝ) ≤ ((windowSpan D.window : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hpow hmu, mul_nonneg hmu hβ]
  have hcard : ((nearLabels D.labelRadius c).card : ℝ) ≤ ((2 * (2 * D.labelRadius + 1) : ℕ) : ℝ) := by
    exact_mod_cast card_nearLabels_le D.labelRadius c
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (∑ ℓ ∈ nearLabels D.labelRadius c,
          templateBound I o ℓ π (A ℓ) (windowSpan D.window) ω) ∂I.Q F := by
        refine lintegral_mono_ae ?_
        filter_upwards [hall] with ω hω
        rw [ENNReal.ofReal_sum_of_nonneg fun ℓ hℓ => (hω ℓ hℓ).2]
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        refine iSup_le fun u => iSup_le fun t => iSup_le fun hut => ENNReal.ofReal_le_ofReal ?_
        exact (hω ℓ hℓ).1 u t (inWindow_marked' I o D.window ℓ c π ω hut.1)
          (inWindow_marked' I o D.window ℓ c π ω hut.2)
    _ = ENNReal.ofReal (∫ ω, ∑ ℓ ∈ nearLabels D.labelRadius c,
          templateBound I o ℓ π (A ℓ) (windowSpan D.window) ω ∂I.Q F) :=
        (ofReal_integral_eq_lintegral_ofReal hsumI hsum0).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_finsetSum _ hi]
        calc _ ≤ ∑ _ℓ ∈ nearLabels D.labelRadius c, ((((windowSpan D.window : ℕ) : ℝ) + 1) * I.β +
                8 * ((I.n : ℕ) : ℝ) ^ α + 8 * muMax μ) :=
              Finset.sum_le_sum fun ℓ _ =>
                (templateBound_moments hPF hMI I (windowSpan D.window) hα hα1 hN1 o ℓ π (A ℓ)).2
          _ = ((nearLabels D.labelRadius c).card : ℝ) * ((((windowSpan D.window : ℕ) : ℝ) + 1) *
                I.β + 8 * ((I.n : ℕ) : ℝ) ^ α + 8 * muMax μ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((2 * (2 * D.labelRadius + 1) : ℕ) : ℝ) *
                (((((windowSpan D.window : ℕ) : ℝ) + 1) + 8 + 8 * muMax μ) *
                  (I.β + ((I.n : ℕ) : ℝ) ^ α)) :=
              mul_le_mul hcard hxK hx0 (Nat.cast_nonneg _)
          _ = _ := by unfold rawConstant; ring

/-- **The window suprema of the absolute raw costs of the near labels** have mean at
most `C (β + n^α)`, past a threshold chosen from the plan. -/
theorem raw_cost_envelope (hPF : IsIIDWeights P F) {q : ℝ} (hq : 1 < q)
    (hMI : MIAllPairsLower P μ q) (D : AccessDesign) {α : ℝ} (hα : chi q < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : (f : FlatFace μ) → Plan f → ℝ → ℕ,
      ∀ (S' : Schedule μ) (I : Run P p S'), N I.f I.plan I.C ≤ (I.n : ℕ) →
        ∀ (o : Fin 2) (c : ℤ × ℤ) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)),
          ∫⁻ ω, (∑ ℓ ∈ nearLabels D.labelRadius c, ⨆ (u : ℝ) (t : ℝ)
            (_ : RealizedAccess.InWindow I o D.window ℓ c (withPhases I π ω) u ∧
              RealizedAccess.InWindow I o D.window ℓ c (withPhases I π ω) t),
            ENNReal.ofReal |P2.rawOccurrenceCost I.f.h
              (RealizedAccess.environment I o (withPhases I π ω))
              (RealizedAccess.road I o ℓ (withPhases I π ω)) u t|) ∂I.Q F ≤
            ENNReal.ofReal (C * (I.β + ((I.n : ℕ) : ℝ) ^ α)) :=
  ⟨rawConstant D μ, rawConstant_pos D μ,
    fun _ b _ => max (metricThreshold hMI b (windowSpan D.window) hα hα1)
      ⌈planRadius b (windowSpan D.window)⌉₊,
    fun _ I hN o c π => raw_cost_envelope_le hPF hq hMI D hα hα1 I ((le_max_left _ _).trans hN)
      (Nat.ceil_le.mp ((le_max_right _ _).trans hN)) o c π⟩

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
