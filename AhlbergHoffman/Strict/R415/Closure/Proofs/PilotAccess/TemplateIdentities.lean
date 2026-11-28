/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.GaugeIncrement
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon.CommonKernels
import Mathlib.Tactic

/-! # Template identities of the phased gauge

At a phase template the phased gauge of a label is the mesh average of
`E_π V_l + K_a(Y_a) − E_π Y_a`, with `Y_a = V_l − V_{ref_a}` and `K_a` the product kernel on the
window cells of mesh `a` and the phases (`phasedGauge_withPhases_eq`). The kernel
preserves the mean (`Access.integral_signedKernel`), so the template mean of the gauge is that of the
potential. It is an `L¹` contraction (`PilotCommon.integral_abs_signedKernel_le`), so
`E|K_a Y − E Y| ≤ 2 E|Y|`, and the `L¹` distance of the gauge to its mean is at most
`2/m Σ_a E|Y_a|` (`template_gauge_identities'`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access AhlbergHoffman.Strict.R415.Closure
  AhlbergHoffman.Strict.R415.Closure.Improvement
  AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **Template identities of the phased gauge.** At a phase template the phased gauge is integrable, has the potential's
mean, and is within `2/m Σ_a E|V_l − V_{ref_a}|` of that mean in `L¹`. -/
theorem template_gauge_identities' (I : Run P p S)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (l : I.Λ) :
    Integrable (fun ω => phasedGauge hPF hp hMoment hμ I l (withPhases I π ω)) (I.Q F) ∧
      ∫ ω, phasedGauge hPF hp hMoment hμ I l (withPhases I π ω) ∂I.Q F =
        ∫ ω, Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω) ∂I.Q F ∧
      ∫ ω, |phasedGauge hPF hp hMoment hμ I l (withPhases I π ω) -
          ∫ x, Gauges.potential hPF hp hMoment hμ I l (withPhases I π x) ∂I.Q F| ∂I.Q F ≤
        2 * (∑ a : Fin (I.plan.phaseSize : ℕ), ∫ ω,
            |Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω) -
              Gauges.potential hPF hp hMoment hμ I
                (phasedReference I (labelWorld l) a
                  (phasedRegistration I a l (withPhases I π ω) +
                    (4 * ((phasedRadius I : ℕ) : ℤ), 4 * ((phasedRadius I : ℕ) : ℤ)))
                  (withPhases I π ω))
                (withPhases I π ω)| ∂I.Q F) / ((I.plan.phaseSize : ℕ) : ℝ) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure (I.Q F)
  set m : ℝ := ((I.plan.phaseSize : ℕ) : ℝ) with hm
  have hm0 : 0 < m := by positivity
  obtain ⟨EV, hEV⟩ : ∃ EV : ℝ,
      EV = ∫ x, Gauges.potential hPF hp hMoment hμ I l (withPhases I π x) ∂I.Q F := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Fin (I.plan.phaseSize : ℕ) → I.Ω → ℝ, Y = fun a x =>
      Gauges.potential hPF hp hMoment hμ I l (withPhases I π x) -
        Gauges.potential hPF hp hMoment hμ I
          (refT I π ω₀ a (labelWorld l) (regT I π ω₀ a l + referenceOffset (phasedRadius I)))
          (withPhases I π x) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Fin (I.plan.phaseSize : ℕ) → Set I.Coord, W = fun a =>
      {i | Gauges.cell I (labelWorld l) a i ∈ Fields.square (phasedRadius I) (regT I π ω₀ a l)} ∪
        Fields.phaseCoordinates (I := I) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Fin (I.plan.phaseSize : ℕ) → I.Ω → ℝ,
      K = fun a => signedKernel (I.Q F) (W a) (Y a) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin (I.plan.phaseSize : ℕ) → ℝ, c = fun a => ∫ x, Y a x ∂I.Q F :=
    ⟨_, rfl⟩
  have hYi : ∀ a, Integrable (Y a) (I.Q F) := by
    intro a
    rw [hY]
    exact (integrable_potential_withPhases hPF hp hMoment hμ I π l).sub
      (integrable_potential_withPhases hPF hp hMoment hμ I π _)
  have hYm : ∀ a, Measurable (Y a) := by
    intro a
    rw [hY]
    exact ((Recipes.Integrator.measurable_potential hPF hp hMoment hμ I l).comp
      (measurable_withPhases I π)).sub
      ((Recipes.Integrator.measurable_potential hPF hp hMoment hμ I _).comp
        (measurable_withPhases I π))
  have hKi : ∀ a, Integrable (K a) (I.Q F) := by
    intro a
    rw [hK]
    exact integrable_signedKernel _ (W a) (hYi a)
  have hKint : ∀ a, ∫ x, K a x ∂I.Q F = c a := by
    intro a
    rw [hK, hc]
    exact integral_signedKernel _ (W a) (hYm a) (hYi a)
  have hKabs : ∀ a, ∫ x, |K a x| ∂I.Q F ≤ ∫ x, |Y a x| ∂I.Q F := by
    intro a
    rw [hK]
    exact PilotCommon.integral_abs_signedKernel_le I (W a) (hYi a)
  have hg : ∀ ω, phasedGauge hPF hp hMoment hμ I l (withPhases I π ω) =
      (∑ a, (EV + K a ω - c a)) / m := by
    intro ω
    rw [phasedGauge_withPhases_eq hPF hp hMoment hμ I π ω₀ l ω, hEV, hK, hc, hW, hY]
    rfl
  have hgf : (fun ω => phasedGauge hPF hp hMoment hμ I l (withPhases I π ω)) =
      fun ω => (∑ a, (EV + K a ω - c a)) / m := funext hg
  have hsi : ∀ a, Integrable (fun ω => EV + K a ω - c a) (I.Q F) := by
    intro a
    have h1 : Integrable (fun ω => EV + K a ω) (I.Q F) := (integrable_const EV).add (hKi a)
    exact h1.sub (integrable_const (c a))
  have hdi : ∀ a, Integrable (fun ω => K a ω - c a) (I.Q F) := fun a =>
    (hKi a).sub (integrable_const (c a))
  have hdev : ∀ ω, (∑ a, (EV + K a ω - c a)) / m - EV = (∑ a, (K a ω - c a)) / m := by
    intro ω
    have hsum : (∑ a : Fin (I.plan.phaseSize : ℕ), (EV + K a ω - c a)) =
        m * EV + ∑ a, (K a ω - c a) := by
      simp only [add_sub_assoc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hm]
    rw [hsum]
    field_simp
    ring
  -- the reference integrals in the statement's form
  have hYform : ∀ a, (∫ ω, |Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω) -
      Gauges.potential hPF hp hMoment hμ I
        (phasedReference I (labelWorld l) a
          (phasedRegistration I a l (withPhases I π ω) +
            (4 * ((phasedRadius I : ℕ) : ℤ), 4 * ((phasedRadius I : ℕ) : ℤ)))
          (withPhases I π ω))
        (withPhases I π ω)| ∂I.Q F) = ∫ ω, |Y a ω| ∂I.Q F := by
    intro a
    rw [hY]
    congr 1
  have hsumi : Integrable (fun ω => ∑ a, (EV + K a ω - c a)) (I.Q F) :=
    integrable_finsetSum _ fun a _ => hsi a
  have hdsumi : Integrable (fun ω => ∑ a, (K a ω - c a)) (I.Q F) :=
    integrable_finsetSum _ fun a _ => hdi a
  refine ⟨?_, ?_, ?_⟩
  · rw [hgf]
    exact hsumi.div_const m
  · rw [hgf, integral_div, integral_finsetSum _ fun a _ => hsi a, ← hEV]
    have hterm : ∀ a, ∫ ω, (EV + K a ω - c a) ∂I.Q F = EV := by
      intro a
      have h1 : Integrable (fun ω => EV + K a ω) (I.Q F) := (integrable_const EV).add (hKi a)
      rw [integral_sub h1 (integrable_const (c a)), integral_add (integrable_const EV) (hKi a),
        hKint a]
      simp
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    rw [hm]
    ring
  · rw [← hEV]
    have hpt : ∀ ω, |phasedGauge hPF hp hMoment hμ I l (withPhases I π ω) - EV| ≤
        (∑ a, |K a ω - c a|) / m := by
      intro ω
      rw [hg ω, hdev ω, abs_div, abs_of_pos hm0]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hm0.le
    have hai : ∀ a, Integrable (fun ω => |K a ω - c a|) (I.Q F) := fun a => (hdi a).abs
    have hlhs : Integrable (fun ω => |phasedGauge hPF hp hMoment hμ I l (withPhases I π ω) - EV|)
        (I.Q F) := by
      have h := (hsumi.div_const m).sub (integrable_const EV)
      rw [← hgf] at h
      exact h.abs
    have hrhs : Integrable (fun ω => (∑ a, |K a ω - c a|) / m) (I.Q F) :=
      (integrable_finsetSum _ fun a _ => hai a).div_const m
    have hpair : ∀ a, ∫ ω, |K a ω - c a| ∂I.Q F ≤ 2 * ∫ ω, |Y a ω| ∂I.Q F := by
      intro a
      have hcY : |c a| ≤ ∫ ω, |Y a ω| ∂I.Q F := by
        rw [hc]
        exact abs_integral_le_integral_abs
      calc ∫ ω, |K a ω - c a| ∂I.Q F ≤ ∫ ω, (|K a ω| + |c a|) ∂I.Q F :=
            integral_mono (hai a) ((hKi a).abs.add (integrable_const _)) fun ω => abs_sub _ _
        _ = (∫ ω, |K a ω| ∂I.Q F) + |c a| := by
            rw [integral_add (hKi a).abs (integrable_const _)]
            simp
        _ ≤ (∫ ω, |Y a ω| ∂I.Q F) + ∫ ω, |Y a ω| ∂I.Q F := add_le_add (hKabs a) hcY
        _ = 2 * ∫ ω, |Y a ω| ∂I.Q F := by ring
    calc ∫ ω, |phasedGauge hPF hp hMoment hμ I l (withPhases I π ω) - EV| ∂I.Q F
        ≤ ∫ ω, (∑ a, |K a ω - c a|) / m ∂I.Q F := integral_mono hlhs hrhs hpt
      _ = (∑ a, ∫ ω, |K a ω - c a| ∂I.Q F) / m := by
          rw [integral_div, integral_finsetSum _ fun a _ => hai a]
      _ ≤ (∑ a, 2 * ∫ ω, |Y a ω| ∂I.Q F) / m :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => hpair a) hm0.le
      _ = _ := by
          rw [← Finset.mul_sum]
          simp only [hYform]

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
