/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.ReferenceIncrement
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.TemplateIdentities
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.RewardLaws
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAudited.GaugeCovariance
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCuts.CutEventProbability
import Mathlib.Tactic

/-! # The centering of the marked gauges

The centering at fixed phases. The comparison roads have phase `0`, so the template
mean of the potential of a comparison label does not depend on the template
(`potential_comp_withPhases`). Under the completed coarse shift the potential of a label is that of
the shifted label minus the centered calibration increment (`PilotAudited.potential_label_ccs`, from
the measure preservation and the shifted environment of the completed lattice shift), whose mean is `0`; so all comparison labels have the same template mean `c₀`
(`comp_mean_eq`). A wall label is one crossing step from a comparison label (`potStep_cross`), so
its template mean is within the step budget of `c₀` (`label_mean_near`). The centering
`gaugeCentering` is, by the product structure of the phases, the mean over the phases of the template
means of the phased gauge of the mesh-`0` reference at `(0, 0)` (`merge_phaseSet`, Fubini); each is
the template mean of the reference's potential, within the budget of `c₀`
(`gaugeCentering_near`). The gauge at random phases is integrable by selecting on the reference
wall's phase (`integrable_phasedGauge_ref`, restated from `PilotOutput.CutGauge`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access AhlbergHoffman.Strict.R415.Closure
  AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope AhlbergHoffman.Strict.Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-! ### Integrability of the gauge at random phases (restated from `PilotOutput.CutGauge`) -/

theorem integrable_comp_fin' {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {m : ℕ}
    {ph : Ω → Fin m} (hph : Measurable ph) {f : Fin m → Ω → ℝ} (hf : ∀ b, Integrable (f b) ν) :
    Integrable (fun ω => f (ph ω) ω) ν := by
  have he : (fun ω => f (ph ω) ω) = fun ω => ∑ b : Fin m, Set.indicator {ω | ph ω = b} (f b) ω := by
    funext ω
    rw [Finset.sum_eq_single (ph ω)]
    · exact (Set.indicator_of_mem (show ω ∈ {ω | ph ω = ph ω} from rfl) _).symm
    · intro b _ hb
      exact Set.indicator_of_notMem (fun h => hb h.symm) _
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [he]
  exact integrable_finsetSum _ fun b _ => (hf b).indicator (hph (measurableSet_singleton b))

/-- The phased registration as a function of the label's phase. -/
def regOfPhase' (I : Run P p S) (a : Fin (I.plan.phaseSize : ℕ)) (l : I.Λ)
    (b : Fin (I.plan.phaseSize : ℕ)) : ℤ × ℤ :=
  let x := Gauges.meshPoint I (labelWorld l) (toPlane (Gauges.nominalOrigin I l.2.1 +
      Gauges.offsetVector I (I.periods (Gauges.copyOrientation I l.2.1)) b +
      l.2.2.1 • I.periods (Gauges.copyOrientation I l.2.1)))
  (⌈x.1 - 1/2⌉, ⌈x.2 - Gauges.phaseFraction I a - 1/2⌉)

/-- The phased reference label as a function of the reference wall's phase. -/
def refOfPhase' (I : Run P p S) (w : WorldKey) (a : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ)
    (b : Fin (I.plan.phaseSize : ℕ)) : I.Λ :=
  (w, Gauges.wallCopy I w (z.1 + Gauges.absoluteStartColumn I w),
    ⌈(z.2 : ℝ) + Gauges.phaseFraction I a -
      (Gauges.meshPoint I w (toPlane (Gauges.nominalOrigin I
        (Gauges.wallCopy I w (z.1 + Gauges.absoluteStartColumn I w)) +
        Gauges.offsetVector I (I.periods (Gauges.copyOrientation I
          (Gauges.wallCopy I w (z.1 + Gauges.absoluteStartColumn I w)))) b))).2 - 1/2⌉, 0)

section Gauged

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- One offset-mesh term of the phased gauge at a fixed mesh index. -/
def gaugeTerm' (I : Run P p S) (l : I.Λ) (a : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ)
    (ω : I.Ω) : ℝ :=
  Access.signedKernel (I.Q F) (Fields.phaseCoordinates (I := I))
      (Gauges.potential hPF hp hMoment hμ I l) ω +
    Access.signedKernel (I.Q F)
      ({i | Gauges.cell I (labelWorld l) a i ∈
          Fields.square (Closure.Improvement.phasedRadius I) z} ∪
        Fields.phaseCoordinates (I := I))
      (fun ω' => Gauges.potential hPF hp hMoment hμ I l ω' -
        Gauges.potential hPF hp hMoment hμ I (Closure.Improvement.phasedReference I
          (labelWorld l) a (z + (4 * (Closure.Improvement.phasedRadius I : ℤ),
            4 * (Closure.Improvement.phasedRadius I : ℤ))) ω') ω') ω -
    Access.signedKernel (I.Q F) (Fields.phaseCoordinates (I := I))
      (fun ω' => Gauges.potential hPF hp hMoment hμ I l ω' -
        Gauges.potential hPF hp hMoment hμ I (Closure.Improvement.phasedReference I
          (labelWorld l) a (z + (4 * (Closure.Improvement.phasedRadius I : ℤ),
            4 * (Closure.Improvement.phasedRadius I : ℤ))) ω') ω') ω

theorem integrable_gaugeTerm' (I : Run P p S) (l : I.Λ) (a : Fin (I.plan.phaseSize : ℕ))
    (z : ℤ × ℤ) : Integrable (gaugeTerm' hPF hp hMoment hμ I l a z) (I.Q F) := by
  have hV := Recipes.Integrator.integrable_potential hPF hp hMoment hμ I
  have hK (A : Set I.Coord) {f : I.Ω → ℝ} (hf : Integrable f (I.Q F)) :
      Integrable (Access.signedKernel (I.Q F) A f) (I.Q F) :=
    Access.integrable_signedKernel (World.coordinateLaw I.U I.periods I.plan.phaseSize F) A hf
  have hRef : Integrable (fun ω' => Gauges.potential hPF hp hMoment hμ I
      (Closure.Improvement.phasedReference I (labelWorld l) a
        (z + (4 * (Closure.Improvement.phasedRadius I : ℤ),
          4 * (Closure.Improvement.phasedRadius I : ℤ))) ω') ω') (I.Q F) :=
    integrable_comp_fin' (Gauges.measurable_phase I _)
      (f := fun b ω' => Gauges.potential hPF hp hMoment hμ I
        (refOfPhase' I (labelWorld l) a (z + (4 * (Closure.Improvement.phasedRadius I : ℤ),
          4 * (Closure.Improvement.phasedRadius I : ℤ))) b) ω') fun b => hV _
  exact ((hK _ (hV l)).add (hK _ ((hV l).sub hRef))).sub (hK _ ((hV l).sub hRef))

/-- **Every phased gauge is integrable.** -/
theorem integrable_phasedGauge' (I : Run P p S) (l : I.Λ) :
    Integrable (Closure.Improvement.phasedGauge hPF hp hMoment hμ I l) (I.Q F) := by
  have h : Integrable (fun ω => (∑ a : Fin (I.plan.phaseSize : ℕ),
      gaugeTerm' hPF hp hMoment hμ I l a (regOfPhase' I a l (Gauges.phase I l.2.1 ω)) ω) /
        (I.plan.phaseSize : ℝ)) (I.Q F) :=
    (integrable_finsetSum _ fun a _ => integrable_comp_fin' (Gauges.measurable_phase I l.2.1)
      fun b => integrable_gaugeTerm' hPF hp hMoment hμ I l a (regOfPhase' I a l b)).div_const _
  exact h

/-- The gauge of the mesh-`0` reference at `(0, 0)` at random phases is integrable. -/
theorem integrable_phasedGauge_ref (I : Run P p S) (o : Fin 2) :
    Integrable (fun ω => Closure.Improvement.phasedGauge hPF hp hMoment hμ I
      (Closure.Improvement.phasedReference I (RealizedAccess.world o) ⟨0, I.plan.phaseSize.pos⟩
        (0, 0) ω) ω) (I.Q F) :=
  integrable_comp_fin' (Gauges.measurable_phase I _)
    (f := fun b ω => Closure.Improvement.phasedGauge hPF hp hMoment hμ I
      (refOfPhase' I (RealizedAccess.world o) ⟨0, I.plan.phaseSize.pos⟩ (0, 0) b) ω)
    fun _ => integrable_phasedGauge' hPF hp hMoment hμ I _

/-! ### Comparison labels -/

/-- The potential of a comparison label at a template does not depend on the template. -/
theorem potential_comp_withPhases (I : Run P p S) (o : Fin 2) (i k : ℤ)
    (π π' : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) :
    Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ⟨0, i⟩ k) (withPhases I π ω) =
      Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ⟨0, i⟩ k) (withPhases I π' ω) := by
  have hfix : ∀ π'' : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ),
      fixedPhase I (RealizedAccess.copy I o ⟨0, i⟩) π'' = ⟨0, I.plan.phaseSize.pos⟩ := by
    intro π''
    have hk : (RealizedAccess.copy I o ⟨0, i⟩).1.2.2 ≠ RoadKind.wall := by
      rw [PilotAudited.copy_fst I o ⟨0, i⟩]
      show (if (0 : Fin 2) = 1 then RoadKind.wall else RoadKind.comparison) ≠ RoadKind.wall
      decide
    unfold fixedPhase
    exact ite_eq_right hk
  have hroad : ∀ π'' : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ),
      RealizedAccess.road I o ⟨0, i⟩ (withPhases I π'' ω) =
        Gauges.roadAtPhase I (RealizedAccess.world o) (RealizedAccess.copy I o ⟨0, i⟩)
          ⟨0, I.plan.phaseSize.pos⟩ ω := by
    intro π''
    rw [← hfix π'']
    exact road_withPhases I _ _ π'' ω
  have henv : ∀ π'' : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ),
      RealizedAccess.environment I o (withPhases I π'' ω) =
        Gauges.environment I (RealizedAccess.world o) ω :=
    fun π'' => environment_withPhases I _ _ π'' ω
  rw [potential_label_eq, potential_label_eq]
  simp only [tPot, hroad, henv]

variable (I : Run P p S)

/-- The common template mean of the comparison labels. -/
def compMean (o : Fin 2) : ℝ :=
  ∫ ω, Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ⟨0, 0⟩ 0)
    (withPhases I (fun _ => ⟨0, I.plan.phaseSize.pos⟩) ω) ∂I.Q F

theorem comp_mean_template (o : Fin 2) (i k : ℤ)
    (π π' : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    ∫ ω, Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ⟨0, i⟩ k)
        (withPhases I π ω) ∂I.Q F =
      ∫ ω, Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ⟨0, i⟩ k)
        (withPhases I π' ω) ∂I.Q F := by
  congr 1
  funext ω
  exact potential_comp_withPhases hPF hp hMoment hμ I o i k π π' ω

/-- **Every comparison label has the template mean `c₀`.** -/
theorem comp_mean_eq (o : Fin 2)
    (h076 : ∀ d : Site, MeasurePreserving
      (completedLatticeShift I (RealizedAccess.world o) (siteDisplacement I d)) (I.Q F) (I.Q F))
    (h077 : ∀ (d : Site) (ω : I.Ω), Gauges.environment I (RealizedAccess.world o)
      (completedLatticeShift I (RealizedAccess.world o) (siteDisplacement I d) ω) =
      Gauges.environment I (RealizedAccess.world o) ω ∘ Bridge.edgeShift (siteDisplacement I d))
    (i k : ℤ) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    ∫ ω, Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ⟨0, i⟩ k)
        (withPhases I π ω) ∂I.Q F = compMean hPF hp hMoment hμ I o := by
  set d : Site := siteOfInt fun t => if t = o then k else i with hd
  set rd := RealizedAccess.relativeSite o d with hrd
  set w := RealizedAccess.world o with hw
  have hto : Gauges.transverse o ≠ o := by fin_cases o <;> decide
  have hdo : siteCoord d o = k := by
    rw [hd, siteCoord_siteOfInt]
    exact ite_eq_left rfl
  have hdt : siteCoord d (Gauges.transverse o) = i := by
    rw [hd, siteCoord_siteOfInt]
    exact ite_eq_right hto
  have hshift : shiftLabel (⟨0, 0⟩ : RoadLabel) rd = ⟨0, i⟩ := by
    simp only [shiftLabel, hrd, PilotAudited.siteVec_relativeSite, ite_true, zero_add, hdt]
  have hm0 : (0 : ℤ) + siteCoord rd (⟨0, 0⟩ : RoadLabel).family = k := by
    simp only [hrd, PilotAudited.siteCoord_relativeSite, ite_true, zero_add, hdo]
  -- the shift relation of the potentials, at the template
  have hgood : ∀ᵐ ω ∂I.Q F, PilotAudited.CcsGood hPF hp hMoment hμ I o d (withPhases I π ω) := by
    filter_upwards [PilotAudited.ae_ccsGood hPF hp hMoment hμ I o d] with ω hω
    exact PilotAudited.ccsGood_phaseFree hPF hp hMoment hμ I o d ω _
      (fun j hj => (withPhases_of_not_mem I π ω hj).symm) hω
  have hrel : ∀ᵐ ω ∂I.Q F, Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ⟨0, i⟩ k)
      (withPhases I π ω) = Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ⟨0, 0⟩ 0)
        (withPhases I (shiftTemplate I d π) (completedCoarseShift I w d ω)) +
      PilotReplacement.calIncrement hPF hp hMoment hμ I w (siteDisplacement I d)
        (withPhases I π ω) := by
    filter_upwards [hgood] with ω hω
    have h := PilotAudited.potential_label_ccs hPF hp hMoment hμ I o d (h077 d) (withPhases I π ω)
      hω ⟨0, 0⟩ 0
    rw [hshift, hm0, completedCoarseShift_withPhases] at h
    linarith
  have hcal : ∀ ω, PilotReplacement.calIncrement hPF hp hMoment hμ I w (siteDisplacement I d)
      (withPhases I π ω) =
      PilotReplacement.calIncrement hPF hp hMoment hμ I w (siteDisplacement I d) ω := by
    intro ω
    unfold PilotReplacement.calIncrement
    rw [show Gauges.environment I w (withPhases I π ω) = Gauges.environment I w ω from
      environment_withPhases I _ _ π ω]
  have hmp : MeasurePreserving (PilotAudited.ccsEquiv I w d) (I.Q F) (I.Q F) :=
    PilotAudited.measurePreserving_completedCoarseShift I w d (h076 d)
  have hA := integrable_potential_withPhases hPF hp hMoment hμ I (shiftTemplate I d π)
    (RealizedAccess.label I o ⟨0, 0⟩ 0)
  have hAc : Integrable (fun ω => Gauges.potential hPF hp hMoment hμ I
      (RealizedAccess.label I o ⟨0, 0⟩ 0)
      (withPhases I (shiftTemplate I d π) (completedCoarseShift I w d ω))) (I.Q F) :=
    hmp.integrable_comp_of_integrable hA
  have hB : Integrable (fun ω => PilotReplacement.calIncrement hPF hp hMoment hμ I w
      (siteDisplacement I d) (withPhases I π ω)) (I.Q F) := by
    simp only [hcal]
    exact PilotReplacement.integrable_calIncrement hPF hp hMoment hμ I w _
  rw [integral_congr_ae hrel, integral_add hAc hB]
  have h1 : ∫ ω, Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ⟨0, 0⟩ 0)
      (withPhases I (shiftTemplate I d π) (completedCoarseShift I w d ω)) ∂I.Q F =
      ∫ ω, Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ⟨0, 0⟩ 0)
        (withPhases I (shiftTemplate I d π) ω) ∂I.Q F :=
    hmp.integral_comp' (fun ξ => Gauges.potential hPF hp hMoment hμ I
      (RealizedAccess.label I o ⟨0, 0⟩ 0) (withPhases I (shiftTemplate I d π) ξ))
  have h2 : ∫ ω, PilotReplacement.calIncrement hPF hp hMoment hμ I w (siteDisplacement I d)
      (withPhases I π ω) ∂I.Q F = 0 := by
    simp only [hcal]
    exact PilotReplacement.integral_calIncrement hPF hp hMoment hμ I w _
  rw [h1, h2, add_zero, compMean]
  exact comp_mean_template hPF hp hMoment hμ I o 0 0 _ _

/-! ### Wall labels and the centering -/

section Walls

variable {q : ℝ} (hMI : MIAllPairsLower P μ q)
  (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) {α : ℝ} (hα : chi q < α)
  (hα1 : α < 1) (hn1 : metricThreshold hMI I.plan 10 hα hα1 ≤ (I.n : ℕ))
  (hn2 : roadRadius I 10 ≤ (I.n : ℝ))

include hMI hdiv hn1 hn2 in
/-- **Every label's template mean is within one step of `c₀`**: exact for comparison labels, one
crossing step for walls. -/
theorem label_mean_near (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (o : Fin 2)
    (h076 : ∀ d : Site, MeasurePreserving
      (completedLatticeShift I (RealizedAccess.world o) (siteDisplacement I d)) (I.Q F) (I.Q F))
    (h077 : ∀ (d : Site) (ω : I.Ω), Gauges.environment I (RealizedAccess.world o)
      (completedLatticeShift I (RealizedAccess.world o) (siteDisplacement I d) ω) =
      Gauges.environment I (RealizedAccess.world o) ω ∘ Bridge.edgeShift (siteDisplacement I d))
    (ℓ : RoadLabel) (k : ℤ) :
    |(∫ ω, Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ℓ k)
        (withPhases I π ω) ∂I.Q F) - compMean hPF hp hMoment hμ I o| ≤ potStepK I α := by
  rcases ℓ with ⟨fam, j⟩
  have hfam : fam = 0 ∨ fam = 1 := by fin_cases fam <;> simp
  rcases hfam with rfl | rfl
  · rw [comp_mean_eq hPF hp hMoment hμ I o h076 h077 j k π, sub_self, abs_zero]
    exact potStepK_nonneg I α
  · obtain ⟨-, hle⟩ := potStep_cross hPF hp hMoment hμ I π hMI hdiv hα hα1 hn1 hn2 o k j
    have hsub := integral_sub (integrable_potential_withPhases hPF hp hMoment hμ I π
        (RealizedAccess.label I o ⟨1, j⟩ k))
      (integrable_potential_withPhases hPF hp hMoment hμ I π (RealizedAccess.label I o ⟨0, k⟩ j))
    rw [← comp_mean_eq hPF hp hMoment hμ I o h076 h077 k j π, ← hsub]
    calc _ ≤ _ := abs_integral_le_integral_abs
      _ ≤ ((1 : ℕ) : ℝ) * potStepK I α := hle
      _ = potStepK I α := by rw [Nat.cast_one, one_mul]

end Walls

/-- **Removing the phase conditioning for means**: if the template mean of an integrable function
is within `B` of `c` at every template, so is its mean. -/
theorem abs_integral_sub_le_of_withPhases {g : I.Ω → ℝ} (hg : Integrable g (I.Q F)) {c B : ℝ}
    (hB : ∀ π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ),
      |(∫ ω, g (withPhases I π ω) ∂I.Q F) - c| ≤ B) :
    |(∫ ω, g ω ∂I.Q F) - c| ≤ B := by
  have hmp : MeasurePreserving (fun q : I.Ω × I.Ω => merge (phaseSet I) q.1 q.2)
      ((I.Q F).prod (I.Q F)) (I.Q F) :=
    measurePreserving_merge (World.coordinateLaw (U := I.U) (d := I.periods)
      (m := I.plan.phaseSize) F) (phaseSet I)
  have hmap : ∫ ω, g ω ∂I.Q F =
      ∫ q, g (merge (phaseSet I) q.1 q.2) ∂((I.Q F).prod (I.Q F)) := by
    have h := integral_map (μ := (I.Q F).prod (I.Q F)) (f := g) hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hg.aestronglyMeasurable)
    rwa [hmp.map_eq] at h
  have hint : Integrable (fun q : I.Ω × I.Ω => g (merge (phaseSet I) q.1 q.2))
      ((I.Q F).prod (I.Q F)) := hmp.integrable_comp_of_integrable hg
  have hin : Integrable (fun ω' => ∫ ω, g (merge (phaseSet I) ω' ω) ∂I.Q F) (I.Q F) :=
    hint.integral_prod_left
  have hc : ∫ _ω' : I.Ω, c ∂I.Q F = c := by simp
  rw [hmap, integral_prod _ hint]
  show |(∫ ω', ∫ ω, g (merge (phaseSet I) ω' ω) ∂I.Q F ∂I.Q F) - c| ≤ B
  calc |(∫ ω', ∫ ω, g (merge (phaseSet I) ω' ω) ∂I.Q F ∂I.Q F) - c|
      = |∫ ω', ((∫ ω, g (merge (phaseSet I) ω' ω) ∂I.Q F) - c) ∂I.Q F| := by
        rw [integral_sub hin (integrable_const c), hc]
    _ ≤ ∫ ω', |(∫ ω, g (merge (phaseSet I) ω' ω) ∂I.Q F) - c| ∂I.Q F :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ω', B ∂I.Q F := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const B)
          (ae_of_all _ fun ω' => ?_)
        simp only [PilotCuts.merge_phaseSet]
        exact hB _
    _ = B := by simp

section Centering

variable {q : ℝ} (hMI : MIAllPairsLower P μ q)
  (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) {α : ℝ} (hα : chi q < α)
  (hα1 : α < 1) (hn1 : metricThreshold hMI I.plan 10 hα hα1 ≤ (I.n : ℕ))
  (hn2 : roadRadius I 10 ≤ (I.n : ℝ))

include hMI hdiv hn1 hn2 in
/-- **The centering is within one step of `c₀`.** -/
theorem gaugeCentering_near (o : Fin 2)
    (h076 : ∀ d : Site, MeasurePreserving
      (completedLatticeShift I (RealizedAccess.world o) (siteDisplacement I d)) (I.Q F) (I.Q F))
    (h077 : ∀ (d : Site) (ω : I.Ω), Gauges.environment I (RealizedAccess.world o)
      (completedLatticeShift I (RealizedAccess.world o) (siteDisplacement I d) ω) =
      Gauges.environment I (RealizedAccess.world o) ω ∘ Bridge.edgeShift (siteDisplacement I d)) :
    |RealizedAccess.gaugeCentering hPF hp hMoment hμ I o - compMean hPF hp hMoment hμ I o| ≤
      potStepK I α := by
  unfold RealizedAccess.gaugeCentering
  refine abs_integral_sub_le_of_withPhases I (integrable_phasedGauge_ref hPF hp hMoment hμ I o)
    fun π => ?_
  have hL : ∀ ω, Closure.Improvement.phasedReference I (RealizedAccess.world o)
      ⟨0, I.plan.phaseSize.pos⟩ (0, 0) (withPhases I π ω) = RealizedAccess.label I o ⟨1, 0⟩
        ⌈((0 : ℤ) : ℝ) + Gauges.phaseFraction I ⟨0, I.plan.phaseSize.pos⟩ -
          PilotCorridors.wallFraction I o π 0 - 1 / 2⌉ :=
    fun ω => phasedReference_template I π hdiv o _ (0, 0) ω
  simp only [hL]
  rw [(template_gauge_identities' hPF hp hMoment hμ I π _).2.1]
  exact label_mean_near hPF hp hMoment hμ I hMI hdiv hα hα1 hn1 hn2 π o h076 h077 ⟨1, 0⟩ _

end Centering

end Gauged

section Packaged

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **O012c3 (helper).** The template means of the marked potentials are within `C (β + n^α)` of
the centering, past a threshold chosen from the plan, uniformly in the template, label and mark,
given the measure preservation and the environment covariance of the completed lattice shifts. -/
theorem template_centering_mean' {q : ℝ} (hq : 1 < q) (hMI : MIAllPairsLower P μ q) (H : ℕ)
    {α : ℝ} (hα : chi q < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : (f : FlatFace μ) → Plan f → ℝ → ℕ,
      ∀ (S' : Schedule μ) (I : Run P p S'), I.plan.H = H →
        PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) → N I.f I.plan I.C ≤ (I.n : ℕ) →
        (∀ (w : WorldKey) (z : ℤ × ℤ),
          MeasurePreserving (completedLatticeShift I w z) (I.Q F) (I.Q F)) →
        (∀ (w : WorldKey) (z : ℤ × ℤ) (ω : I.Ω), Gauges.environment I w
          (completedLatticeShift I w z ω) = Gauges.environment I w ω ∘ Bridge.edgeShift z) →
        ∀ (o : Fin 2) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ℓ : RoadLabel)
          (k : ℤ),
          |(∫ ω, Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ℓ k)
              (withPhases I π ω) ∂I.Q F) - RealizedAccess.gaugeCentering hPF hp hMoment hμ I o| ≤
            C * (I.β + ((I.n : ℕ) : ℝ) ^ α) := by
  have hα0 : 0 < α := lt_trans (by unfold chi; exact div_pos (by norm_num) (by linarith)) hα
  have hmu := AllPairs.muMax_nonneg μ
  refine ⟨4 * (30 + 8 * muMax μ), by positivity,
    fun _ b _ => max (metricThreshold hMI b 10 hα hα1) ⌈planRadius b 10⌉₊, ?_⟩
  intro S' I _ hdiv hN h076 h077 o π ℓ k
  have hn1 := (le_max_left _ _).trans hN
  have hn2 := Nat.ceil_le.mp ((le_max_right _ _).trans hN)
  have h1 := label_mean_near hPF hp hMoment hμ I hMI hdiv hα hα1 hn1 hn2 π o
    (fun d => h076 _ _) (fun d ω => h077 _ _ ω) ℓ k
  have h2 := gaugeCentering_near hPF hp hMoment hμ I hMI hdiv hα hα1 hn1 hn2 o
    (fun d => h076 _ _) (fun d ω => h077 _ _ ω)
  have htri := abs_sub_le (∫ ω, Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ℓ k)
      (withPhases I π ω) ∂I.Q F) (compMean hPF hp hMoment hμ I o)
    (RealizedAccess.gaugeCentering hPF hp hMoment hμ I o)
  rw [abs_sub_comm (compMean hPF hp hMoment hμ I o)] at htri
  have hn1' : (1 : ℝ) ≤ ((I.n : ℕ) : ℝ) := by exact_mod_cast I.n.pos
  have hpow : 1 ≤ ((I.n : ℕ) : ℝ) ^ α := Real.one_le_rpow hn1' hα0.le
  have hβ := I.β_pos.le
  refine htri.trans ((add_le_add h1 h2).trans ?_)
  unfold potStepK
  nlinarith [mul_le_mul_of_nonneg_left hpow hmu, mul_nonneg hmu hβ]

end Packaged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
