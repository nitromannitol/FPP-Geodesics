/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts.References
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.FixedComparison
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.ComparisonEnvelopes
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.CutPotentials
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope.FixedPeriods
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

/-! # The fixed-phase local comparison at the phased registration

The adapter of the fixed-phase comparison
`LocalComparison.exists_fixedPhaseComparison` (an old-registration neighbour pair, error
`comparisonEnvelope`, mean `≤ 51 β`) to labels that are neighbours for the PHASED registration at a
fixed phase pattern `π`.

* Shifting a label's mark by `j` moves its nominal point by `j` periods of its copy, so its old
  registration moves by `j` along one mesh axis; the phased nominal point moves by `φ ∈ [0, 1)`
  along the same axis, so the phased registration is the old registration of the label with its mark
  shifted by `c ∈ {0, 1}` (`phasedRegistration_eq_shiftMark`).
* Hence `l → l(+c) → l'(+c') → l'` is a path of old-registration neighbours (the middle step is the
  phased neighbour relation), three fixed-phase comparisons with means `≤ 51 β` each, all measurable
  within `H + 1` cells of the phased registration; `3 · 51 β ≤ 2 · Cnet · β` since `Cnet ≥ 100`.
* At fixed phases the potentials are the fixed-phase potentials, integrable through the a.s. vertex
  box of the fixed-phase road (`LocalComparison.integrable_centeredOccurrence_finite`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts

open Integrator Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Mark shifts -/

/-- The label with its mark shifted by `j`. -/
def shiftMark (I : Run P p S) (l : I.Λ) (j : ℤ) : I.Λ := (l.1, l.2.1, l.2.2.1 + j, l.2.2.2)

theorem nominalPoint_shiftMark (I : Run P p S) (l : I.Λ) (j : ℤ) :
    Gauges.nominalPoint I (shiftMark I l j) = Gauges.nominalPoint I l +
      toPlane (j • I.periods (Gauges.copyOrientation I l.2.1)) := by
  change toPlane (Gauges.nominalOrigin I l.2.1 +
      (l.2.2.1 + j) • I.periods (Gauges.copyOrientation I l.2.1)) =
    toPlane (Gauges.nominalOrigin I l.2.1 + l.2.2.1 • I.periods (Gauges.copyOrientation I l.2.1)) +
      toPlane (j • I.periods (Gauges.copyOrientation I l.2.1))
  rw [add_zsmul, ← add_assoc, R418.toPlane_add]

theorem fin_two_eq_or (o' o : Fin 2) : o' = o ∨ o' = Gauges.transverse o := by
  fin_cases o' <;> fin_cases o <;> decide

/-- The phased registration is the old registration of the label with its mark shifted by `0` or
`1`, and that label is an old-registration neighbour. -/
theorem phasedRegistration_eq_shiftMark (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (a : Fin (I.plan.phaseSize : ℕ))
    (l : I.Λ) (ω : I.Ω) :
    ∃ c : ℤ, Closure.Improvement.phasedRegistration I a l ω =
        Gauges.registration I a (shiftMark I l c) ∧
      |(Gauges.registration I a l).1 - (Gauges.registration I a (shiftMark I l c)).1| +
        |(Gauges.registration I a l).2 - (Gauges.registration I a (shiftMark I l c)).2| ≤ 1 := by
  set w := labelWorld l
  set o' := Gauges.copyOrientation I l.2.1
  set φ := Gauges.phaseFraction I (Gauges.phase I l.2.1 ω)
  have hφ := Gauges.phaseFraction_mem_Ico I (Gauges.phase I l.2.1 ω)
  set X := Gauges.meshPoint I w (Gauges.nominalPoint I l)
  have hpt : Closure.Improvement.phasedNominalPoint I l ω = Gauges.nominalPoint I l +
      φ • toPlane (I.periods o') := by
    unfold Closure.Improvement.phasedNominalPoint Gauges.nominalPoint Gauges.displacement
    rw [show Gauges.nominalOrigin I l.2.1 +
          Gauges.offsetVector I (I.periods (Gauges.copyOrientation I l.2.1))
            (Gauges.phase I l.2.1 ω) + l.2.2.1 • I.periods (Gauges.copyOrientation I l.2.1) =
        (Gauges.nominalOrigin I l.2.1 + l.2.2.1 • I.periods (Gauges.copyOrientation I l.2.1)) +
          Gauges.offsetVector I (I.periods (Gauges.copyOrientation I l.2.1))
            (Gauges.phase I l.2.1 ω) by abel,
      R418.toPlane_add, Recipes.Integrator.LocalComparison.offsetVector_toPlane I hdiv]
  have hframe : abFrame I.plan.g ((1 / (I.n : ℝ)) • (φ • toPlane (I.periods o'))) =
      φ • (Pi.single o' (1 : ℝ) : Fin 2 → ℝ) := by
    rw [smul_comm, map_smul, abFrame_period]
  have e : (1 / (I.n : ℝ)) • (Gauges.nominalPoint I l + φ • toPlane (I.periods o') -
      toPlane (Gauges.origin w)) =
      (1 / (I.n : ℝ)) • (Gauges.nominalPoint I l - toPlane (Gauges.origin w)) +
        (1 / (I.n : ℝ)) • (φ • toPlane (I.periods o')) := by
    rw [← smul_add]
    congr 1
    abel
  have hphm : Gauges.meshPoint I w (Closure.Improvement.phasedNominalPoint I l ω) =
      (X.1 + φ * (Pi.single o' (1 : ℝ) : Fin 2 → ℝ) (Gauges.orientation w),
        X.2 + φ * (Pi.single o' (1 : ℝ) : Fin 2 → ℝ) (Gauges.transverse (Gauges.orientation w))) := by
    rw [hpt]
    simp only [X, Gauges.meshPoint, e, map_add, hframe, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hshm (j : ℤ) : Gauges.meshPoint I w (Gauges.nominalPoint I (shiftMark I l j)) =
      (X.1 + (j : ℝ) * (Pi.single o' (1 : ℝ) : Fin 2 → ℝ) (Gauges.orientation w),
        X.2 + (j : ℝ) * (Pi.single o' (1 : ℝ) : Fin 2 → ℝ)
          (Gauges.transverse (Gauges.orientation w))) := by
    rw [nominalPoint_shiftMark, meshPoint_add_period]
  have hreg (j : ℤ) : Gauges.registration I a (shiftMark I l j) =
      (⌈X.1 + (j : ℝ) * (Pi.single o' (1 : ℝ) : Fin 2 → ℝ) (Gauges.orientation w) - 1/2⌉,
        ⌈X.2 + (j : ℝ) * (Pi.single o' (1 : ℝ) : Fin 2 → ℝ)
          (Gauges.transverse (Gauges.orientation w)) - Gauges.phaseFraction I a - 1/2⌉) := by
    change (⌈(Gauges.meshPoint I w (Gauges.nominalPoint I (shiftMark I l j))).1 - 1/2⌉,
      ⌈(Gauges.meshPoint I w (Gauges.nominalPoint I (shiftMark I l j))).2 -
        Gauges.phaseFraction I a - 1/2⌉) = _
    rw [hshm]
  have hreg0 : Gauges.registration I a l = Gauges.registration I a (shiftMark I l 0) := by
    rw [hreg 0]
    simp only [Int.cast_zero, zero_mul, add_zero]
    rfl
  have hphreg : Closure.Improvement.phasedRegistration I a l ω =
      (⌈X.1 + φ * (Pi.single o' (1 : ℝ) : Fin 2 → ℝ) (Gauges.orientation w) - 1/2⌉,
        ⌈X.2 + φ * (Pi.single o' (1 : ℝ) : Fin 2 → ℝ) (Gauges.transverse (Gauges.orientation w)) -
          Gauges.phaseFraction I a - 1/2⌉) := by
    change (⌈(Gauges.meshPoint I w (Closure.Improvement.phasedNominalPoint I l ω)).1 - 1/2⌉,
      ⌈(Gauges.meshPoint I w (Closure.Improvement.phasedNominalPoint I l ω)).2 -
        Gauges.phaseFraction I a - 1/2⌉) = _
    rw [hphm]
  rcases fin_two_eq_or o' (Gauges.orientation w) with ho | ho
  · -- the copy runs along the mesh's first axis
    refine ⟨⌈X.1 + φ - 1/2⌉ - ⌈X.1 - 1/2⌉, ?_, ?_⟩
    · rw [hphreg, hreg]
      simp only [ho, Pi.single_eq_same, Pi.single_eq_of_ne (transverse_ne (Gauges.orientation w)),
        mul_one, mul_zero, add_zero]
      congr 1
      rw [show X.1 + ((⌈X.1 + φ - 1/2⌉ - ⌈X.1 - 1/2⌉ : ℤ) : ℝ) - 1/2 =
          (X.1 - 1/2) + ((⌈X.1 + φ - 1/2⌉ - ⌈X.1 - 1/2⌉ : ℤ) : ℝ) by ring,
        Int.ceil_add_intCast]
      ring
    · rw [hreg0, hreg, hreg]
      simp only [ho, Pi.single_eq_same, Pi.single_eq_of_ne (transverse_ne (Gauges.orientation w)),
        mul_one, mul_zero, add_zero, Int.cast_zero, sub_self, abs_zero]
      rw [show X.1 + ((⌈X.1 + φ - 1/2⌉ - ⌈X.1 - 1/2⌉ : ℤ) : ℝ) - 1/2 =
          (X.1 - 1/2) + ((⌈X.1 + φ - 1/2⌉ - ⌈X.1 - 1/2⌉ : ℤ) : ℝ) by ring,
        Int.ceil_add_intCast]
      have h1 := Int.ceil_mono (show X.1 - 1/2 ≤ X.1 + φ - 1/2 by linarith [hφ.1])
      have h2 := Int.ceil_mono (show X.1 + φ - 1/2 ≤ (X.1 - 1/2) + 1 by linarith [hφ.2])
      rw [Int.ceil_add_one] at h2
      rw [abs_le]
      constructor <;> omega
  · -- the copy runs along the mesh's second axis
    refine ⟨⌈X.2 + φ - Gauges.phaseFraction I a - 1/2⌉ - ⌈X.2 - Gauges.phaseFraction I a - 1/2⌉,
      ?_, ?_⟩
    · rw [hphreg, hreg]
      simp only [ho, Pi.single_eq_same,
        Pi.single_eq_of_ne (transverse_ne (Gauges.orientation w)).symm, mul_one, mul_zero, add_zero]
      congr 1
      rw [show X.2 + ((⌈X.2 + φ - Gauges.phaseFraction I a - 1/2⌉ -
            ⌈X.2 - Gauges.phaseFraction I a - 1/2⌉ : ℤ) : ℝ) - Gauges.phaseFraction I a - 1/2 =
          (X.2 - Gauges.phaseFraction I a - 1/2) + ((⌈X.2 + φ - Gauges.phaseFraction I a - 1/2⌉ -
            ⌈X.2 - Gauges.phaseFraction I a - 1/2⌉ : ℤ) : ℝ) by ring,
        Int.ceil_add_intCast]
      ring
    · rw [hreg0, hreg, hreg]
      simp only [ho, Pi.single_eq_same,
        Pi.single_eq_of_ne (transverse_ne (Gauges.orientation w)).symm, mul_one, mul_zero, add_zero,
        Int.cast_zero, sub_self, abs_zero]
      rw [show X.2 + ((⌈X.2 + φ - Gauges.phaseFraction I a - 1/2⌉ -
            ⌈X.2 - Gauges.phaseFraction I a - 1/2⌉ : ℤ) : ℝ) - Gauges.phaseFraction I a - 1/2 =
          (X.2 - Gauges.phaseFraction I a - 1/2) + ((⌈X.2 + φ - Gauges.phaseFraction I a - 1/2⌉ -
            ⌈X.2 - Gauges.phaseFraction I a - 1/2⌉ : ℤ) : ℝ) by ring,
        Int.ceil_add_intCast]
      have h1 := Int.ceil_mono (show X.2 - Gauges.phaseFraction I a - 1/2 ≤
        X.2 + φ - Gauges.phaseFraction I a - 1/2 by linarith [hφ.1])
      have h2 := Int.ceil_mono (show X.2 + φ - Gauges.phaseFraction I a - 1/2 ≤
        (X.2 - Gauges.phaseFraction I a - 1/2) + 1 by linarith [hφ.2])
      rw [Int.ceil_add_one] at h2
      simp only [zero_add] at h2 ⊢
      rw [abs_le]
      constructor <;> omega

/-! ### Fixed-phase potentials -/

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem potential_withPhases (I : Run P p S) (l : I.Λ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) :
    Gauges.potential hPF hp hMoment hμ I l (Access.withPhases I π ω) =
      Recipes.Integrator.LocalComparison.phasePotential hPF hp hMoment hμ I l
        (Recipes.Integrator.Envelope.fixedPhase I l.2.1 π) ω := by
  rw [Recipes.Integrator.LocalComparison.potential_eq_phasePotential,
    Recipes.Integrator.Envelope.phase_withPhases]
  simp only [Recipes.Integrator.LocalComparison.phasePotential,
    Recipes.Integrator.LocalComparison.phaseAnchorParameter, Gauges.environment,
    Recipes.Integrator.Envelope.roadAtPhase_withPhases,
    Recipes.Integrator.Envelope.environment_withPhases]

theorem measurable_phaseAnchorParameter (I : Run P p S) (l : I.Λ)
    (b : Fin (I.plan.phaseSize : ℕ)) :
    Measurable (Recipes.Integrator.LocalComparison.phaseAnchorParameter I l b) := by
  have hR := Recipes.Integrator.measurable_roadAtPhase I (labelWorld l) l.2.1 b
  have ha : Measurable (fun ω =>
      cutParameter (Gauges.roadAtPhase I (labelWorld l) l.2.1 b ω) (l.2.2.1 : ℝ)) :=
    P1.measurable_cutParameter.comp (hR.prodMk measurable_const)
  have hb : Measurable (fun ω =>
      cutParameter (Gauges.roadAtPhase I (labelWorld l) l.2.1 b ω) ((l.2.2.1 : ℝ) + 1)) :=
    P1.measurable_cutParameter.comp (hR.prodMk measurable_const)
  have hc := (Int.measurable_floor.comp ha).add_const (Gauges.occurrenceOffset l.2.2.2)
  exact ha.max (((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp hc).min hb)

include hPF in
/-- The vertices around the fixed-phase anchor lie in a deterministic box almost surely. -/
theorem exists_ae_phaseAnchor_box (I : Run P p S) (l : I.Λ) (b : Fin (I.plan.phaseSize : ℕ)) :
    ∃ N : ℕ, ∀ᵐ ω ∂I.Q F,
      (Gauges.roadAtPhase I (labelWorld l) l.2.1 b ω).1.1
          ⌊Recipes.Integrator.LocalComparison.phaseAnchorParameter I l b ω⌋ ∈
        Calibration.vertexBox N ∧
      (Gauges.roadAtPhase I (labelWorld l) l.2.1 b ω).1.1
          (⌊Recipes.Integrator.LocalComparison.phaseAnchorParameter I l b ω⌋ + 1) ∈
        Calibration.vertexBox N := by
  let D := ‖toPlane (Gauges.nominalOrigin I l.2.1 +
    Gauges.offsetVector I (I.periods (Gauges.copyOrientation I l.2.1)) b)‖
  let C := (I.n : ℝ) * (‖I.plan.g.frame.symm.toContinuousLinearMap‖ * |(I.plan.g.s : ℝ) / 1000| +
    (|(l.2.2.1 : ℝ)| + 1) * ‖Recipes.Integrator.copyDirection I l.2.1‖) + D + 1
  obtain ⟨N, hN⟩ := exists_nat_ge C
  refine ⟨N, ?_⟩
  filter_upwards [Recipes.Integrator.ae_roadAtPhase_tracking hPF I (labelWorld l) l.2.1 b]
    with ω hω
  let R := Gauges.roadAtPhase I (labelWorld l) l.2.1 b ω
  let u := Recipes.Integrator.LocalComparison.phaseAnchorParameter I l b ω
  have ht : |R.1.2 u| ≤ |(l.2.2.1 : ℝ)| + 1 := by
    have hb := Recipes.Integrator.LocalComparison.phaseAnchor_clock_bounds I l b ω
    exact abs_le.mpr ⟨by linarith only [hb.1, neg_abs_le (l.2.2.1 : ℝ)],
      by linarith only [hb.2, le_abs_self (l.2.2.1 : ℝ)]⟩
  have hx := Roads.norm_le_of_tracking I.plan.g.frame (Recipes.Integrator.copyDirection I l.2.1)
    ((I.plan.g.s : ℝ) / 1000) (R.1.2 u) (hω u)
  have hpoint : ‖walkPoint R u‖ ≤ C - 1 := by
    calc
      _ ≤ ‖walkPoint R u - toPlane (Gauges.nominalOrigin I l.2.1 +
            Gauges.offsetVector I (I.periods (Gauges.copyOrientation I l.2.1)) b)‖ + D :=
          norm_le_norm_sub_add _ _
      _ ≤ (I.n : ℝ) * (‖I.plan.g.frame.symm.toContinuousLinearMap‖ * |(I.plan.g.s : ℝ) / 1000| +
          (|(l.2.2.1 : ℝ)| + 1) * ‖Recipes.Integrator.copyDirection I l.2.1‖) + D :=
        add_le_add (hx.trans (mul_le_mul_of_nonneg_left
          (add_le_add_right (mul_le_mul_of_nonneg_right ht (norm_nonneg _)) _) (by positivity)))
          le_rfl
      _ = C - 1 := by dsimp only [C]; ring
  have he := Roads.endpoint_norm_le_of_mem_segment (R.2.1 _) (Roads.walkPoint_mem_segment R u)
  exact ⟨Roads.mem_vertexBox_of_norm_le (he.1.trans (by linarith only [hpoint, hN])),
    Roads.mem_vertexBox_of_norm_le (he.2.trans (by linarith only [hpoint, hN]))⟩

/-- The potential at a fixed phase is integrable. -/
theorem integrable_phasePotential (I : Run P p S) (l : I.Λ) (b : Fin (I.plan.phaseSize : ℕ)) :
    Integrable (Recipes.Integrator.LocalComparison.phasePotential hPF hp hMoment hμ I l b)
      (I.Q F) := by
  obtain ⟨N, hN⟩ := exists_ae_phaseAnchor_box hPF I l b
  exact Recipes.Integrator.LocalComparison.integrable_centeredOccurrence_finite hPF hp hMoment hμ I
    (labelWorld l) (fun ω => Gauges.roadAtPhase I (labelWorld l) l.2.1 b ω)
    ((P1.measurable_road_rule_iff _).mp
      (Recipes.Integrator.measurable_roadAtPhase I (labelWorld l) l.2.1 b))
    (Recipes.Integrator.LocalComparison.phaseAnchorParameter I l b)
    (measurable_phaseAnchorParameter I l b) (Calibration.vertexBox N) hN

/-! ### The telescoped comparison -/

theorem localSpatial_subset_window (I : Run P p S) (w : WorldKey) (a : Fin (I.plan.phaseSize : ℕ))
    (H : ℕ) (ρ z : ℤ × ℤ) (h1 : |ρ.1 - z.1| ≤ 2) (h2 : |ρ.2 - z.2| ≤ 2) :
    Recipes.Integrator.LocalComparison.localSpatial I w a H ρ ⊆
      {i | Gauges.cell I w a i ∈ Fields.square (H + 2) z} := by
  rintro i ⟨-, hi1, hi2⟩
  refine ⟨?_, ?_⟩
  · rw [abs_le] at h1 hi1 ⊢
    push_cast at hi1 ⊢
    constructor <;> linarith [h1.1, h1.2, hi1.1, hi1.2]
  · rw [abs_le] at h2 hi2 ⊢
    push_cast at hi2 ⊢
    constructor <;> linarith [h2.1, h2.2, hi2.1, hi2.2]

/-- **The fixed-phase comparison at the phased registration.** -/
theorem phased_fixedPhaseComparison (I : Run P p S)
    (hside : Recipes.Integrator.LocalComparison.Side I) (a : Fin (I.plan.phaseSize : ℕ))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (l l' : I.Λ)
    (hw : labelWorld l = labelWorld l') (z : ℤ × ℤ)
    (hz : ∀ ω, Closure.Improvement.phasedRegistration I a l (Access.withPhases I π ω) = z)
    (hd : ∀ ω, |(Closure.Improvement.phasedRegistration I a l (Access.withPhases I π ω)).1 -
        (Closure.Improvement.phasedRegistration I a l' (Access.withPhases I π ω)).1| +
      |(Closure.Improvement.phasedRegistration I a l (Access.withPhases I π ω)).2 -
        (Closure.Improvement.phasedRegistration I a l' (Access.withPhases I π ω)).2| ≤ 1) :
    ∃ e : I.Ω → ℝ,
      Measurable[World.observation {i | Gauges.cell I (labelWorld l) a i ∈
        Fields.square (I.plan.H + 2) z}] e ∧
      Integrable e (I.Q F) ∧
      (∫ ω, |e ω - (Gauges.potential hPF hp hMoment hμ I l' (Access.withPhases I π ω) -
        Gauges.potential hPF hp hMoment hμ I l (Access.withPhases I π ω))| ∂I.Q F) ≤
          2 * I.plan.Cnet * I.β := by
  have hdiv := hside.divisible
  let ω₀ : I.Ω := Classical.choice (nonempty_of_isProbabilityMeasure (I.Q F))
  obtain ⟨c, hc, hcn⟩ := phasedRegistration_eq_shiftMark I hdiv a l (Access.withPhases I π ω₀)
  obtain ⟨c', hc', hcn'⟩ := phasedRegistration_eq_shiftMark I hdiv a l' (Access.withPhases I π ω₀)
  set L1 := shiftMark I l c
  set L2 := shiftMark I l' c'
  set b := Recipes.Integrator.Envelope.fixedPhase I l.2.1 π
  set b' := Recipes.Integrator.Envelope.fixedPhase I l'.2.1 π
  have hz0 := hz ω₀
  have hd0 := hd ω₀
  rw [hc, hc'] at hd0
  rw [hc] at hz0
  have hw1 : labelWorld L1 = labelWorld l := rfl
  have hw2 : labelWorld L2 = labelWorld l' := rfl
  -- the three fixed-phase comparisons
  obtain ⟨e₀, he₀m, he₀⟩ := Recipes.Integrator.LocalComparison.exists_fixedPhaseComparison hPF hp
    hMoment hμ I hside l L1 hw1.symm a hcn b b
  obtain ⟨e₁, he₁m, he₁⟩ := Recipes.Integrator.LocalComparison.exists_fixedPhaseComparison hPF hp
    hMoment hμ I hside L1 L2 (hw1.trans (hw.trans hw2.symm)) a hd0 b b'
  have hcn'' : |(Gauges.registration I a L2).1 - (Gauges.registration I a l').1| +
      |(Gauges.registration I a L2).2 - (Gauges.registration I a l').2| ≤ 1 := by
    rw [abs_sub_comm (Gauges.registration I a L2).1, abs_sub_comm (Gauges.registration I a L2).2]
    exact hcn'
  obtain ⟨e₂, he₂m, he₂⟩ := Recipes.Integrator.LocalComparison.exists_fixedPhaseComparison hPF hp
    hMoment hμ I hside L2 l' hw2 a hcn'' b' b'
  -- windows
  set W := {i | Gauges.cell I (labelWorld l) a i ∈ Fields.square (I.plan.H + 2) z} with hW
  have hl1 := abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hcn)
  have hl2 := abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hcn)
  have hm1 := abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hd0)
  have hm2 := abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hd0)
  have hW₀ : Recipes.Integrator.LocalComparison.localSpatial I (labelWorld l) a I.plan.H
      (Gauges.registration I a l) ⊆ W := by
    refine localSpatial_subset_window I _ a _ _ z ?_ ?_
    · rw [← hz0]; exact abs_le.mpr ⟨by linarith [hl1.1, hl1.2], by linarith [hl1.1, hl1.2]⟩
    · rw [← hz0]; exact abs_le.mpr ⟨by linarith [hl2.1, hl2.2], by linarith [hl2.1, hl2.2]⟩
  have hW₁ : Recipes.Integrator.LocalComparison.localSpatial I (labelWorld L1) a I.plan.H
      (Gauges.registration I a L1) ⊆ W := by
    refine localSpatial_subset_window I _ a _ _ z ?_ ?_
    · rw [← hz0, sub_self, abs_zero]; norm_num
    · rw [← hz0, sub_self, abs_zero]; norm_num
  have hW₂ : Recipes.Integrator.LocalComparison.localSpatial I (labelWorld L2) a I.plan.H
      (Gauges.registration I a L2) ⊆ W := by
    rw [hw2, ← hw]
    refine localSpatial_subset_window I _ a _ _ z ?_ ?_
    · rw [← hz0]; exact abs_le.mpr ⟨by linarith [hm1.1, hm1.2], by linarith [hm1.1, hm1.2]⟩
    · rw [← hz0]; exact abs_le.mpr ⟨by linarith [hm2.1, hm2.2], by linarith [hm2.1, hm2.2]⟩
  have hm₀ : Measurable[World.observation W] e₀ := he₀m.mono
    (Recipes.Integrator.LinkCoding.MomentEstimates.observation_mono I hW₀) le_rfl
  have hm₁ : Measurable[World.observation W] e₁ := he₁m.mono
    (Recipes.Integrator.LinkCoding.MomentEstimates.observation_mono I hW₁) le_rfl
  have hm₂ : Measurable[World.observation W] e₂ := he₂m.mono
    (Recipes.Integrator.LinkCoding.MomentEstimates.observation_mono I hW₂) le_rfl
  have hle := Recipes.Integrator.observation_le I W
  -- the target difference at fixed phases
  set Δ : I.Ω → ℝ := fun ω =>
    Recipes.Integrator.LocalComparison.phasePotential hPF hp hMoment hμ I l' b' ω -
      Recipes.Integrator.LocalComparison.phasePotential hPF hp hMoment hμ I l b ω with hΔ
  have hΔi : Integrable Δ (I.Q F) :=
    (integrable_phasePotential hPF hp hMoment hμ I l' b').sub
      (integrable_phasePotential hPF hp hMoment hμ I l b)
  have htarget (ω : I.Ω) : Gauges.potential hPF hp hMoment hμ I l' (Access.withPhases I π ω) -
      Gauges.potential hPF hp hMoment hμ I l (Access.withPhases I π ω) = Δ ω := by
    rw [potential_withPhases, potential_withPhases]
  have i₀ := Recipes.Integrator.LocalComparison.integrable_comparisonEnvelope hPF hp hMoment hμ I
    hdiv l L1 b b
  have i₁ := Recipes.Integrator.LocalComparison.integrable_comparisonEnvelope hPF hp hMoment hμ I
    hdiv L1 L2 b b'
  have i₂ := Recipes.Integrator.LocalComparison.integrable_comparisonEnvelope hPF hp hMoment hμ I
    hdiv L2 l' b' b'
  set G : I.Ω → ℝ :=
    Recipes.Integrator.LocalComparison.comparisonEnvelope hPF hp hMoment hμ I l L1 b b +
      Recipes.Integrator.LocalComparison.comparisonEnvelope hPF hp hMoment hμ I L1 L2 b b' +
      Recipes.Integrator.LocalComparison.comparisonEnvelope hPF hp hMoment hμ I L2 l' b' b'
    with hG
  have hGi : Integrable G (I.Q F) := (i₀.add i₁).add i₂
  have herr : ∀ᵐ ω ∂I.Q F, |(e₀ ω + e₁ ω + e₂ ω) - Δ ω| ≤ G ω := by
    filter_upwards [he₀, he₁, he₂] with ω h₀ h₁ h₂
    have hsplit : (e₀ ω + e₁ ω + e₂ ω) - Δ ω =
        (e₀ ω - (Recipes.Integrator.LocalComparison.phasePotential hPF hp hMoment hμ I L1 b ω -
          Recipes.Integrator.LocalComparison.phasePotential hPF hp hMoment hμ I l b ω)) +
        (e₁ ω - (Recipes.Integrator.LocalComparison.phasePotential hPF hp hMoment hμ I L2 b' ω -
          Recipes.Integrator.LocalComparison.phasePotential hPF hp hMoment hμ I L1 b ω)) +
        (e₂ ω - (Recipes.Integrator.LocalComparison.phasePotential hPF hp hMoment hμ I l' b' ω -
          Recipes.Integrator.LocalComparison.phasePotential hPF hp hMoment hμ I L2 b' ω)) := by
      simp only [hΔ]
      ring
    rw [hsplit]
    refine (abs_add_three _ _ _).trans ?_
    simp only [hG, Pi.add_apply]
    linarith [h₀, h₁, h₂]
  have hEm : Measurable (fun ω => e₀ ω + e₁ ω + e₂ ω) :=
    ((hm₀.mono hle le_rfl).add (hm₁.mono hle le_rfl)).add (hm₂.mono hle le_rfl)
  have hdiff : Integrable (fun ω => (e₀ ω + e₁ ω + e₂ ω) - Δ ω) (I.Q F) :=
    hGi.mono' (hEm.aestronglyMeasurable.sub hΔi.aestronglyMeasurable)
      (by filter_upwards [herr] with ω hω; rw [Real.norm_eq_abs]; exact hω)
  refine ⟨fun ω => e₀ ω + e₁ ω + e₂ ω, (hm₀.add hm₁).add hm₂, ?_, ?_⟩
  · exact (hdiff.add hΔi).congr (Filter.Eventually.of_forall fun ω => by simp)
  · have h51 (x y : I.Λ) (u v : Fin (I.plan.phaseSize : ℕ)) :=
      Recipes.Integrator.LocalComparison.integral_comparisonEnvelope_le hPF hp hMoment hμ I hdiv
        x y u v
    have hβ : 0 < I.β := I.β_pos
    have hC : (100 : ℝ) ≤ I.plan.Cnet := hside.plan.coefficient
    calc (∫ ω, |(e₀ ω + e₁ ω + e₂ ω) -
          (Gauges.potential hPF hp hMoment hμ I l' (Access.withPhases I π ω) -
            Gauges.potential hPF hp hMoment hμ I l (Access.withPhases I π ω))| ∂I.Q F)
        = ∫ ω, |(e₀ ω + e₁ ω + e₂ ω) - Δ ω| ∂I.Q F := by
          simp only [htarget]
      _ ≤ ∫ ω, G ω ∂I.Q F := integral_mono_ae hdiff.abs hGi herr
      _ = (∫ ω, Recipes.Integrator.LocalComparison.comparisonEnvelope hPF hp hMoment hμ I l L1 b b ω
              ∂I.Q F) +
            (∫ ω, Recipes.Integrator.LocalComparison.comparisonEnvelope hPF hp hMoment hμ I L1 L2 b
              b' ω ∂I.Q F) +
            (∫ ω, Recipes.Integrator.LocalComparison.comparisonEnvelope hPF hp hMoment hμ I L2 l' b'
              b' ω ∂I.Q F) := by
          rw [hG, integral_add' (i₀.add i₁) i₂, integral_add' i₀ i₁]
      _ ≤ 51 * I.β + 51 * I.β + 51 * I.β :=
          add_le_add (add_le_add (h51 _ _ _ _) (h51 _ _ _ _)) (h51 _ _ _ _)
      _ ≤ 2 * I.plan.Cnet * I.β := by nlinarith

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts
