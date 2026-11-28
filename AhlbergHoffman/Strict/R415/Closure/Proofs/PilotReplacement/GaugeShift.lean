/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.RoadReuse

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.KernelShift
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.PreservedMeans
import Mathlib.Tactic

/-! # The phased gauges under the slot shift

On the almost sure event where the calibration identities hold in the shifted world, the potential
of a translated label is the potential of the original label minus the centered calibration
increment `c = B(E, 0, δ) − h(δ)` of that world (`potential_shift`); walls are exactly translated
(`WallShift`), the spare road almost surely with its clock raised by `k` (`RoadShiftCov`).
Registrations and reference labels move with the column offset (`phasedRegistration_shift`,
`phasedReference_slotShift`), and so do the gauge windows (`window_slotShift`). In the gauge formula
the kernel of the potential loses `c`, whose phase kernel is its mean `0`, and the differences
`V_l − V_ref` are exactly covariant (`ae_phasedGauge_shift`). `ae_phasedGauge_slotShift_eq` is the
covariance of the phased gauges under the slot shift.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Output AhlbergHoffman.Strict.R415.Closure.Improvement
  AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Interpolation and calibration potentials under translation -/

/-- A representation of a translated metric-graph point. -/
def translateRepresentation (z : ℤ × ℤ) {x : MetricGraphPoint} (r : MetricGraph.Representation x) :
    MetricGraph.Representation (translatePoint z x) where
  startVertex := r.startVertex + z
  endVertex := r.endVertex + z
  adjacent := grid_adj_add r.adjacent z
  fraction := r.fraction
  point_eq := by
    rw [translatePoint_val, r.point_eq, R418.toPlane_add, R418.toPlane_add]
    simp only [AffineMap.lineMap_apply_module]
    module

theorem interpolate_translate (f : ℤ × ℤ → ℝ) (z : ℤ × ℤ) (x : MetricGraphPoint) :
    MetricGraph.interpolate f (translatePoint z x) =
      MetricGraph.interpolate (fun u => f (u + z)) x := by
  rw [MetricGraph.interpolate_eq f (translateRepresentation z (MetricGraph.representation x)),
    MetricGraph.interpolate_eq _ (MetricGraph.representation x)]
  rfl

theorem interpolate_sub_const (f : ℤ × ℤ → ℝ) (c : ℝ) (x : MetricGraphPoint) :
    MetricGraph.interpolate (fun u => f u - c) x = MetricGraph.interpolate f x - c := by
  rw [MetricGraph.interpolate_eq _ (MetricGraph.representation x),
    MetricGraph.interpolate_eq f (MetricGraph.representation x)]
  simp only [MetricGraph.affineValue]
  ring

theorem graphPotential_shift {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} {E : Config}
    (hadd : ∀ x y z, B E x z = B E x y + B E y z)
    (hcov : ∀ u x y, B (Shape.shift u E) x y = B E (x + u) (y + u)) (δ : ℤ × ℤ)
    (x : MetricGraphPoint) :
    Calibration.graphPotential B (Shape.shift δ E) (translatePoint (-δ) x) =
      Calibration.graphPotential B E x - B E 0 δ := by
  unfold Calibration.graphPotential
  rw [interpolate_translate]
  have h : (fun u => B (Shape.shift δ E) 0 (u + -δ)) = fun u => B E 0 u - B E 0 δ := by
    funext u
    rw [hcov, zero_add, neg_add_cancel_right, hadd 0 δ u]
    ring
  rw [h, interpolate_sub_const]

theorem translatePoint_neg (z : ℤ × ℤ) (x : MetricGraphPoint) :
    translatePoint (-z) (translatePoint z x) = x := by
  apply Subtype.ext
  rw [translatePoint_val, translatePoint_val, R418.toPlane_neg, add_neg_cancel_right]

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The centered calibration increment of world `v` along `δ`. -/
def calIncrement (I : Run P p S) (v : WorldKey) (δ : ℤ × ℤ) (ω : I.Ω) : ℝ :=
  Gauges.calibration hPF hp hMoment hμ I.f (Gauges.environment I v ω) 0 δ - I.f.h (toPlane δ)

/-- The calibration identities in the environment of world `v`. -/
def CalGood (I : Run P p S) (v : WorldKey) (ω : I.Ω) : Prop :=
  (∀ x y z, Gauges.calibration hPF hp hMoment hμ I.f (Gauges.environment I v ω) x z =
      Gauges.calibration hPF hp hMoment hμ I.f (Gauges.environment I v ω) x y +
        Gauges.calibration hPF hp hMoment hμ I.f (Gauges.environment I v ω) y z) ∧
    (∀ x y, |Gauges.calibration hPF hp hMoment hμ I.f (Gauges.environment I v ω) x y| ≤
      (passageTime (Gauges.environment I v ω) x y : ℝ)) ∧
    ∀ u x y, Gauges.calibration hPF hp hMoment hμ I.f (Shape.shift u (Gauges.environment I v ω)) x y =
      Gauges.calibration hPF hp hMoment hμ I.f (Gauges.environment I v ω) (x + u) (y + u)

theorem ae_calGood (I : Run P p S) (v : WorldKey) :
    ∀ᵐ ω ∂I.Q F, CalGood hPF hp hMoment hμ I v ω :=
  (Recipes.Integrator.measurePreserving_environment hPF I v).quasiMeasurePreserving.ae
    (Gauges.calibration_spec hPF hp hMoment hμ I.f).identities

/-- **The potential of a translated label.** -/
theorem potential_shift (I : Run P p S) {l l' : I.Λ} {ω ω' : I.Ω} (δ : ℤ × ℤ)
    (henv : Gauges.environment I (labelWorld l) ω =
      Shape.shift δ (Gauges.environment I (labelWorld l') ω'))
    (hanc : Gauges.anchor I l ω = translatePoint (-δ) (Gauges.anchor I l' ω'))
    (hgood : CalGood hPF hp hMoment hμ I (labelWorld l') ω') :
    Gauges.potential hPF hp hMoment hμ I l ω =
      Gauges.potential hPF hp hMoment hμ I l' ω' -
        calIncrement hPF hp hMoment hμ I (labelWorld l') δ ω' := by
  unfold Gauges.potential calIncrement
  rw [henv, hanc, graphPotential_shift hgood.1 hgood.2.2, translatePoint_val, R418.toPlane_neg,
    map_add, map_neg]
  ring

theorem calIncrement_phaseFree (I : Run P p S) (v : WorldKey) (δ : ℤ × ℤ) (x y : I.Ω)
    (hxy : ∀ i, i ∉ Fields.phaseCoordinates (I := I) → x i = y i) :
    calIncrement hPF hp hMoment hμ I v δ x = calIncrement hPF hp hMoment hμ I v δ y := by
  have he : Gauges.environment I v x = Gauges.environment I v y := by
    funext e
    exact hxy _ fun ⟨_, _, h⟩ => by
      simp only [World.environmentCoordinate] at h
      exact Sum.inl_ne_inr h
  unfold calIncrement
  rw [he]

theorem integrable_calIncrement (I : Run P p S) (v : WorldKey) (δ : ℤ × ℤ) :
    Integrable (calIncrement hPF hp hMoment hμ I v δ) (I.Q F) :=
  ((Recipes.Integrator.measurePreserving_environment hPF I v).integrable_comp_of_integrable
    ((Gauges.calibration_spec hPF hp hMoment hμ I.f).integrable 0 δ)).sub (integrable_const _)

theorem integral_calIncrement (I : Run P p S) (v : WorldKey) (δ : ℤ × ℤ) :
    ∫ ω, calIncrement hPF hp hMoment hμ I v δ ω ∂I.Q F = 0 :=
  Recipes.Integrator.LocalComparison.integral_centeredVertexPotential hPF hp hMoment hμ I v δ

end Gauged

/-! ### Anchors, nominal points, registrations and references -/

theorem anchor_wall_slotShift (I : Run P p S) (o : Fin 2) (k : ℤ) (w : WorldKey)
    (hw : Gauges.orientation w = o) (j K : ℤ) (ω : I.Ω) :
    Gauges.anchor I (w, Gauges.wallCopy I w j, K, 0) (slotShift I o k ω) =
      translatePoint (-(k • I.periods o))
        (Gauges.anchor I (transitionKeyShift.act (k • I.periods o) w,
          Gauges.wallCopy I (transitionKeyShift.act (k • I.periods o) w) (j + k), K, 0) ω) := by
  unfold Gauges.anchor
  rw [Gauges.anchorParameter_zero, Gauges.anchorParameter_zero]
  change Roads.walkPointGraph (Links.wall I w j (slotShift I o k ω))
      (cutParameter (Links.wall I w j (slotShift I o k ω)) K) =
    translatePoint _ (Roads.walkPointGraph (Links.wall I _ (j + k) ω)
      (cutParameter (Links.wall I _ (j + k) ω) K))
  rw [wall_slotShift_eq I o k w hw j ω, cutParameter_translateRoad]
  exact (walkPointGraph_translate (-(k • I.periods o)) (fun _ => rfl) _).symm

theorem anchor_spare_slotShift (I : Run P p S) (hI : Side I) (o : Fin 2) (k : ℤ) (ω : I.Ω)
    (hs : RoadShiftRel (spareRoad I o ω) (spareRoad I o (slotShift I o k ω)) (k • I.periods o) k)
    (K : ℤ) :
    Gauges.anchor I (spareComparisonKey o, spareCopy I o, K, 0) (slotShift I o k ω) =
      translatePoint (-(k • I.periods o)) (Gauges.anchor I (spareComparisonKey o, spareCopy I o, K + k, 0) ω) := by
  obtain ⟨m, hv, hc⟩ := hs
  unfold Gauges.anchor
  rw [Gauges.anchorParameter_zero, Gauges.anchorParameter_zero,
    Proofs.PilotPrimary.spare_comparison_reuse I hI o (slotShift I o k ω),
    Proofs.PilotPrimary.spare_comparison_reuse I hI o ω]
  simp only [labelWorld]
  rw [Proofs.PilotPrimary.spare_comparison_reuse I hI o (slotShift I o k ω),
    Proofs.PilotPrimary.spare_comparison_reuse I hI o ω]
  have hcut : cutParameter (spareRoad I o ω) ((K + k : ℤ) : ℝ) =
      cutParameter (spareRoad I o (slotShift I o k ω)) K + m := by
    rw [← cutParameter_reindex m k hc, Int.cast_add]
  have hpt : Roads.walkPointGraph (spareRoad I o ω)
        (cutParameter (spareRoad I o (slotShift I o k ω)) K + m) =
      translatePoint (k • I.periods o) (Roads.walkPointGraph (spareRoad I o (slotShift I o k ω))
        (cutParameter (spareRoad I o (slotShift I o k ω)) K)) := by
    apply Subtype.ext
    change walkPoint (spareRoad I o ω) (cutParameter (spareRoad I o (slotShift I o k ω)) K + m) =
      walkPoint (spareRoad I o (slotShift I o k ω))
        (cutParameter (spareRoad I o (slotShift I o k ω)) K) + toPlane (k • I.periods o)
    exact Roads.walkPoint_reindex m (k • I.periods o) hv _
  rw [hcut, hpt, translatePoint_neg]

theorem nominalPoint_wall_slotShift (I : Run P p S) (o : Fin 2) (k : ℤ) (w : WorldKey)
    (hw : Gauges.orientation w = o) (j K : ℤ) (ω : I.Ω) :
    phasedNominalPoint I (transitionKeyShift.act (k • I.periods o) w,
        Gauges.wallCopy I (transitionKeyShift.act (k • I.periods o) w) (j + k), K, 0) ω =
      phasedNominalPoint I (w, Gauges.wallCopy I w j, K, 0) (slotShift I o k ω) +
        toPlane (k • I.periods o) := by
  have ho : Gauges.orientation (transitionKeyShift.act (k • I.periods o) w) = o := by
    rw [worldKey_of_orientation w hw, keyShift_worldKey, Gauges.orientation_worldKey]
  unfold phasedNominalPoint
  simp only
  rw [displacement_wall_slotShift I o k w hw j ω, copyOrientation_wallCopy, copyOrientation_wallCopy,
    ho, hw, ← R418.toPlane_add]
  congr 1
  abel

theorem nominalPoint_spare_slotShift (I : Run P p S) (o : Fin 2) (k : ℤ) (K : ℤ) (ω : I.Ω) :
    phasedNominalPoint I (spareComparisonKey o, spareCopy I o, K + k, 0) ω =
      phasedNominalPoint I (spareComparisonKey o, spareCopy I o, K, 0) (slotShift I o k ω) +
        toPlane (k • I.periods o) := by
  unfold phasedNominalPoint Gauges.displacement
  simp only [phase_spareCopy, copyOrientation_spareCopy]
  rw [← R418.toPlane_add, add_zsmul]
  congr 1
  abel

theorem phasedRegistration_shift (I : Run P p S) (o : Fin 2) (k : ℤ) {l l' : I.Λ} {ω ω' : I.Ω}
    (hw : Gauges.orientation (labelWorld l) = o)
    (hl' : labelWorld l' = transitionKeyShift.act (k • I.periods o) (labelWorld l))
    (hnp : phasedNominalPoint I l' ω' = phasedNominalPoint I l ω + toPlane (k • I.periods o))
    (b : Fin (I.plan.phaseSize : ℕ)) :
    phasedRegistration I b l' ω' = phasedRegistration I b l ω + (colShift (labelWorld l) k, 0) := by
  unfold phasedRegistration
  simp only
  rw [hl', hnp, meshPoint_slotShift I o k _ hw]
  apply Prod.ext
  · simp only [Prod.fst_add]
    rw [add_sub_right_comm, Int.ceil_add_intCast]
  · simp only [Prod.snd_add, add_zero]

/-- **References under the slot shift**: the same cut of the shifted wall, the registration moved
by the column offset. -/
theorem phasedReference_slotShift (I : Run P p S) (o : Fin 2) (k : ℤ) (w : WorldKey)
    (hw : Gauges.orientation w = o) (b : Fin (I.plan.phaseSize : ℕ)) (Z : ℤ × ℤ) (ω : I.Ω) :
    ∃ J K' : ℤ, phasedReference I w b Z (slotShift I o k ω) = (w, Gauges.wallCopy I w J, K', 0) ∧
      phasedReference I (transitionKeyShift.act (k • I.periods o) w) b (Z + (colShift w k, 0)) ω =
        (transitionKeyShift.act (k • I.periods o) w,
          Gauges.wallCopy I (transitionKeyShift.act (k • I.periods o) w) (J + k), K', 0) := by
  refine ⟨Z.1 + Gauges.absoluteStartColumn I w, _, rfl, ?_⟩
  have hJ : (Z + (colShift w k, 0)).1 +
        Gauges.absoluteStartColumn I (transitionKeyShift.act (k • I.periods o) w) =
      Z.1 + Gauges.absoluteStartColumn I w + k := by
    rw [absoluteStartColumn_slotShift I o k w hw, Prod.fst_add]
    ring
  have hy := meshPoint_slotShift I o k w hw
    (toPlane (Gauges.displacement I (Gauges.wallCopy I w (Z.1 + Gauges.absoluteStartColumn I w))
      (slotShift I o k ω)))
  rw [← R418.toPlane_add, ← displacement_wall_slotShift I o k w hw _ ω] at hy
  unfold phasedReference
  simp only
  rw [hJ, hy, Prod.snd_add, add_zero]

/-! ### The gauge formula under the slot shift -/

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **Covariance of one phased gauge**, from the covariance of its potential (up to a phase-free
centered function), of its potential differences, and of its registrations. -/
theorem ae_phasedGauge_shift (I : Run P p S) (o : Fin 2) (k : ℤ) (l l' : I.Λ)
    (hw : Gauges.orientation (labelWorld l) = o)
    (hl' : labelWorld l' = transitionKeyShift.act (k • I.periods o) (labelWorld l))
    (hreg : ∀ ω b, phasedRegistration I b l' ω =
      phasedRegistration I b l (slotShift I o k ω) + (colShift (labelWorld l) k, 0))
    (c : I.Ω → ℝ)
    (hc : ∀ x y : I.Ω, (∀ i, i ∉ Fields.phaseCoordinates (I := I) → x i = y i) → c x = c y)
    (hci : Integrable c (I.Q F)) (hc0 : ∫ ω, c ω ∂I.Q F = 0)
    (hV : (fun ω => Gauges.potential hPF hp hMoment hμ I l (slotShift I o k ω)) =ᵐ[I.Q F]
      fun ω => Gauges.potential hPF hp hMoment hμ I l' ω - c ω)
    (hΔ : ∀ (b : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ),
      (fun ω => Gauges.potential hPF hp hMoment hμ I l (slotShift I o k ω) -
        Gauges.potential hPF hp hMoment hμ I
          (phasedReference I (labelWorld l) b
            (z + (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ))) (slotShift I o k ω))
          (slotShift I o k ω)) =ᵐ[I.Q F]
      fun ω => Gauges.potential hPF hp hMoment hμ I l' ω -
        Gauges.potential hPF hp hMoment hμ I
          (phasedReference I (labelWorld l') b
            (z + (colShift (labelWorld l) k, 0) +
              (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ))) ω) ω) :
    ∀ᵐ ω ∂I.Q F, phasedGauge hPF hp hMoment hμ I l (slotShift I o k ω) =
      phasedGauge hPF hp hMoment hμ I l' ω := by
  have h2 : ∀ᵐ ω ∂I.Q F, ∀ (b : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ),
      Access.signedKernel (I.Q F)
          ({i | Gauges.cell I (labelWorld l') b i ∈
            Fields.square (phasedRadius I) (z + (colShift (labelWorld l) k, 0))} ∪
            Fields.phaseCoordinates (I := I))
          (fun ω => Gauges.potential hPF hp hMoment hμ I l (slotShift I o k ω) -
            Gauges.potential hPF hp hMoment hμ I
              (phasedReference I (labelWorld l) b
                (z + (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ))) (slotShift I o k ω))
              (slotShift I o k ω)) ω =
        Access.signedKernel (I.Q F)
          ({i | Gauges.cell I (labelWorld l') b i ∈
            Fields.square (phasedRadius I) (z + (colShift (labelWorld l) k, 0))} ∪
            Fields.phaseCoordinates (I := I))
          (fun ω => Gauges.potential hPF hp hMoment hμ I l' ω -
            Gauges.potential hPF hp hMoment hμ I
              (phasedReference I (labelWorld l') b
                (z + (colShift (labelWorld l) k, 0) +
                  (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ))) ω) ω) ω :=
    ae_all_iff.mpr fun b => ae_all_iff.mpr fun z => ae_signedKernel_congr I _ (hΔ b z)
  have h3 : ∀ᵐ ω ∂I.Q F, ∀ (b : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ),
      Access.signedKernel (I.Q F) (Fields.phaseCoordinates (I := I))
          (fun ω => Gauges.potential hPF hp hMoment hμ I l (slotShift I o k ω) -
            Gauges.potential hPF hp hMoment hμ I
              (phasedReference I (labelWorld l) b
                (z + (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ))) (slotShift I o k ω))
              (slotShift I o k ω)) ω =
        Access.signedKernel (I.Q F) (Fields.phaseCoordinates (I := I))
          (fun ω => Gauges.potential hPF hp hMoment hμ I l' ω -
            Gauges.potential hPF hp hMoment hμ I
              (phasedReference I (labelWorld l') b
                (z + (colShift (labelWorld l) k, 0) +
                  (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ))) ω) ω) ω :=
    ae_all_iff.mpr fun b => ae_all_iff.mpr fun z => ae_signedKernel_congr I _ (hΔ b z)
  filter_upwards [ae_signedKernel_congr I (Fields.phaseCoordinates (I := I)) hV, h2, h3]
    with ω h1 h2 h3
  simp only [phasedGauge]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hreg ω b, signedKernel_slotShift hPF I o k, signedKernel_slotShift hPF I o k,
    signedKernel_slotShift hPF I o k, phaseCoordinates_coordShift,
    window_slotShift I o k (labelWorld l) hw b (phasedRadius I), ← hl']
  rw [h1, signedKernel_phase_sub I _ c hc hci hc0 ω, h2, h3]

/-- **Covariance of a marked wall gauge under the slot shift.** -/
theorem ae_markedGauge_slotShift (I : Run P p S) (o : Fin 2) (k : ℤ) (w : WorldKey)
    (hw : Gauges.orientation w = o) (j K : ℤ) :
    ∀ᵐ ω ∂I.Q F, phasedMarkedGauge hPF hp hMoment hμ I w j (slotShift I o k ω) K =
      phasedMarkedGauge hPF hp hMoment hμ I (transitionKeyShift.act (k • I.periods o) w) (j + k)
        ω K := by
  have hpot : ∀ ω, CalGood hPF hp hMoment hμ I (transitionKeyShift.act (k • I.periods o) w) ω →
      ∀ J K' : ℤ,
      Gauges.potential hPF hp hMoment hμ I (w, Gauges.wallCopy I w J, K', 0) (slotShift I o k ω) =
        Gauges.potential hPF hp hMoment hμ I (transitionKeyShift.act (k • I.periods o) w,
          Gauges.wallCopy I (transitionKeyShift.act (k • I.periods o) w) (J + k), K', 0) ω -
          calIncrement hPF hp hMoment hμ I (transitionKeyShift.act (k • I.periods o) w)
            (k • I.periods o) ω := by
    intro ω hω J K'
    exact potential_shift hPF hp hMoment hμ I (l := (w, Gauges.wallCopy I w J, K', 0))
      (l' := (transitionKeyShift.act (k • I.periods o) w,
        Gauges.wallCopy I (transitionKeyShift.act (k • I.periods o) w) (J + k), K', 0))
      (k • I.periods o) (environment_slotShift' I o k w hw ω) (anchor_wall_slotShift I o k w hw J K' ω)
      hω
  unfold phasedMarkedGauge
  refine ae_phasedGauge_shift hPF hp hMoment hμ I o k (w, Gauges.wallCopy I w j, K, 0)
    (transitionKeyShift.act (k • I.periods o) w,
      Gauges.wallCopy I (transitionKeyShift.act (k • I.periods o) w) (j + k), K, 0) hw rfl ?_
    (calIncrement hPF hp hMoment hμ I (transitionKeyShift.act (k • I.periods o) w) (k • I.periods o))
    (calIncrement_phaseFree hPF hp hMoment hμ I _ _)
    (integrable_calIncrement hPF hp hMoment hμ I _ _)
    (integral_calIncrement hPF hp hMoment hμ I _ _) ?_ ?_
  · intro ω b
    exact phasedRegistration_shift I o k (l := (w, Gauges.wallCopy I w j, K, 0))
      (l' := (transitionKeyShift.act (k • I.periods o) w,
        Gauges.wallCopy I (transitionKeyShift.act (k • I.periods o) w) (j + k), K, 0))
      hw rfl (nominalPoint_wall_slotShift I o k w hw j K ω) b
  · filter_upwards [ae_calGood hPF hp hMoment hμ I (transitionKeyShift.act (k • I.periods o) w)]
      with ω hω
    exact hpot ω hω j K
  · intro b z
    filter_upwards [ae_calGood hPF hp hMoment hμ I (transitionKeyShift.act (k • I.periods o) w)]
      with ω hω
    obtain ⟨J, K', h1, h2⟩ := phasedReference_slotShift I o k w hw b
      (z + (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ))) ω
    simp only [labelWorld]
    rw [h1, hpot ω hω j K, hpot ω hω J K',
      show z + (colShift w k, 0) + (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ)) =
        z + (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ)) + (colShift w k, 0) by abel, h2]
    ring

/-- **Covariance of the spare gauge under the slot shift.** -/
theorem ae_spareGauge_slotShift (I : Run P p S) (hI : Side I) (o : Fin 2) (k K : ℤ) :
    ∀ᵐ ω ∂I.Q F, spareGauge hPF hp hMoment hμ I o K (slotShift I o k ω) =
      spareGauge hPF hp hMoment hμ I o (K + k) ω := by
  have hsk : transitionKeyShift.act (k • I.periods o) (spareComparisonKey o) = spareComparisonKey o :=
    keyShift_fixed _ (by decide) o 0 _
  have hwo : Gauges.orientation (spareComparisonKey o) = o := Gauges.orientation_worldKey _ _ _
  have hwall : ∀ ω, CalGood hPF hp hMoment hμ I (spareComparisonKey o) ω → ∀ J K' : ℤ,
      Gauges.potential hPF hp hMoment hμ I (spareComparisonKey o, Gauges.wallCopy I (spareComparisonKey o) J, K', 0)
          (slotShift I o k ω) =
        Gauges.potential hPF hp hMoment hμ I
          (spareComparisonKey o, Gauges.wallCopy I (spareComparisonKey o) (J + k), K', 0) ω -
          calIncrement hPF hp hMoment hμ I (spareComparisonKey o) (k • I.periods o) ω := by
    intro ω hω J K'
    have hω' : CalGood hPF hp hMoment hμ I (transitionKeyShift.act (k • I.periods o) (spareComparisonKey o))
        ω := by
      rw [hsk]; exact hω
    have h := potential_shift hPF hp hMoment hμ I (l := (spareComparisonKey o, Gauges.wallCopy I (spareComparisonKey o) J, K', 0))
      (l' := (transitionKeyShift.act (k • I.periods o) (spareComparisonKey o),
        Gauges.wallCopy I (transitionKeyShift.act (k • I.periods o) (spareComparisonKey o)) (J + k), K', 0))
      (k • I.periods o) (environment_slotShift' I o k (spareComparisonKey o) hwo ω)
      (anchor_wall_slotShift I o k (spareComparisonKey o) hwo J K' ω) hω'
    simp only [labelWorld] at h
    rw [hsk] at h
    exact h
  unfold spareGauge
  refine ae_phasedGauge_shift hPF hp hMoment hμ I o k (spareComparisonKey o, spareCopy I o, K, 0)
    (spareComparisonKey o, spareCopy I o, K + k, 0) hwo hsk.symm ?_
    (calIncrement hPF hp hMoment hμ I (spareComparisonKey o) (k • I.periods o))
    (calIncrement_phaseFree hPF hp hMoment hμ I _ _)
    (integrable_calIncrement hPF hp hMoment hμ I _ _)
    (integral_calIncrement hPF hp hMoment hμ I _ _) ?_ ?_
  · intro ω b
    exact phasedRegistration_shift I o k (l := (spareComparisonKey o, spareCopy I o, K, 0))
      (l' := (spareComparisonKey o, spareCopy I o, K + k, 0)) hwo hsk.symm
      (nominalPoint_spare_slotShift I o k K ω) b
  · filter_upwards [ae_calGood hPF hp hMoment hμ I (spareComparisonKey o),
      ae_road_slotShift_eq hPF S I o k] with ω hω hroad
    exact potential_shift hPF hp hMoment hμ I (l := (spareComparisonKey o, spareCopy I o, K, 0))
      (l' := (spareComparisonKey o, spareCopy I o, K + k, 0)) (k • I.periods o)
      (spareEnvironment_slotShift I o k ω) (anchor_spare_slotShift I hI o k ω hroad.2 K) hω
  · intro b z
    filter_upwards [ae_calGood hPF hp hMoment hμ I (spareComparisonKey o),
      ae_road_slotShift_eq hPF S I o k] with ω hω hroad
    have hV := potential_shift hPF hp hMoment hμ I (l := (spareComparisonKey o, spareCopy I o, K, 0))
      (l' := (spareComparisonKey o, spareCopy I o, K + k, 0)) (k • I.periods o)
      (spareEnvironment_slotShift I o k ω) (anchor_spare_slotShift I hI o k ω hroad.2 K) hω
    obtain ⟨J, K', h1, h2⟩ := phasedReference_slotShift I o k (spareComparisonKey o) hwo b
      (z + (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ))) ω
    rw [hsk] at h2
    simp only [labelWorld] at hV ⊢
    rw [h1, hV, hwall ω hω J K',
      show z + (colShift (spareComparisonKey o) k, 0) + (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ)) =
        z + (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ)) + (colShift (spareComparisonKey o) k, 0) by
        abel, h2]
    ring

/-- **Covariance of the phased gauges under the slot shift.** -/
theorem ae_phasedGauge_slotShift_eq (I : Run P p S) (hI : Side I) (o : Fin 2) (k : ℤ) :
    ∀ᵐ ω ∂I.Q F,
      (∀ w : WorldKey, Gauges.orientation w = o → ∀ j K : ℤ,
        phasedMarkedGauge hPF hp hMoment hμ I w j (slotShift I o k ω) K =
          phasedMarkedGauge hPF hp hMoment hμ I (transitionKeyShift.act (k • I.periods o) w) (j + k)
            ω K) ∧
        ∀ K : ℤ, spareGauge hPF hp hMoment hμ I o K (slotShift I o k ω) =
          spareGauge hPF hp hMoment hμ I o (K + k) ω := by
  have h1 : ∀ᵐ ω ∂I.Q F, ∀ w : WorldKey, ∀ j K : ℤ, Gauges.orientation w = o →
      phasedMarkedGauge hPF hp hMoment hμ I w j (slotShift I o k ω) K =
        phasedMarkedGauge hPF hp hMoment hμ I (transitionKeyShift.act (k • I.periods o) w) (j + k)
          ω K := by
    refine ae_all_iff.mpr fun w => ae_all_iff.mpr fun j => ae_all_iff.mpr fun K => ?_
    by_cases hw : Gauges.orientation w = o
    · filter_upwards [ae_markedGauge_slotShift hPF hp hMoment hμ I o k w hw j K] with ω h _
      exact h
    · exact Filter.Eventually.of_forall fun ω h => absurd h hw
  have h2 : ∀ᵐ ω ∂I.Q F, ∀ K : ℤ, spareGauge hPF hp hMoment hμ I o K (slotShift I o k ω) =
      spareGauge hPF hp hMoment hμ I o (K + k) ω :=
    ae_all_iff.mpr fun K => ae_spareGauge_slotShift hPF hp hMoment hμ I hI o k K
  filter_upwards [h1, h2] with ω h1 h2
  exact ⟨fun w hw j K => h1 w j K hw, h2⟩

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement
