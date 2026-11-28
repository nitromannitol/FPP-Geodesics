/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Improvement.Side
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.Family
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Measurability
public import AhlbergHoffman.Strict.R415.Recipes.Primary.Measurable

/-! # Measurability of the aligned slot fields

Every road, environment and label potential of the shared realization is measurable
(`Recipes.Integrator.measurable_road`, `measurable_potential`). Data depending on the sample only
through the phases (displacements, wall heights, phased registrations and the reference's marked
cut) take countably many values and are measurable by countable selection. The phased gauge is a
finite average of product kernels of measurable functions, with its window selected by the
phased registration. The phased link infimum differs from `Links.infimum` by a term independent of
the crossing (the two center-gauge corrections), so it is the same countable code minimum, shifted
(`Recipes.Integrator.LinkCoding`). The generic composition lemmas are those of
`Recipes/Primary/Measurable.lean`; the rest follows the same file with the phased gauge in place of
the old one.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary

open Integrator Recipes Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Phase-selected data, roads and meetings -/

theorem measurable_displacement (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize) :
    Measurable (Gauges.displacement I r) :=
  (measurable_of_countable (fun b : Fin (I.plan.phaseSize : ℕ) => Gauges.nominalOrigin I r +
    Gauges.offsetVector I (I.periods (Gauges.copyOrientation I r)) b)).comp
    (Gauges.measurable_phase I r)

/-- Any function of a copy's actual displacement is measurable. -/
theorem measurable_of_displacement (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize)
    {β : Type*} [MeasurableSpace β] (f : ℤ × ℤ → β) :
    Measurable (fun ω => f (Gauges.displacement I r ω)) :=
  (measurable_of_countable f).comp (measurable_displacement I r)

theorem measurable_intCast {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℤ} (hf : Measurable f) :
    Measurable (fun ω => (f ω : ℝ)) :=
  (measurable_of_countable (fun k : ℤ => (k : ℝ))).comp hf

theorem measurable_env (I : Run P p S) (w : WorldKey) : Measurable (Gauges.environment I w) :=
  World.measurable_environment _ _

theorem measurable_wall (I : Run P p S) (w : WorldKey) (j : ℤ) :
    Measurable (Links.wall I w j) :=
  Recipes.Integrator.measurable_road I w _

theorem measurable_baselineRoad (I : Run P p S) (o : Fin 2) : Measurable (baselineRoad I o) :=
  Recipes.Integrator.measurable_road I _ _

theorem measurable_spareRoad (I : Run P p S) (o : Fin 2) : Measurable (spareRoad I o) :=
  Recipes.Integrator.measurable_road I _ _

theorem measurable_wallHeight (I : Run P p S) (w : WorldKey) (j : ℤ) :
    Measurable (wallHeight I w j) :=
  measurable_of_displacement I _ (fun d => (Links.coordinates I w (toPlane d)).2)

theorem measurable_center (I : Run P p S) (w : WorldKey) (j : ℤ) (y : ℝ) :
    Measurable (Links.center I w j y) :=
  P1.measurable_cutParameter.comp ((measurable_wall I w j).prodMk
    (measurable_const.sub (measurable_of_displacement I (Gauges.wallCopy I w j)
      (fun d => (Links.coordinates I w (toPlane d)).2))))

theorem measurable_wallMeeting (I : Run P p S) (w : WorldKey) {R : I.Ω → ParametrizedWalk}
    (hR : Measurable R) (t₀ h₀ : ℝ) (j : ℤ) :
    Measurable (fun ω => wallMeeting I w (R ω) t₀ h₀ j ω) :=
  Recipes.Primary.measurable_meetPair hR (measurable_wall I w j) measurable_const measurable_const
    ((measurable_const.sub (measurable_wallHeight I w j)).sub measurable_const)
    ((measurable_const.sub (measurable_wallHeight I w j)).add measurable_const)

theorem measurable_cutPair (I : Run P p S) (o : Fin 2) (i : ℤ) : Measurable (cutPair I o i) :=
  measurable_wallMeeting I _ (measurable_baselineRoad I o) _ _ i

theorem measurable_cutPair_fst (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Measurable (fun ω => ((cutPair I o i ω).1 : ℝ)) :=
  measurable_intCast (measurable_cutPair I o i).fst

theorem measurable_cutPair_snd (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Measurable (fun ω => ((cutPair I o i ω).2 : ℝ)) :=
  measurable_intCast (measurable_cutPair I o i).snd

theorem measurable_transitionMeeting (I : Run P p S) (o side : Fin 2) (i : ℤ)
    {R : I.Ω → ParametrizedWalk} (hR : Measurable R) (lift : ℝ) (j : ℤ) :
    Measurable (fun ω => transitionMeeting I o side i (R ω) lift j ω) :=
  measurable_wallMeeting I _ hR _ _ j

theorem measurable_spareCut (I : Run P p S) (o : Fin 2) (k : ℤ) :
    Measurable (spareCut I o k) :=
  P1.measurable_cutParameter.comp ((measurable_spareRoad I o).prodMk measurable_const)

theorem measurable_baselineCost (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Measurable (baselineCost I o i) :=
  Recipes.Primary.measurable_rawOccurrenceCost I.f.h (measurable_env I _)
    (measurable_baselineRoad I o) (measurable_cutPair_fst I o i)
    (measurable_cutPair_fst I o (i + 1))

/-! ### The phased gauge -/

theorem measurable_phasedRegistration (I : Run P p S) (a : Fin (I.plan.phaseSize : ℕ))
    (l : I.Λ) : Measurable (phasedRegistration I a l) :=
  measurable_of_displacement I l.2.1 (fun d =>
    ((⌈(Gauges.meshPoint I (labelWorld l)
        (toPlane (d + l.2.2.1 • I.periods (Gauges.copyOrientation I l.2.1)))).1 - 1/2⌉,
      ⌈(Gauges.meshPoint I (labelWorld l)
        (toPlane (d + l.2.2.1 • I.periods (Gauges.copyOrientation I l.2.1)))).2 -
          Gauges.phaseFraction I a - 1/2⌉) : ℤ × ℤ))

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem measurable_kernel (I : Run P p S) (A : Set I.Coord) {f : I.Ω → ℝ} (hf : Measurable f) :
    Measurable (Access.signedKernel (I.Q F) A f) :=
  (Access.measurable_signedKernel _ A hf).mono (Access.coordinateObservation_le A) le_rfl

/-- The potential of the phased reference label of a fixed mesh index. -/
theorem measurable_referencePotential (I : Run P p S) (w : WorldKey)
    (a : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ) :
    Measurable (fun ω =>
      Gauges.potential hPF hp hMoment hμ I (phasedReference I w a z ω) ω) := by
  have hk : Measurable (fun ω => ⌈(z.2 : ℝ) + Gauges.phaseFraction I a -
      (Gauges.meshPoint I w (toPlane (Gauges.displacement I
        (Gauges.wallCopy I w (z.1 + Gauges.absoluteStartColumn I w)) ω))).2 - 1/2⌉) :=
    measurable_of_displacement I _ (fun d => ⌈(z.2 : ℝ) + Gauges.phaseFraction I a -
      (Gauges.meshPoint I w (toPlane d)).2 - 1/2⌉)
  exact Recipes.Primary.measurable_select hk
    (F := fun k ω => Gauges.potential hPF hp hMoment hμ I
      (w, Gauges.wallCopy I w (z.1 + Gauges.absoluteStartColumn I w), k, 0) ω)
    (fun k => Recipes.Integrator.measurable_potential hPF hp hMoment hμ I _)

/-- The phased gauge of every label is measurable. -/
theorem measurable_phasedGauge (I : Run P p S) (l : I.Λ) :
    Measurable (phasedGauge hPF hp hMoment hμ I l) := by
  have hV := Recipes.Integrator.measurable_potential hPF hp hMoment hμ I
  unfold phasedGauge
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro a _
  have key : ∀ z : ℤ × ℤ, Measurable (fun ω =>
      Access.signedKernel (I.Q F) (Fields.phaseCoordinates (I := I))
          (Gauges.potential hPF hp hMoment hμ I l) ω +
        Access.signedKernel (I.Q F)
          ({i | Gauges.cell I (labelWorld l) a i ∈ Fields.square (phasedRadius I) z} ∪
            Fields.phaseCoordinates (I := I))
          (fun ω' => Gauges.potential hPF hp hMoment hμ I l ω' -
            Gauges.potential hPF hp hMoment hμ I (phasedReference I (labelWorld l) a
              (z + (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ))) ω') ω') ω -
        Access.signedKernel (I.Q F) (Fields.phaseCoordinates (I := I))
          (fun ω' => Gauges.potential hPF hp hMoment hμ I l ω' -
            Gauges.potential hPF hp hMoment hμ I (phasedReference I (labelWorld l) a
              (z + (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ))) ω') ω') ω) := by
    intro z
    have hΔ := (hV l).sub (measurable_referencePotential hPF hp hMoment hμ I (labelWorld l) a
      (z + (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ))))
    exact ((measurable_kernel I _ (hV l)).add (measurable_kernel I _ hΔ)).sub
      (measurable_kernel I _ hΔ)
  exact Recipes.Primary.measurable_select (measurable_phasedRegistration I a l) key

theorem measurable_phasedMarkedGauge (I : Run P p S) (w : WorldKey) (j k : ℤ) :
    Measurable (fun ω => phasedMarkedGauge hPF hp hMoment hμ I w j ω k) :=
  measurable_phasedGauge hPF hp hMoment hμ I _

theorem measurable_phasedInterpolatedGauge (I : Run P p S) (w : WorldKey) (j : ℤ)
    {u : I.Ω → ℝ} (hu : Measurable u) :
    Measurable (fun ω => phasedInterpolatedGauge hPF hp hMoment hμ I w j ω (u ω)) :=
  Recipes.Primary.measurable_interpolatedGauge I.f.h (measurable_env I w) (measurable_wall I w j)
    (fun k => measurable_phasedMarkedGauge hPF hp hMoment hμ I w j k) hu

theorem measurable_linksInterpolatedGauge (I : Run P p S) (w : WorldKey) (j : ℤ)
    {u : I.Ω → ℝ} (hu : Measurable u) :
    Measurable (fun ω => Links.interpolatedGauge hPF hp hMoment hμ I w j ω (u ω)) :=
  Recipes.Primary.measurable_interpolatedGauge I.f.h (measurable_env I w) (measurable_wall I w j)
    (fun _ => Recipes.Integrator.measurable_gauge hPF hp hMoment hμ I _) hu

/-! ### The phased link infimum -/

/-- The phased crossing cost is `Links.cost` plus a term that does not depend on the crossing. -/
theorem phasedCost_eq (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (c : Links.Crossing I w j row ω) :
    phasedCost hPF hp hMoment hμ I w j row ω c = Links.cost hPF hp hMoment hμ I w j row ω c +
      ((phasedInterpolatedGauge hPF hp hMoment hμ I w j ω (Links.center I w j row ω) -
          Links.interpolatedGauge hPF hp hMoment hμ I w j ω (Links.center I w j row ω)) -
        (phasedInterpolatedGauge hPF hp hMoment hμ I w (j + 1) ω
            (Links.center I w (j + 1) row ω) -
          Links.interpolatedGauge hPF hp hMoment hμ I w (j + 1) ω
            (Links.center I w (j + 1) row ω))) := by
  unfold phasedCost Links.cost
  ring

/-- The real phased infimum is measurable, through the countable crossing codes. -/
theorem measurable_toReal_phasedInfimum (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) :
    Measurable (fun ω => (phasedInfimum hPF hp hMoment hμ I w j row ω).toReal) := by
  set D : I.Ω → ℝ := fun ω =>
    (phasedInterpolatedGauge hPF hp hMoment hμ I w j ω (Links.center I w j row ω) -
        Links.interpolatedGauge hPF hp hMoment hμ I w j ω (Links.center I w j row ω)) -
      (phasedInterpolatedGauge hPF hp hMoment hμ I w (j + 1) ω
          (Links.center I w (j + 1) row ω) -
        Links.interpolatedGauge hPF hp hMoment hμ I w (j + 1) ω
          (Links.center I w (j + 1) row ω)) with hDdef
  have hD : Measurable D :=
    ((measurable_phasedInterpolatedGauge hPF hp hMoment hμ I w j (measurable_center I w j row)).sub
      (measurable_linksInterpolatedGauge hPF hp hMoment hμ I w j
        (measurable_center I w j row))).sub
    ((measurable_phasedInterpolatedGauge hPF hp hMoment hμ I w (j + 1)
        (measurable_center I w (j + 1) row)).sub
      (measurable_linksInterpolatedGauge hPF hp hMoment hμ I w (j + 1)
        (measurable_center I w (j + 1) row)))
  have heq : ∀ ω, phasedInfimum hPF hp hMoment hμ I w j row ω =
      ⨅ q : Recipes.Integrator.LinkCoding.Code,
        if Recipes.Integrator.LinkCoding.eligible I w j row ω q then
          ((Recipes.Integrator.LinkCoding.value hPF hp hMoment hμ I w j row q ω + D ω : ℝ) :
            EReal)
        else ⊤ := by
    intro ω
    apply le_antisymm
    · apply le_iInf
      intro q
      split_ifs with hq
      · refine (iInf_le (fun c => (phasedCost hPF hp hMoment hμ I w j row ω c : EReal))
          (Recipes.Integrator.LinkCoding.realizeCode hPF hp hMoment hμ I w j row ω
            ⟨q, hq⟩)).trans_eq ?_
        rw [phasedCost_eq, ← Recipes.Integrator.LinkCoding.value_eq_cost_realizeCode]
      · exact le_top
    · apply le_iInf
      intro c
      obtain ⟨q, hq⟩ := Recipes.Integrator.LinkCoding.cover hPF hp hMoment hμ I w j row ω c
      refine (iInf_le _ q.val).trans ?_
      rw [ite_eq_left q.property, phasedCost_eq]
      exact EReal.coe_le_coe_iff.mpr (by linarith)
  have hm : Measurable (fun ω => ⨅ q : Recipes.Integrator.LinkCoding.Code,
      if Recipes.Integrator.LinkCoding.eligible I w j row ω q then
        ((Recipes.Integrator.LinkCoding.value hPF hp hMoment hμ I w j row q ω + D ω : ℝ) : EReal)
      else ⊤) :=
    Measurable.iInf fun q => Measurable.ite
      (Recipes.Integrator.LinkCoding.measurableSet_eligible I w j row q)
      (measurable_coe_real_ereal.comp
        ((Recipes.Integrator.LinkCoding.measurable_value hPF hp hMoment hμ I w j row q).add hD))
      measurable_const
  have hfun : (fun ω => (phasedInfimum hPF hp hMoment hμ I w j row ω).toReal) =
      fun ω => (⨅ q : Recipes.Integrator.LinkCoding.Code,
        if Recipes.Integrator.LinkCoding.eligible I w j row ω q then
          ((Recipes.Integrator.LinkCoding.value hPF hp hMoment hμ I w j row q ω + D ω : ℝ) :
            EReal)
        else ⊤).toReal := by
    funext ω
    rw [heq ω]
  rw [hfun]
  exact measurable_ereal_toReal.comp hm

/-! ### The aligned slot fields -/

theorem measurable_cutGauge (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Measurable (cutGauge hPF hp hMoment hμ I o i) :=
  measurable_phasedInterpolatedGauge hPF hp hMoment hμ I _ i (measurable_cutPair_snd I o i)

theorem measurable_baseline (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Measurable (baseline hPF hp hMoment hμ I o i) :=
  (((measurable_baselineCost I o i).sub
    (measurable_cutGauge hPF hp hMoment hμ I o (i + 1))).add
    (measurable_cutGauge hPF hp hMoment hμ I o i)).div_const _

theorem measurable_residualArms (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Measurable (residualArms hPF hp hMoment hμ I o i) :=
  (Recipes.Primary.measurable_correctedOccurrenceCost I.f.h (measurable_env I _)
    (measurable_wall I _ i) (fun k => measurable_phasedMarkedGauge hPF hp hMoment hμ I _ i k)
    (measurable_cutPair_snd I o i) (measurable_center I _ i _)).add
  (Recipes.Primary.measurable_correctedOccurrenceCost I.f.h (measurable_env I _)
    (measurable_wall I _ (i + 1))
    (fun k => measurable_phasedMarkedGauge hPF hp hMoment hμ I _ (i + 1) k)
    (measurable_center I _ (i + 1) _) (measurable_cutPair_snd I o (i + 1)))

theorem measurable_error (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Measurable (error hPF hp hMoment hμ I o i) :=
  (measurable_residualArms hPF hp hMoment hμ I o i).div_const _

theorem measurable_spareGauge (I : Run P p S) (o : Fin 2) (k : ℤ) :
    Measurable (spareGauge hPF hp hMoment hμ I o k) :=
  measurable_phasedGauge hPF hp hMoment hμ I _

theorem measurable_spare (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Measurable (spare hPF hp hMoment hμ I o i) :=
  (Recipes.Primary.measurable_correctedPeriod I.f.h (measurable_env I _)
    (measurable_spareRoad I o) (fun k => measurable_spareGauge hPF hp hMoment hμ I o k)
    measurable_const).div_const _

theorem measurable_transitionLink (I : Run P p S) (o side : Fin 2) (i j : ℤ) :
    Measurable (transitionLink hPF hp hMoment hμ I o side i j) :=
  measurable_toReal_phasedInfimum hPF hp hMoment hμ I _ j _

theorem measurable_transitionCenterGauge (I : Run P p S) (o side : Fin 2) (i j : ℤ) (y : ℝ) :
    Measurable (transitionCenterGauge hPF hp hMoment hμ I o side i j y) :=
  measurable_phasedInterpolatedGauge hPF hp hMoment hμ I _ j (measurable_center I _ j y)

theorem measurable_chainEnds (I : Run P p S) (o side : Fin 2) (i : ℤ) {first last : I.Ω → ℤ}
    (hf : Measurable first) (hl : Measurable last) :
    Measurable (fun ω => chainEnds hPF hp hMoment hμ I o side i (first ω) (last ω) ω) :=
  (((Recipes.Primary.measurable_rawOccurrenceCost I.f.h (measurable_env I _)
      (measurable_wall I _ _) (measurable_intCast hf) (measurable_center I _ _ _)).sub
    (measurable_transitionCenterGauge hPF hp hMoment hμ I o side i _ _)).add
    (measurable_transitionCenterGauge hPF hp hMoment hμ I o side i _ _)).add
  (Recipes.Primary.measurable_rawOccurrenceCost I.f.h (measurable_env I _)
    (measurable_wall I _ _) (measurable_center I _ _ _) (measurable_intCast hl))

theorem measurable_chainInterior (I : Run P p S) (o side : Fin 2) (i : ℤ) :
    Measurable (chainInterior hPF hp hMoment hμ I o side i) :=
  (Finset.measurable_sum _ fun _ _ => measurable_transitionLink hPF hp hMoment hμ I o side i _).add
    (Finset.measurable_sum _ fun _ _ =>
      Recipes.Primary.measurable_correctedOccurrenceCost I.f.h (measurable_env I _)
        (measurable_wall I _ _) (fun k => measurable_phasedMarkedGauge hPF hp hMoment hμ I _ _ k)
        (measurable_center I _ _ _) (measurable_center I _ _ _))

theorem measurable_incomingRaw (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Measurable (incomingRaw hPF hp hMoment hμ I o i) :=
  (((Recipes.Primary.measurable_rawOccurrenceCost I.f.h (measurable_env I _)
      (measurable_baselineRoad I o) (measurable_cutPair_fst I o i)
      (measurable_intCast (measurable_transitionMeeting I o 0 i
        (measurable_baselineRoad I o) 0 (i + 1)).fst)).add
    (measurable_chainEnds hPF hp hMoment hμ I o 0 i
      (measurable_transitionMeeting I o 0 i (measurable_baselineRoad I o) 0 (i + 1)).snd
      (measurable_transitionMeeting I o 0 i (measurable_spareRoad I o) _ (i + 63)).snd)).add
    (measurable_chainInterior hPF hp hMoment hμ I o 0 i)).add
  (Recipes.Primary.measurable_rawOccurrenceCost I.f.h (measurable_env I _)
    (measurable_spareRoad I o)
    (measurable_intCast (measurable_transitionMeeting I o 0 i
      (measurable_spareRoad I o) _ (i + 63)).fst)
    (measurable_spareCut I o (i + 64)))

theorem measurable_outgoingRaw (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Measurable (outgoingRaw hPF hp hMoment hμ I o i) :=
  (((Recipes.Primary.measurable_rawOccurrenceCost I.f.h (measurable_env I _)
      (measurable_spareRoad I o) (measurable_spareCut I o (i - 63))
      (measurable_intCast (measurable_transitionMeeting I o 1 i
        (measurable_spareRoad I o) _ (i - 62)).fst)).add
    (measurable_chainEnds hPF hp hMoment hμ I o 1 i
      (measurable_transitionMeeting I o 1 i (measurable_spareRoad I o) _ (i - 62)).snd
      (measurable_transitionMeeting I o 1 i (measurable_baselineRoad I o) 0 i).snd)).add
    (measurable_chainInterior hPF hp hMoment hμ I o 1 i)).add
  (Recipes.Primary.measurable_rawOccurrenceCost I.f.h (measurable_env I _)
    (measurable_baselineRoad I o)
    (measurable_intCast (measurable_transitionMeeting I o 1 i
      (measurable_baselineRoad I o) 0 i).fst)
    (measurable_cutPair_fst I o (i + 1)))

theorem measurable_transition (I : Run P p S) (o side : Fin 2) (i : ℤ) :
    Measurable (transition hPF hp hMoment hμ I o side i) :=
  Measurable.ite (MeasurableSet.const _)
    ((((measurable_incomingRaw hPF hp hMoment hμ I o i).sub
      (measurable_spareGauge hPF hp hMoment hμ I o (i + 64))).add
      (measurable_cutGauge hPF hp hMoment hμ I o i)).div_const _)
    ((((measurable_outgoingRaw hPF hp hMoment hμ I o i).sub
      (measurable_cutGauge hPF hp hMoment hμ I o (i + 1))).add
      (measurable_spareGauge hPF hp hMoment hμ I o (i - 63))).div_const _)

/-- **I7.** Every aligned slot field is measurable. -/
theorem measurable_fields (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Measurable (baseline hPF hp hMoment hμ I o i) ∧ Measurable (error hPF hp hMoment hμ I o i) ∧
      Measurable (cutGauge hPF hp hMoment hμ I o i) ∧
      Measurable (spare hPF hp hMoment hμ I o i) ∧
      (∀ side, Measurable (transition hPF hp hMoment hμ I o side i)) ∧
      ∀ side j, Measurable (transitionLink hPF hp hMoment hμ I o side i j) :=
  ⟨measurable_baseline hPF hp hMoment hμ I o i, measurable_error hPF hp hMoment hμ I o i,
    measurable_cutGauge hPF hp hMoment hμ I o i, measurable_spare hPF hp hMoment hμ I o i,
    fun side => measurable_transition hPF hp hMoment hμ I o side i,
    fun side j => measurable_transitionLink hPF hp hMoment hμ I o side i j⟩

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary
