/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Measurable
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Localized
import Mathlib.MeasureTheory.Function.Floor

/-! # Measurability of the localized fields

The masked environment is a coordinatewise selection of the world, so it is measurable; the
local-fallback meeting is the canonical meeting on its (measurable) meeting event and a measurable
function of two cut parameters off it. The localized link infimum is a countable code minimum:
the `LinkCoding` route problems with the masked environment and the local center gauges in
the objective (`localObjective`; continuity, measurability, the realizing crossing and the cover
are the existing proofs with the environment replaced). The rest is the proof of
`Measurable.lean` with the localized objects.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary

open Integrator Recipes Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### The masked environment and the local meetings -/

theorem measurable_maskedEnvironment (I : Run P p S) (w : WorldKey) (T : Set Edge) :
    Measurable (maskedEnvironment I w T) := by
  refine measurable_pi_iff.mpr fun e => ?_
  by_cases he : e ∈ T
  · simp only [maskedEnvironment, he, ↓reduceIte]
    exact (measurable_pi_apply e).comp (measurable_env I w)
  · simp only [maskedEnvironment, he, ↓reduceIte]
    exact measurable_const

theorem localMeetPair_eq_ite (R W : ParametrizedWalk) (a b c d : ℝ) :
    localMeetPair R W a b c d = if ∃ i j, P1.windowMeeting a b c d (R, W) i j then
      Recipes.Primary.meetPair R W a b c d
    else (⌈cutParameter R ((a + b) / 2)⌉, ⌈cutParameter W ((c + d) / 2)⌉) := by
  unfold localMeetPair Recipes.Primary.meetPair
  split_ifs <;> rfl

theorem measurable_localMeetPair {Ω : Type*} [MeasurableSpace Ω] {R W : Ω → ParametrizedWalk}
    (hR : Measurable R) (hW : Measurable W) {a b c d : Ω → ℝ} (ha : Measurable a)
    (hb : Measurable b) (hc : Measurable c) (hd : Measurable d) :
    Measurable (fun ω => localMeetPair (R ω) (W ω) (a ω) (b ω) (c ω) (d ω)) := by
  have hex : MeasurableSet
      {ω | ∃ i j, P1.windowMeeting (a ω) (b ω) (c ω) (d ω) (R ω, W ω) i j} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
      Recipes.Primary.measurableSet_windowMeeting' hR hW ha hb hc hd i j
  have hfb : Measurable (fun ω => (⌈cutParameter (R ω) ((a ω + b ω) / 2)⌉,
      ⌈cutParameter (W ω) ((c ω + d ω) / 2)⌉)) :=
    (Measurable.comp (Int.measurable_ceil (R := ℝ)) (P1.measurable_cutParameter.comp
      (hR.prodMk ((ha.add hb).div_const 2)))).prodMk
    (Measurable.comp (Int.measurable_ceil (R := ℝ)) (P1.measurable_cutParameter.comp
      (hW.prodMk ((hc.add hd).div_const 2))))
  have hfun : (fun ω => localMeetPair (R ω) (W ω) (a ω) (b ω) (c ω) (d ω)) = fun ω =>
      if ∃ i j, P1.windowMeeting (a ω) (b ω) (c ω) (d ω) (R ω, W ω) i j then
        Recipes.Primary.meetPair (R ω) (W ω) (a ω) (b ω) (c ω) (d ω)
      else (⌈cutParameter (R ω) ((a ω + b ω) / 2)⌉, ⌈cutParameter (W ω) ((c ω + d ω) / 2)⌉) :=
    funext fun ω => localMeetPair_eq_ite _ _ _ _ _ _
  rw [hfun]
  exact Measurable.ite hex (Recipes.Primary.measurable_meetPair hR hW ha hb hc hd) hfb

theorem measurable_localWallMeeting (I : Run P p S) (w : WorldKey) {R : I.Ω → ParametrizedWalk}
    (hR : Measurable R) (t₀ h₀ : ℝ) (j : ℤ) :
    Measurable (fun ω => localWallMeeting I w (R ω) t₀ h₀ j ω) :=
  measurable_localMeetPair hR (measurable_wall I w j) measurable_const measurable_const
    ((measurable_const.sub (measurable_wallHeight I w j)).sub measurable_const)
    ((measurable_const.sub (measurable_wallHeight I w j)).add measurable_const)

theorem measurable_localCutPair (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Measurable (localCutPair I o i) :=
  measurable_localWallMeeting I _ (measurable_baselineRoad I o) _ _ i

theorem measurable_localCutPair_fst (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Measurable (fun ω => ((localCutPair I o i ω).1 : ℝ)) :=
  measurable_intCast (measurable_localCutPair I o i).fst

theorem measurable_localCutPair_snd (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Measurable (fun ω => ((localCutPair I o i ω).2 : ℝ)) :=
  measurable_intCast (measurable_localCutPair I o i).snd

/-- The evaluation point of the localized cut gauge is measurable: the meeting event is measurable,
the canonical occurrence and the real parameter at the window centre are. -/
theorem measurable_localCutPoint (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Measurable (localCutPoint I o i) := by
  have hc : Measurable (cutWallLevel I o i) :=
    measurable_const.sub (measurable_wallHeight I _ i)
  have hex : MeasurableSet {ω | CutMeets I o i ω} := by
    simp only [CutMeets, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
      Recipes.Primary.measurableSet_windowMeeting' (measurable_baselineRoad I o)
        (measurable_wall I _ i) measurable_const measurable_const
        (hc.sub measurable_const) (hc.add measurable_const) a b
  have hfb : Measurable (fun ω =>
      cutParameter (Links.wall I (primaryKey o) i ω) (cutWallLevel I o i ω)) :=
    P1.measurable_cutParameter.comp ((measurable_wall I _ i).prodMk hc)
  exact Measurable.ite hex (measurable_localCutPair_snd I o i) hfb

theorem measurable_localTransitionMeeting (I : Run P p S) (o side : Fin 2) (i : ℤ)
    {R : I.Ω → ParametrizedWalk} (hR : Measurable R) (lift : ℝ) (j : ℤ) :
    Measurable (fun ω => localTransitionMeeting I o side i (R ω) lift j ω) :=
  measurable_localWallMeeting I _ hR _ _ j

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem measurable_localInterpolatedGauge (I : Run P p S) (w : WorldKey) (j : ℤ) (T : Set Edge)
    {u : I.Ω → ℝ} (hu : Measurable u) :
    Measurable (fun ω => localInterpolatedGauge hPF hp hMoment hμ I w j T ω (u ω)) :=
  Recipes.Primary.measurable_interpolatedGauge I.f.h (measurable_maskedEnvironment I w T)
    (measurable_wall I w j) (fun k => measurable_phasedMarkedGauge hPF hp hMoment hμ I w j k) hu

/-! ### The localized link infimum as a countable code minimum -/

/-- The localized cost of the route problem of a code at fractions `t`: `LinkCoding.objective`
with the masked environment and the local center gauges. -/
def localObjective (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ)
    (q : Recipes.Integrator.LinkCoding.Code) (ω : I.Ω)
    (t : Recipes.Integrator.LinkCoding.Fractions q) : ℝ :=
  P2.rawOccurrenceCost I.f.h (maskedEnvironment I w (linkBox I w j row) ω) (Links.wall I w j ω)
      (Links.center I w j row ω) (Recipes.Integrator.LinkCoding.leftOccurrence q t) +
    ((((Recipes.Integrator.LinkCoding.steps q t).map
        (fun s => s.cost (maskedEnvironment I w (linkBox I w j row) ω))).sum : ℝ≥0) -
      I.f.h (walkPoint (Links.wall I w (j + 1) ω)
          (Recipes.Integrator.LinkCoding.rightOccurrence q t) -
        walkPoint (Links.wall I w j ω) (Recipes.Integrator.LinkCoding.leftOccurrence q t))) +
    P2.rawOccurrenceCost I.f.h (maskedEnvironment I w (linkBox I w j row) ω)
      (Links.wall I w (j + 1) ω) (Recipes.Integrator.LinkCoding.rightOccurrence q t)
      (Links.center I w (j + 1) row ω) +
    localInterpolatedGauge hPF hp hMoment hμ I w j (linkBox I w j row) ω
      (Links.center I w j row ω) -
    localInterpolatedGauge hPF hp hMoment hμ I w (j + 1) (linkBox I w j row) ω
      (Links.center I w (j + 1) row ω)

theorem continuous_localObjective (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ)
    (q : Recipes.Integrator.LinkCoding.Code) (ω : I.Ω) :
    Continuous (localObjective hPF hp hMoment hμ I w j row q ω) := by
  have hl : Continuous (Recipes.Integrator.LinkCoding.leftOccurrence q) := by
    unfold Recipes.Integrator.LinkCoding.leftOccurrence
    fun_prop
  have hr : Continuous (Recipes.Integrator.LinkCoding.rightOccurrence q) := by
    unfold Recipes.Integrator.LinkCoding.rightOccurrence
    fun_prop
  have hsum : Continuous (fun t : Recipes.Integrator.LinkCoding.Fractions q =>
      ((((Recipes.Integrator.LinkCoding.steps q t).map
        (fun s => s.cost (maskedEnvironment I w (linkBox I w j row) ω))).sum : ℝ≥0) : ℝ)) := by
    simp_rw [Recipes.Integrator.LinkCoding.steps_cost_eq]
    apply continuous_finsetSum
    intro i _
    fun_prop
  have hcL := Recipes.Integrator.LinkCoding.continuous_signedOccurrencePrimitive I.f.h
    (maskedEnvironment I w (linkBox I w j row) ω) (Links.wall I w j ω)
  have hcR := Recipes.Integrator.LinkCoding.continuous_signedOccurrencePrimitive I.f.h
    (maskedEnvironment I w (linkBox I w j row) ω) (Links.wall I w (j + 1) ω)
  have hlin := I.f.h.continuous.comp
    (((Recipes.Integrator.LinkCoding.continuous_walkPoint (Links.wall I w (j + 1) ω)).comp hr).sub
      ((Recipes.Integrator.LinkCoding.continuous_walkPoint (Links.wall I w j ω)).comp hl))
  unfold localObjective P2.rawOccurrenceCost
  exact (((((hcL.comp hl).sub continuous_const).add (hsum.sub hlin)).add
    (continuous_const.sub (hcR.comp hr))).add continuous_const).sub continuous_const

theorem measurable_localObjective (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ)
    (q : Recipes.Integrator.LinkCoding.Code) (t : Recipes.Integrator.LinkCoding.Fractions q) :
    Measurable (fun ω => localObjective hPF hp hMoment hμ I w j row q ω t) := by
  have he := measurable_maskedEnvironment I w (linkBox I w j row)
  have hL := measurable_wall I w j
  have hR := measurable_wall I w (j + 1)
  have hl : Measurable (fun _ : I.Ω => Recipes.Integrator.LinkCoding.leftOccurrence q t) :=
    measurable_const
  have hr : Measurable (fun _ : I.Ω => Recipes.Integrator.LinkCoding.rightOccurrence q t) :=
    measurable_const
  have hsum : Measurable (fun ω : I.Ω =>
      ((((Recipes.Integrator.LinkCoding.steps q t).map
        (fun s => s.cost (maskedEnvironment I w (linkBox I w j row) ω))).sum : ℝ≥0) : ℝ)) := by
    simp_rw [Recipes.Integrator.LinkCoding.steps_cost_eq]
    apply Finset.measurable_sum
    intro i _
    exact measurable_const.mul (measurable_coe_nnreal_real.comp (measurable_pi_iff.mp he _))
  have hlin := (Recipes.Primary.measurable_form_walkPoint I.f.h hR hr).sub
    (Recipes.Primary.measurable_form_walkPoint I.f.h hL hl)
  have hlin' : Measurable (fun ω : I.Ω => I.f.h
      (walkPoint (Links.wall I w (j + 1) ω) (Recipes.Integrator.LinkCoding.rightOccurrence q t) -
        walkPoint (Links.wall I w j ω) (Recipes.Integrator.LinkCoding.leftOccurrence q t))) := by
    simp only [map_sub]
    exact hlin
  exact (((((Recipes.Primary.measurable_rawOccurrenceCost I.f.h he hL
    (measurable_center I w j row) hl).add (hsum.sub hlin')).add
      (Recipes.Primary.measurable_rawOccurrenceCost I.f.h he hR hr
        (measurable_center I w (j + 1) row))).add
        (measurable_localInterpolatedGauge hPF hp hMoment hμ I w j _
          (measurable_center I w j row))).sub
          (measurable_localInterpolatedGauge hPF hp hMoment hμ I w (j + 1) _
            (measurable_center I w (j + 1) row)))

theorem localObjective_eq_cost (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (q : Recipes.Integrator.LinkCoding.Code) (t : Recipes.Integrator.LinkCoding.Fractions q)
    (h : Recipes.Integrator.LinkCoding.AdmissibleState I w j row
      (Recipes.Integrator.LinkCoding.state I w j row ω q t)) :
    localObjective hPF hp hMoment hμ I w j row q ω t =
      localCost hPF hp hMoment hμ I w j row ω
        (Recipes.Integrator.LinkCoding.crossing I w j row ω q t h) := by
  unfold localObjective localCost Recipes.Integrator.LinkCoding.crossing
  rw [Recipes.Integrator.LinkCoding.cost_realize]

theorem localObjective_codeOfCrossing {I : Run P p S} {w : WorldKey} {j : ℤ} {row : ℝ} {ω : I.Ω}
    (c : Links.Crossing I w j row ω) :
    localObjective hPF hp hMoment hμ I w j row (Recipes.Integrator.LinkCoding.codeOfCrossing c) ω
        (Recipes.Integrator.LinkCoding.fractionsOfCrossing c) =
      localCost hPF hp hMoment hμ I w j row ω c := by
  simp only [localObjective, localCost, Recipes.Integrator.LinkCoding.leftOccurrence_codeOfCrossing,
    Recipes.Integrator.LinkCoding.rightOccurrence_codeOfCrossing,
    Recipes.Integrator.LinkCoding.steps_codeOfCrossing, Recipes.Integrator.LinkCoding.cost_describe]

/-- The continuous localized objective of one code. -/
def localCostMap (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ)
    (q : Recipes.Integrator.LinkCoding.Code) (ω : I.Ω) :
    C(Recipes.Integrator.LinkCoding.Fractions q, ℝ) :=
  ⟨localObjective hPF hp hMoment hμ I w j row q ω,
    continuous_localObjective hPF hp hMoment hμ I w j row q ω⟩

/-- The exact localized minimum of one code. -/
def localValue (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ)
    (q : Recipes.Integrator.LinkCoding.Code) (ω : I.Ω) : ℝ :=
  (Recipes.Integrator.LinkCoding.constrainedMinimum
    (Recipes.Integrator.LinkCoding.constraint I w j row q ω)
    (localCostMap hPF hp hMoment hμ I w j row q ω)).toReal

theorem measurable_localValue (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ)
    (q : Recipes.Integrator.LinkCoding.Code) :
    Measurable (localValue hPF hp hMoment hμ I w j row q) :=
  measurable_ereal_toReal.comp
    (Recipes.Integrator.LinkCoding.measurable_constrainedMinimum_family _ _
      (Recipes.Integrator.LinkCoding.measurable_constraint I w j row q)
      (measurable_localObjective hPF hp hMoment hμ I w j row q))

/-- The localized infimum is the countable minimum of the eligible codes' localized values. -/
theorem localInfimum_eq (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) :
    localInfimum hPF hp hMoment hμ I w j row ω =
      ⨅ q : Recipes.Integrator.LinkCoding.Code,
        if Recipes.Integrator.LinkCoding.eligible I w j row ω q then
          ((localValue hPF hp hMoment hμ I w j row q ω : ℝ) : EReal)
        else ⊤ := by
  apply le_antisymm
  · apply le_iInf
    intro q
    split_ifs with hq
    · obtain ⟨t, ht0, hmin, _⟩ := Recipes.Integrator.LinkCoding.constrainedMinimum_attained
        (Recipes.Integrator.LinkCoding.constraint I w j row q ω)
        (localCostMap hPF hp hMoment hμ I w j row q ω) hq
      have hadm := (Recipes.Integrator.LinkCoding.constraint_eq_zero_iff I w j row ω q t).mp ht0
      refine (iInf_le (fun c => (localCost hPF hp hMoment hμ I w j row ω c : EReal))
        (Recipes.Integrator.LinkCoding.crossing I w j row ω q t hadm)).trans_eq ?_
      rw [← localObjective_eq_cost hPF hp hMoment hμ I w j row ω q t hadm]
      unfold localValue
      rw [hmin, EReal.toReal_coe]
      rfl
    · exact le_top
  · apply le_iInf
    intro c
    have hq : Recipes.Integrator.LinkCoding.eligible I w j row ω
        (Recipes.Integrator.LinkCoding.codeOfCrossing c) :=
      ⟨_, Recipes.Integrator.LinkCoding.constraint_codeOfCrossing c⟩
    refine (iInf_le _ (Recipes.Integrator.LinkCoding.codeOfCrossing c)).trans ?_
    rw [ite_eq_left hq]
    obtain ⟨t, _, hmin, hle⟩ := Recipes.Integrator.LinkCoding.constrainedMinimum_attained
      (Recipes.Integrator.LinkCoding.constraint I w j row
        (Recipes.Integrator.LinkCoding.codeOfCrossing c) ω)
      (localCostMap hPF hp hMoment hμ I w j row
        (Recipes.Integrator.LinkCoding.codeOfCrossing c) ω) hq
    have h1 : localValue hPF hp hMoment hμ I w j row
        (Recipes.Integrator.LinkCoding.codeOfCrossing c) ω ≤
        localObjective hPF hp hMoment hμ I w j row
          (Recipes.Integrator.LinkCoding.codeOfCrossing c) ω
          (Recipes.Integrator.LinkCoding.fractionsOfCrossing c) := by
      unfold localValue
      rw [hmin, EReal.toReal_coe]
      exact hle _ (Recipes.Integrator.LinkCoding.constraint_codeOfCrossing c)
    rw [localObjective_codeOfCrossing] at h1
    exact EReal.coe_le_coe_iff.mpr h1

theorem measurable_toReal_localInfimum (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) :
    Measurable (fun ω => (localInfimum hPF hp hMoment hμ I w j row ω).toReal) := by
  have hm : Measurable (fun ω => ⨅ q : Recipes.Integrator.LinkCoding.Code,
      if Recipes.Integrator.LinkCoding.eligible I w j row ω q then
        ((localValue hPF hp hMoment hμ I w j row q ω : ℝ) : EReal)
      else ⊤) :=
    Measurable.iInf fun q => Measurable.ite
      (Recipes.Integrator.LinkCoding.measurableSet_eligible I w j row q)
      (measurable_coe_real_ereal.comp (measurable_localValue hPF hp hMoment hμ I w j row q))
      measurable_const
  have hfun : (fun ω => (localInfimum hPF hp hMoment hμ I w j row ω).toReal) =
      fun ω => (⨅ q : Recipes.Integrator.LinkCoding.Code,
        if Recipes.Integrator.LinkCoding.eligible I w j row ω q then
          ((localValue hPF hp hMoment hμ I w j row q ω : ℝ) : EReal)
        else ⊤).toReal :=
    funext fun ω => by rw [localInfimum_eq]
  rw [hfun]
  exact measurable_ereal_toReal.comp hm

/-! ### The localized fields -/

theorem measurable_localCutGauge (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Measurable (localCutGauge hPF hp hMoment hμ I o i) :=
  measurable_localInterpolatedGauge hPF hp hMoment hμ I _ i _ (measurable_localCutPoint I o i)

theorem measurable_localBaseline (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Measurable (localBaseline hPF hp hMoment hμ I o i) :=
  (((Recipes.Primary.measurable_rawOccurrenceCost I.f.h (measurable_maskedEnvironment I _ _)
      (measurable_baselineRoad I o) (measurable_localCutPair_fst I o i)
      (measurable_localCutPair_fst I o (i + 1))).sub
    (measurable_localCutGauge hPF hp hMoment hμ I o (i + 1))).add
    (measurable_localCutGauge hPF hp hMoment hμ I o i)).div_const _

theorem measurable_localError (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Measurable (localError hPF hp hMoment hμ I o i) :=
  ((Recipes.Primary.measurable_correctedOccurrenceCost I.f.h (measurable_maskedEnvironment I _ _)
    (measurable_wall I _ i) (fun k => measurable_phasedMarkedGauge hPF hp hMoment hμ I _ i k)
    (measurable_localCutPoint I o i) (measurable_center I _ i _)).add
  (Recipes.Primary.measurable_correctedOccurrenceCost I.f.h (measurable_maskedEnvironment I _ _)
    (measurable_wall I _ (i + 1))
    (fun k => measurable_phasedMarkedGauge hPF hp hMoment hμ I _ (i + 1) k)
    (measurable_center I _ (i + 1) _) (measurable_localCutPoint I o (i + 1)))).div_const _

theorem measurable_localSpare (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Measurable (localSpare hPF hp hMoment hμ I o i) :=
  (Recipes.Primary.measurable_correctedPeriod I.f.h (measurable_maskedEnvironment I _ _)
    (measurable_spareRoad I o) (fun k => measurable_spareGauge hPF hp hMoment hμ I o k)
    measurable_const).div_const _

theorem measurable_localTransitionLink (I : Run P p S) (o side : Fin 2) (i j : ℤ) :
    Measurable (localTransitionLink hPF hp hMoment hμ I o side i j) :=
  measurable_toReal_localInfimum hPF hp hMoment hμ I _ j _

theorem measurable_localX (I : Run P p S) (a : Fin (I.plan.links : ℕ)) (i : ℤ) :
    Measurable (localX hPF hp hMoment hμ I a i) :=
  measurable_toReal_localInfimum hPF hp hMoment hμ I _ i _

theorem measurable_localChainEnds (I : Run P p S) (o side : Fin 2) (i : ℤ)
    {first last : I.Ω → ℤ} (hf : Measurable first) (hl : Measurable last) :
    Measurable (fun ω => localChainEnds hPF hp hMoment hμ I o side i (first ω) (last ω) ω) :=
  (((Recipes.Primary.measurable_rawOccurrenceCost I.f.h (measurable_maskedEnvironment I _ _)
      (measurable_wall I _ _) (measurable_intCast hf) (measurable_center I _ _ _)).sub
    (measurable_localInterpolatedGauge hPF hp hMoment hμ I _ _ _ (measurable_center I _ _ _))).add
    (measurable_localInterpolatedGauge hPF hp hMoment hμ I _ _ _ (measurable_center I _ _ _))).add
  (Recipes.Primary.measurable_rawOccurrenceCost I.f.h (measurable_maskedEnvironment I _ _)
    (measurable_wall I _ _) (measurable_center I _ _ _) (measurable_intCast hl))

theorem measurable_localChainInterior (I : Run P p S) (o side : Fin 2) (i : ℤ) :
    Measurable (localChainInterior hPF hp hMoment hμ I o side i) :=
  (Finset.measurable_sum _ fun _ _ =>
    measurable_localTransitionLink hPF hp hMoment hμ I o side i _).add
    (Finset.measurable_sum _ fun _ _ =>
      Recipes.Primary.measurable_correctedOccurrenceCost I.f.h
        (measurable_maskedEnvironment I _ _) (measurable_wall I _ _)
        (fun k => measurable_phasedMarkedGauge hPF hp hMoment hμ I _ _ k)
        (measurable_center I _ _ _) (measurable_center I _ _ _))

theorem measurable_localIncomingRaw (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Measurable (localIncomingRaw hPF hp hMoment hμ I o i) :=
  (((Recipes.Primary.measurable_rawOccurrenceCost I.f.h (measurable_maskedEnvironment I _ _)
      (measurable_baselineRoad I o) (measurable_localCutPair_fst I o i)
      (measurable_intCast (measurable_localTransitionMeeting I o 0 i
        (measurable_baselineRoad I o) 0 (i + 1)).fst)).add
    (measurable_localChainEnds hPF hp hMoment hμ I o 0 i
      (measurable_localTransitionMeeting I o 0 i (measurable_baselineRoad I o) 0 (i + 1)).snd
      (measurable_localTransitionMeeting I o 0 i (measurable_spareRoad I o) _ (i + 63)).snd)).add
    (measurable_localChainInterior hPF hp hMoment hμ I o 0 i)).add
  (Recipes.Primary.measurable_rawOccurrenceCost I.f.h (measurable_maskedEnvironment I _ _)
    (measurable_spareRoad I o)
    (measurable_intCast (measurable_localTransitionMeeting I o 0 i
      (measurable_spareRoad I o) _ (i + 63)).fst)
    (measurable_spareCut I o (i + 64)))

theorem measurable_localOutgoingRaw (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Measurable (localOutgoingRaw hPF hp hMoment hμ I o i) :=
  (((Recipes.Primary.measurable_rawOccurrenceCost I.f.h (measurable_maskedEnvironment I _ _)
      (measurable_spareRoad I o) (measurable_spareCut I o (i - 63))
      (measurable_intCast (measurable_localTransitionMeeting I o 1 i
        (measurable_spareRoad I o) _ (i - 62)).fst)).add
    (measurable_localChainEnds hPF hp hMoment hμ I o 1 i
      (measurable_localTransitionMeeting I o 1 i (measurable_spareRoad I o) _ (i - 62)).snd
      (measurable_localTransitionMeeting I o 1 i (measurable_baselineRoad I o) 0 i).snd)).add
    (measurable_localChainInterior hPF hp hMoment hμ I o 1 i)).add
  (Recipes.Primary.measurable_rawOccurrenceCost I.f.h (measurable_maskedEnvironment I _ _)
    (measurable_baselineRoad I o)
    (measurable_intCast (measurable_localTransitionMeeting I o 1 i
      (measurable_baselineRoad I o) 0 i).fst)
    (measurable_localCutPair_fst I o (i + 1)))

theorem measurable_localTransition (I : Run P p S) (o side : Fin 2) (i : ℤ) :
    Measurable (localTransition hPF hp hMoment hμ I o side i) :=
  Measurable.ite (MeasurableSet.const _)
    ((((measurable_localIncomingRaw hPF hp hMoment hμ I o i).sub
      (measurable_spareGauge hPF hp hMoment hμ I o (i + 64))).add
      (measurable_localCutGauge hPF hp hMoment hμ I o i)).div_const _)
    ((((measurable_localOutgoingRaw hPF hp hMoment hμ I o i).sub
      (measurable_localCutGauge hPF hp hMoment hμ I o (i + 1))).add
      (measurable_spareGauge hPF hp hMoment hμ I o (i - 63))).div_const _)

/-- **Every localized field is measurable.** -/
theorem measurable_localFields (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Measurable (localBaseline hPF hp hMoment hμ I o i) ∧
      Measurable (localError hPF hp hMoment hμ I o i) ∧
      Measurable (localCutGauge hPF hp hMoment hμ I o i) ∧
      Measurable (localSpare hPF hp hMoment hμ I o i) ∧
      (∀ side, Measurable (localTransition hPF hp hMoment hμ I o side i)) ∧
      (∀ side j, Measurable (localTransitionLink hPF hp hMoment hμ I o side i j)) ∧
      ∀ a, Measurable (localX hPF hp hMoment hμ I a i) :=
  ⟨measurable_localBaseline hPF hp hMoment hμ I o i,
    measurable_localError hPF hp hMoment hμ I o i,
    measurable_localCutGauge hPF hp hMoment hμ I o i,
    measurable_localSpare hPF hp hMoment hμ I o i,
    fun side => measurable_localTransition hPF hp hMoment hμ I o side i,
    fun side j => measurable_localTransitionLink hPF hp hMoment hμ I o side i j,
    fun a => measurable_localX hPF hp hMoment hμ I a i⟩

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary
