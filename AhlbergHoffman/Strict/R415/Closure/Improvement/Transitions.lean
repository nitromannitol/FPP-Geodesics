/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Improvement.Primary
public import AhlbergHoffman.Strict.R415.Closure.Improvement.CommonGaugeRoute
public import AhlbergHoffman.Strict.R415.Closure.Improvement.CommonGaugeExchange
public import AhlbergHoffman.Strict.R415.Closure.Ports.P031
public import AhlbergHoffman.Strict.R415.Closure.Defs.SideFormula
public import AhlbergHoffman.Strict.R415.Integrator.OwnerInputs
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.TransitionHits
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Crossings
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.FailedTest
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.TransitionSwitches
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.TransitionRest
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.TransitionLower
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon.CommonInterp
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSlots.LinkTail

/-! # Common-input gauges, seams and the transition tests

New definitions (the common-input gauge, label interpolations, window suprema, transition
switches) and statements for the forward transitions on the aligned realization.

The transition estimates are:
* the transition link law (`transitionLink_law`) and the link tail at ONE fixed cap
  `K_link = 248 CX / δ` (`transitionLink_tail`): a field quantified over all `K` would be TOO STRONG;
* the transition remainder (`transitionRest_bound`), assembled from the common-gauge lemma
  (`commonGauge_bound`), the transition switches and the transition meetings;
* the transition negative part (`transitionLower_bound`);
* the failed-test probability (`failedTest_le`).
Calibrations of different completed worlds are never identified.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Improvement

open Integrator Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-! ### The common-input gauge of a preserved baseline -/

section CommonGauge

variable {S : Schedule μ}

/-- The interpolated label gauge of copy `c` in the comparison world `w` (found:eq-interpolation).
NEW DEFINITION. -/
def labelInterpolated (I : Run P p S) (w : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize)
    (ω : I.Ω) (u : ℝ) : ℝ :=
  P2.interpolatedGauge I.f.h (Gauges.environment I w ω) (Gauges.road I w c ω)
    (fun k => phasedGauge hPF hp hMoment hμ I (w, c, k, 0) ω) u

/-- The supremum of `|f|` over the occurrences of `R` whose nominal parameter is within `L` of
`t₀` (an attachment-window supremum). -/
def occurrenceSup (R : ParametrizedWalk) (f : ℝ → ℝ) (t₀ L : ℝ) : ℝ :=
  sSup ((fun u => |f u|) '' {u | |R.1.2 u - t₀| ≤ L})

end CommonGauge

/-- **Common-gauge assembly.** The route clearance, the local signed comparisons, the
product-kernel cancellation and the completion/anchor exchange are combined with the prefix error,
the equality of the world and common kernels for the prefix, centering, finite-phase averaging and
interpolation.
The spare half ranges over the fresh spare comparison and transition worlds;
the generating completion is excluded. -/
theorem commonGauge_bound_obligation
    (hroute : closure_statement% @commonRoute_comparison)
    (_hkernel : closure_statement% @commonRoute_kernel)
    (hmean : closure_statement% @commonPotential_mean)
    (_hperiod : closure_statement% @labelPeriod_bound)
    (_hreuse : closure_statement% @road_reuse) : ∃ C : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
    Side I → ∀ (o : Fin 2) (k : ℤ),
      (∀ w : WorldKey, (w = primaryKey o ∨ ∃ side i, w = transitionKey I o side i) →
        Integrable (fun ω => occurrenceSup (baselineRoad I o ω)
          (fun u => labelInterpolated hPF hp hMoment hμ I w (baselineCopy I o) ω u -
            commonInterpolated hPF hp hMoment hμ I (baselineKey o) (baselineCopy I o) ω u)
          (k : ℝ) 2) (I.Q F) ∧
        (∫ ω, occurrenceSup (baselineRoad I o ω)
          (fun u => labelInterpolated hPF hp hMoment hμ I w (baselineCopy I o) ω u -
            commonInterpolated hPF hp hMoment hμ I (baselineKey o) (baselineCopy I o) ω u)
          (k : ℝ) 2 ∂I.Q F) ≤ C.at I * I.β) ∧
      (∀ w : WorldKey, (w = spareComparisonKey o ∨ ∃ side i, w = transitionKey I o side i) →
        Integrable (fun ω => occurrenceSup (spareRoad I o ω)
          (fun u => labelInterpolated hPF hp hMoment hμ I w (spareCopy I o) ω u -
            commonInterpolated hPF hp hMoment hμ I (spareKey o) (spareCopy I o) ω u)
          (k : ℝ) 2) (I.Q F) ∧
        (∫ ω, occurrenceSup (spareRoad I o ω)
          (fun u => labelInterpolated hPF hp hMoment hμ I w (spareCopy I o) ω u -
            commonInterpolated hPF hp hMoment hμ I (spareKey o) (spareCopy I o) ω u)
          (k : ℝ) 2 ∂I.Q F) ≤ C.at I * I.β) := by
  obtain ⟨Cb, hCb⟩ := hroute hPF hp hMoment hμ
  refine ⟨fun f H Cnet => 5 * (2 * (4 * (8 * ((H : ℝ) + 3) + 20)) + 10 * Cb f H Cnet), ?_⟩
  intro S I hI o k
  have key : ∀ (b : Fin 2) (w : WorldKey),
      (w = (if b = 0 then primaryKey o else spareComparisonKey o) ∨
        ∃ side i, w = transitionKey I o side i) →
      Integrable (fun ω => occurrenceSup
          (Gauges.road I (preservedWorld o b) (preservedCopy I o b) ω)
          (fun u => labelInterpolated hPF hp hMoment hμ I w (preservedCopy I o b) ω u -
            commonInterpolated hPF hp hMoment hμ I (preservedWorld o b) (preservedCopy I o b) ω u)
          (k : ℝ) 2) (I.Q F) ∧
        (∫ ω, occurrenceSup (Gauges.road I (preservedWorld o b) (preservedCopy I o b) ω)
          (fun u => labelInterpolated hPF hp hMoment hμ I w (preservedCopy I o b) ω u -
            commonInterpolated hPF hp hMoment hμ I (preservedWorld o b) (preservedCopy I o b) ω u)
          (k : ℝ) 2 ∂I.Q F) ≤
          (5 * (2 * (4 * (8 * ((I.plan.H : ℝ) + 3) + 20)) + 10 * Cb I.f I.plan.H I.plan.Cnet)) *
            I.β := by
    intro b w hw
    obtain ⟨kind, kind₀, i', hW, hw₀, hsub, hroad⟩ :=
      Proofs.PilotCommon.world_facts I hI o b w hw
    obtain ⟨h1, h2⟩ := Proofs.PilotCommon.window_bound hPF hp hMoment hμ I hI o b kind kind₀ i' w
      hW hw₀ hsub hroad k (fun m => hmean hPF hp hMoment hμ S I hI o b w hw m)
      (fun a m j => hCb S I hI o b w hw a m j)
    refine ⟨h1, h2.trans (le_of_eq ?_)⟩
    unfold StructuralConstant.at commonLag phasedRadius
    push_cast
    ring
  refine ⟨fun w hw => key 0 w ?_, fun w hw => key 1 w ?_⟩
  · simpa using hw
  · simpa using hw

/-- The common-gauge bound. -/
theorem commonGauge_bound : ∃ C : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
    Side I → ∀ (o : Fin 2) (k : ℤ),
      (∀ w : WorldKey, (w = primaryKey o ∨ ∃ side i, w = transitionKey I o side i) →
        Integrable (fun ω => occurrenceSup (baselineRoad I o ω)
          (fun u => labelInterpolated hPF hp hMoment hμ I w (baselineCopy I o) ω u -
            commonInterpolated hPF hp hMoment hμ I (baselineKey o) (baselineCopy I o) ω u)
          (k : ℝ) 2) (I.Q F) ∧
        (∫ ω, occurrenceSup (baselineRoad I o ω)
          (fun u => labelInterpolated hPF hp hMoment hμ I w (baselineCopy I o) ω u -
            commonInterpolated hPF hp hMoment hμ I (baselineKey o) (baselineCopy I o) ω u)
          (k : ℝ) 2 ∂I.Q F) ≤ C.at I * I.β) ∧
      (∀ w : WorldKey, (w = spareComparisonKey o ∨ ∃ side i, w = transitionKey I o side i) →
        Integrable (fun ω => occurrenceSup (spareRoad I o ω)
          (fun u => labelInterpolated hPF hp hMoment hμ I w (spareCopy I o) ω u -
            commonInterpolated hPF hp hMoment hμ I (spareKey o) (spareCopy I o) ω u)
          (k : ℝ) 2) (I.Q F) ∧
        (∫ ω, occurrenceSup (spareRoad I o ω)
          (fun u => labelInterpolated hPF hp hMoment hμ I w (spareCopy I o) ω u -
            commonInterpolated hPF hp hMoment hμ I (spareKey o) (spareCopy I o) ω u)
          (k : ℝ) 2 ∂I.Q F) ≤ C.at I * I.β) := by
  apply commonGauge_bound_obligation (hPF := hPF) (hp := hp) (hMoment := hMoment) (hμ := hμ)
    (hroute := @commonRoute_comparison) (_hkernel := @commonRoute_kernel)
    (hmean := @commonPotential_mean) (_hperiod := @labelPeriod_bound) (_hreuse := @road_reuse)

/-! ### Transition meetings and switches -/

section Meetings

variable {S : Schedule μ}

/-- The road copy entering the chain of the transition `(side, i)`: the primary baseline for
`Γ_i^-`, the spare baseline for `Γ_i^+`. NEW DEFINITION. -/
def entryCopy (I : Run P p S) (o side : Fin 2) : RoadCopy I.periods I.plan.phaseSize :=
  if side = 0 then baselineCopy I o else spareCopy I o

/-- The road copy leaving the chain of the transition `(side, i)`. NEW DEFINITION. -/
def exitCopy (I : Run P p S) (o side : Fin 2) : RoadCopy I.periods I.plan.phaseSize :=
  if side = 0 then spareCopy I o else baselineCopy I o

/-- The physical entry road (generated in its own completion). NEW DEFINITION. -/
def entryRoad (I : Run P p S) (o side : Fin 2) (ω : I.Ω) : ParametrizedWalk :=
  if side = 0 then baselineRoad I o ω else spareRoad I o ω

/-- The physical exit road. NEW DEFINITION. -/
def exitRoad (I : Run P p S) (o side : Fin 2) (ω : I.Ω) : ParametrizedWalk :=
  if side = 0 then spareRoad I o ω else baselineRoad I o ω

/-- Transverse lift of the entry road (`0` primary, `10 s` spare). NEW DEFINITION. -/
def entryLift (I : Run P p S) (side : Fin 2) : ℝ :=
  if side = 0 then 0 else 10 * Recipes.Primary.slope I

/-- Transverse lift of the exit road. NEW DEFINITION. -/
def exitLift (I : Run P p S) (side : Fin 2) : ℝ :=
  if side = 0 then 10 * Recipes.Primary.slope I else 0

/-- The meeting of the entry road with the first chain wall `k + 1`, `k = transitionStart`. -/
def firstMeeting (I : Run P p S) (o side : Fin 2) (i : ℤ) (ω : I.Ω) : ℤ × ℤ :=
  transitionMeeting I o side i (entryRoad I o side ω) (entryLift I side)
    (transitionStart side i + 1) ω

/-- The meeting of the last chain wall `k + 63` with the exit road. -/
def lastMeeting (I : Run P p S) (o side : Fin 2) (i : ℤ) (ω : I.Ω) : ℤ × ℤ :=
  transitionMeeting I o side i (exitRoad I o side ω) (exitLift I side)
    (transitionStart side i + 63) ω

/-- A canonical meeting window of `R` with wall `j` of world `w` is nonempty (the meeting is a
physical common vertex). NEW DEFINITION (the transition analogue of `CutHit`). -/
def MeetHit (I : Run P p S) (w : WorldKey) (R : ParametrizedWalk) (t₀ h₀ : ℝ) (j : ℤ)
    (ω : I.Ω) : Prop :=
  ∃ a b, P1.windowMeeting (t₀ - Recipes.Primary.cutRadius I) (t₀ + Recipes.Primary.cutRadius I)
    (h₀ - wallHeight I w j ω - Recipes.Primary.heightRadius I)
    (h₀ - wallHeight I w j ω + Recipes.Primary.heightRadius I) (R, Links.wall I w j ω) a b

/-- Both meetings of the transition `(side, i)` are physical common vertices. NEW DEFINITION. -/
def TransitionHit (I : Run P p S) (o side : Fin 2) (i : ℤ) (ω : I.Ω) : Prop :=
  MeetHit I (transitionKey I o side i) (entryRoad I o side ω)
      ((transitionStart side i + 1 : ℤ) : ℝ)
      (((transitionStart side i + 1 - i : ℤ) : ℝ) * Recipes.Primary.slope I + entryLift I side)
      (transitionStart side i + 1) ω ∧
    MeetHit I (transitionKey I o side i) (exitRoad I o side ω)
      ((transitionStart side i + 63 : ℤ) : ℝ)
      (((transitionStart side i + 63 - i : ℤ) : ℝ) * Recipes.Primary.slope I + exitLift I side)
      (transitionStart side i + 63) ω

end Meetings

/-- The two label switches of the transition `(side, i)` at its meetings, in the transition
world: entry road to wall `k + 1`, and wall `k + 63` to the exit road (found:lem-envelope:
switches at a common physical vertex). NEW DEFINITION. -/
def transitionSwitch {S : Schedule μ} (I : Run P p S) (o side : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  |labelInterpolated hPF hp hMoment hμ I (transitionKey I o side i) (entryCopy I o side) ω
      ((firstMeeting I o side i ω).1 : ℝ) -
    phasedInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o side i)
      (transitionStart side i + 1) ω ((firstMeeting I o side i ω).2 : ℝ)| +
  |phasedInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o side i)
      (transitionStart side i + 63) ω ((lastMeeting I o side i ω).2 : ℝ) -
    labelInterpolated hPF hp hMoment hμ I (transitionKey I o side i) (exitCopy I o side) ω
      ((lastMeeting I o side i ω).1 : ℝ)|

include hPF in
/-- **Transition meetings are physical.** Almost surely, for every transition, both
canonical meetings of the chain with the entry and exit baselines are nonempty windows
(the initial and terminal baseline pieces are forward since the
walls at `k+1` and `k+63` have disjoint ordered intersection intervals).
Same argument as for the primary cuts, in the translated transition worlds, at lift `0` and `10 s`. -/
theorem ae_transitionHit (S : Schedule μ) (I : Run P p S) (hI : Side I) (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ side i, TransitionHit I o side i ω := by
  exact Proofs.PilotPrimary.ae_transitionHit I hPF hI o

/-- **Transition switches.** Switch gauge
differences at a common physical vertex: the calibrations cancel.
Uses the finite-cell comparison, the corrected-period bound, the identification of baselines with
label roads and the transition meetings. -/
theorem transitionSwitch_bound : ∃ C : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
    Side I → ∀ (o side : Fin 2) (i : ℤ),
      Integrable (transitionSwitch hPF hp hMoment hμ I o side i) (I.Q F) ∧
      (∫ ω, transitionSwitch hPF hp hMoment hμ I o side i ω ∂I.Q F) ≤ C.at I * I.β := by
  exact Proofs.PilotPrimary.transitionSwitch_bound_of hPF hp hMoment hμ
    (gauge_label_comparison hPF hp hMoment hμ)

/-- **The transition remainder.** Everything in `C_i^± β` except the 62 link values —
forward baseline and spare portions, the 61 interpolated center-to-center wall movements, the two
chain ends, the two meeting switches and the two seams (`g_i` against the transition world's
baseline gauge, and `H_s` against its spare gauge, each through the common-input gauge) — has
`L¹` norm at most `CR β`. The seam estimate is at a random primary
intersection, uniform over the occurrence window, with no conditioning on `c_i`.
Proof: pathwise telescoping of `transitionRest`, together with the corrected-period bound, the
identification of baselines with label roads, the switch bound, measurability, the meeting
statement for the cuts, the common-gauge bound and the transition meetings and switches. -/
theorem transitionRest_bound : ∃ CR : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
    Side I → ∀ (o side : Fin 2) (i : ℤ),
      Integrable (transitionRest hPF hp hMoment hμ I o side i) (I.Q F) ∧
      (∫ ω, |transitionRest hPF hp hMoment hμ I o side i ω| ∂I.Q F) ≤ CR.at I * I.β := by
  exact Proofs.PilotPrimary.transitionRest_bound_of hPF hp hMoment hμ
    (fun I => commonGauge hPF hp hMoment hμ I) (labelPeriod_bound hPF hp hMoment hμ)
    (switch_bound hPF hp hMoment hμ) (commonGauge_bound hPF hp hMoment hμ)
    (transitionSwitch_bound hPF hp hMoment hμ)

/-- **Transition links have the slot-link law** (for the row-equivariant gauge).
Every transition link, normalized by `β`, has the law of the primary slot-0 link of the
same orientation. Proof: the measure-preserving coupling that translates the per-slot
transition world to the primary world (both iid completed worlds; world keys, seeds, phases and
exteriors move together), then the fractional row translation by the residue
`5s(2t+3)/64 ∈ (s/128)ℤ ⊆ (1/m)ℤ` (`Side.rows`), which adds that fraction to every wall phase and
PERMUTES the offset meshes; with `phasedRegistration`/`phasedReference` it permutes the per-mesh
`phasedGauge` functions (integer carries by unit-period covariance), so the link is exactly
transported. For the phase-free `Gauges.registration` this fails. Uses
`Closure.transitionLink_transport` with `Closure.completed_row_coupling`,
`Closure.phased_world_link_law`, `Closure.phased_column_link_law` and
`Closure.transition_row_mesh`. -/
theorem transitionLink_law (S : Schedule μ) (I : Run P p S) (hI : Side I) (o side : Fin 2)
    (i : ℤ) (t : Fin 62) :
    (I.Q F).map (fun ω => transitionLink hPF hp hMoment hμ I o side i
        (transitionStart side i + 1 + (t : ℕ)) ω / I.β) =
      (I.Q F).map (fun ω => phasedX hPF hp hMoment hμ I (Links.primaryLink I o) 0 ω / I.β) := by
  simpa only [Closure.side_iff_formula] using
    (Closure.transitionLink_transport hPF hp hMoment hμ
      @Closure.completed_row_coupling @Closure.phased_world_link_law
      @Closure.phased_column_link_law @Closure.transition_row_mesh S I
        ((Closure.side_iff_formula I).mp hI) o side i t)

/-- **Link tail at ONE fixed cap**, for the phased links. For a cap `M ≥ K_link = 248 CX/δ` whose
matched clipped mean of the primary slot link is at most `ζ` (the first component of
`P7.MatchedCap` for the record with `X = phasedX`, proved as `Integrator.matchedCap_of_parts`
from `H1`–`H4`, which do not use `H5`), and the structural negative mean `CN` of the phased
links, with `ζ + CN ≤ CX`: `P(X_t > K_link β) ≤ δ/248` for each of the 62 links
of every transition. Pointwise `K 1{y > K} ≤ clip_{M,M}(y) + y⁻` for `0 < K ≤ M`, then Markov and
the transition link law. The Markov step also needs the
integrability of the normalized negative part (`hint`, supplied by
`integrable_negative_phasedX` at slot `0`). Uses measurability and the transition link law. -/
theorem transitionLink_tail (S : Schedule μ) (I : Run P p S) (hI : Side I) (o side : Fin 2)
    (i : ℤ) (t : Fin 62) {CN CX M : ℝ} (hCX : 0 < CX) (hδ : 0 < I.plan.δ)
    (hint : ∀ a, Integrable (fun ω => max (-(phasedX hPF hp hMoment hμ I a 0 ω / I.β)) 0) (I.Q F))
    (hneg : ∀ a, (∫ ω, max (-(phasedX hPF hp hMoment hμ I a 0 ω / I.β)) 0 ∂I.Q F) ≤ CN)
    (hcap : linkCap I CX ≤ M)
    (hclip : (∫ ω, max (-M) (min (phasedX hPF hp hMoment hμ I (Links.primaryLink I o) 0 ω / I.β) M)
      ∂I.Q F) ≤ I.plan.ζ)
    (hsum : I.plan.ζ + CN ≤ CX) :
    I.Q F {ω | linkCap I CX * I.β <
      transitionLink hPF hp hMoment hμ I o side i (transitionStart side i + 1 + (t : ℕ)) ω} ≤
      ENNReal.ofReal (I.plan.δ / 248) := by
  have hβ := I.β_pos
  have hK : 0 < linkCap I CX := by unfold linkCap; positivity
  have hY : Measurable (fun ω => transitionLink hPF hp hMoment hμ I o side i
      (transitionStart side i + 1 + (t : ℕ)) ω / I.β) :=
    ((measurable_fields hPF hp hMoment hμ S I o i).2.2.2.2.2 side _).div_const _
  have hX0 : Measurable (phasedX hPF hp hMoment hμ I (Links.primaryLink I o) 0) :=
    Proofs.PilotPrimary.measurable_toReal_phasedInfimum hPF hp hMoment hμ I _ _ _
  have hset : {ω | linkCap I CX * I.β < transitionLink hPF hp hMoment hμ I o side i
        (transitionStart side i + 1 + (t : ℕ)) ω} =
      {ω | linkCap I CX < transitionLink hPF hp hMoment hμ I o side i
        (transitionStart side i + 1 + (t : ℕ)) ω / I.β} := by
    ext ω
    exact (lt_div_iff₀ hβ).symm
  rw [hset]
  refine (Proofs.PilotSlots.link_tail_of_clip (I.Q F) (hX0.div_const _) hY
    (transitionLink_law hPF hp hMoment hμ S I hI o side i t) hK hcap
    (hint (Links.primaryLink I o)) hclip (hneg (Links.primaryLink I o))).trans
    (ENNReal.ofReal_le_ofReal ?_)
  calc (I.plan.ζ + CN) / linkCap I CX ≤ CX / linkCap I CX :=
        div_le_div_of_nonneg_right hsum hK.le
    _ = I.plan.δ / 248 := by
        unfold linkCap
        rw [div_div_eq_mul_div, mul_comm CX, mul_div_mul_right _ _ hCX.ne']

/-- The links used by the construction: the primary slot links and the 62 links of every
transition chain, each with its world, left wall and start-relative row. NEW DEFINITION. -/
def UsedLink {S : Schedule μ} (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) : Prop :=
  (∃ o : Fin 2, ∃ i : ℤ, w = primaryKey o ∧ j = i ∧
      row = Recipes.Primary.primaryRow I i) ∨
    ∃ o side : Fin 2, ∃ i : ℤ, ∃ t : Fin 62, w = transitionKey I o side i ∧
      j = transitionStart side i + 1 + (t : ℕ) ∧
      row = transitionRow I side i j

include hPF in
/-- **Nonempty crossing classes.** Almost surely every used link class is nonempty: follow
the center line by a lattice path and keep the portion between consecutive crossings of the two
proper vertical roads (planar rectangle crossing; self-intersections allowed).
Uses the identification of baselines with label roads, the meeting statements and the tracking of
`Links.wall` at its nominal positions, and the proved `Output.nonempty_crossing`
(which reduces it to `CoordinateTracking`). -/
theorem ae_nonempty_crossings (S : Schedule μ) (I : Run P p S)
    (hI : Side I) :
    ∀ᵐ ω ∂I.Q F, ∀ w j row, UsedLink I w j row → Nonempty (Links.Crossing I w j row ω) := by
  exact Proofs.PilotPrimary.ae_nonempty_crossings I hPF hI

/-- **Negative part of a transition cost.** In the joint world the candidate is a physical
path, so its defect is nonnegative (calibration domination), and the gauge estimates control its
two endpoint corrections, including the comparison to `g_i` (resp. `g_{i+1}`) and to `H_s`.
Every crossing of a nonempty class is bounded below by the calibrated center difference, so is the
infimum; all non-link pieces are forward road portions. Uses the finite-cell comparison, the
corrected-period bound, the switch bound, the meeting statement for the cuts, the common-gauge
bound, the transition meetings and switches, and the nonempty crossing classes. -/
theorem transitionLower_bound : ∃ CL : StructuralConstant μ, ∀ (S : Schedule μ)
    (I : Run P p S), Side I → ∀ (o side : Fin 2) (i : ℤ),
      Integrable (fun ω => max (-transition hPF hp hMoment hμ I o side i ω) 0) (I.Q F) ∧
      (∫ ω, max (-transition hPF hp hMoment hμ I o side i ω) 0 ∂I.Q F) ≤ CL.at I := by
  exact Proofs.PilotPrimary.transitionLower_bound_of hPF hp hMoment hμ
    (gauge_label_comparison hPF hp hMoment hμ) (transitionRest_bound hPF hp hMoment hμ)

/-- **Failed transition tests.** From the 62 fixed-cap link
tails, the remainder and the negative part, with `Kδ ≥ 62 K_link + 4 CR/δ` and `Kδ ≥ 4 CL/δ`:
`P(|C_i^±| > Kδ) ≤ δ` (three events of probability `δ/4`). The hypotheses are exactly the
conclusions of the link tail, the remainder and the negative-part statements at one run. -/
theorem failedTest_le (S : Schedule μ) (I : Run P p S) (o side : Fin 2) (i : ℤ) {CX CR CL : ℝ}
    (hCX : 0 < CX) (hδ : 0 < I.plan.δ)
    (htail : ∀ t : Fin 62, I.Q F {ω | linkCap I CX * I.β <
      transitionLink hPF hp hMoment hμ I o side i (transitionStart side i + 1 + (t : ℕ)) ω} ≤
      ENNReal.ofReal (I.plan.δ / 248))
    (hrest : Integrable (transitionRest hPF hp hMoment hμ I o side i) (I.Q F) ∧
      (∫ ω, |transitionRest hPF hp hMoment hμ I o side i ω| ∂I.Q F) ≤ CR * I.β)
    (hlower : Integrable (fun ω => max (-transition hPF hp hMoment hμ I o side i ω) 0) (I.Q F) ∧
      (∫ ω, max (-transition hPF hp hMoment hμ I o side i ω) 0 ∂I.Q F) ≤ CL)
    (hCR : 0 < CR) (hCL : 0 < CL)
    (hcap : 62 * linkCap I CX + 4 * CR / I.plan.δ ≤ I.plan.Kδ)
    (hcapL : 4 * CL / I.plan.δ ≤ I.plan.Kδ) :
    I.Q F {ω | |transition hPF hp hMoment hμ I o side i ω| ≤ I.plan.Kδ}ᶜ ≤
      ENNReal.ofReal I.plan.δ := by
  exact Proofs.PilotPrimary.failedTest_le hPF hp hMoment hμ I o side i hCX hδ htail hrest hlower
    hCR hCL hcap hcapL

end AhlbergHoffman.Strict.R415.Closure.Improvement
