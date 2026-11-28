/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPhysical.ArmWindows
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.CorridorEndpoint
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessUAgree
import Mathlib.Tactic

/-! # The signed corridor endpoint mean

Write `R = P_n − h − g` along a corridor road (`roadR`). Then `β · endpoint = R_A(t_A) − R_B(t_B)`.
Here `t_A` is the low meeting on the `A`-corridor and `t_B` the high meeting on the `B`-corridor.
They are one vertex, so the high point may be read on `B` (`beta_mul_endpoint`). The source fixes a
marked anchor before the window of possible endpoint occurrences. The signed bound needs only the
right side for each end: an anchor `s` before `t_A` and an anchor `s'` after `t_B`.
* Where the interval defects are nonnegative (a.s., the calibration), `R` increases along a road
  by at most the corrected cost (`roadR_sub_le`). So `R_A(t_A) ≤ R_A(s) + |C_A(s, t_A)|` and
  `−R_B(t_B) ≤ −R_B(s') + |C_B(t_B, s')|`.
* The meetings lie in their windows where the roads track (`corridor_windowMeeting`), so `s`, `t_A`
  are in the clock window `10` of the low crossing cell, and `t_B`, `s'` in that of the high one.
  The corrected costs are at most the access envelopes of the fixed design `endpointDesign`
  (`abs_correctedCost_le_envelope`).
* At a marked cut, `R` is the centered potential minus the phased gauge of the marked label
  (`roadR_cut`). At a template its mean is zero (`integral_phasedGauge_template`).
So `β E endpoint ≤ E U_low + E U_high ≤ 2 C β` (`endpoint_mean_le`), with `C` the envelope constant for
`endpointDesign`. The envelopes are `localU` almost surely (`PilotAccess.localU_ae_eq`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPhysical

open Integrator Recipes Recipes.Access Closure.Proofs.PilotCorridors Closure.Proofs.PilotCorridors2
  Closure.Proofs.PilotAccess Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-! ### `P_n − h − g` along a road -/

/-- The calibration potential minus `h` minus a road gauge, at an occurrence of a road. -/
def roadR (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ) (h : Plane →L[ℝ] ℝ) (env : Config)
    (R : ParametrizedWalk) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  Calibration.graphPotential B env (Roads.walkPointGraph R u) - h (walkPoint R u) - g u

/-- **The defect step**: where the interval defects are nonnegative, `roadR` increases along a
road by at most the corrected cost. -/
theorem roadR_sub_le {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ} {h : Plane →L[ℝ] ℝ} {env : Config}
    (hdef : ∀ (q : ParametrizedWalk) (a b : ℝ), a ≤ b → 0 ≤ Roads.intervalDefect B env q a b)
    (R : ParametrizedWalk) (g : ℝ → ℝ) {u t : ℝ} (hut : u ≤ t) :
    roadR B h env R g t - roadR B h env R g u ≤ P2.rawOccurrenceCost h env R u t - g t + g u := by
  have hd := hdef R u t hut
  unfold Roads.intervalDefect at hd
  unfold roadR
  rw [Roads.graphPotential_walkPointGraph, Roads.graphPotential_walkPointGraph,
    P2.rawOccurrenceCost_eq h env R hut, map_sub]
  linarith

/-- A constant plus a kernel minus the mean has the constant as mean. -/
theorem const_add_kernel_sub (I : Run P p S) (c : ℝ) (A : Set I.Coord) {f : I.Ω → ℝ}
    (hfm : Measurable f) (hf : Integrable f (I.Q F)) :
    Integrable (fun ω => c + signedKernel (I.Q F) A f ω - ∫ x, f x ∂I.Q F) (I.Q F) ∧
      ∫ ω, (c + signedKernel (I.Q F) A f ω - ∫ x, f x ∂I.Q F) ∂I.Q F = c := by
  have hK : Integrable (signedKernel (I.Q F) A f) (I.Q F) :=
    integrable_signedKernel (World.coordinateLaw I.U I.periods I.plan.phaseSize F) A hf
  have hKi : ∫ x, signedKernel (I.Q F) A f x ∂I.Q F = ∫ x, f x ∂I.Q F :=
    integral_signedKernel (World.coordinateLaw I.U I.periods I.plan.phaseSize F) A hfm hf
  have hcK : Integrable (fun ω => c + signedKernel (I.Q F) A f ω) (I.Q F) :=
    (integrable_const c).add hK
  refine ⟨hcK.sub (integrable_const _), ?_⟩
  rw [integral_sub hcK (integrable_const _), integral_add (integrable_const c) hK, integral_const,
    integral_const, hKi]
  simp

section Gauged

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The mean identity at a template** (found:eq-mean): the phased gauge of a label has the mean
of its centered potential. -/
theorem integral_phasedGauge_template (I : Run P p S)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (l : I.Λ) :
    ∫ ω, phasedGauge hPF hp hMoment hμ I l (withPhases I π ω) ∂I.Q F =
      ∫ ω, Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω) ∂I.Q F := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure (I.Q F)
  have h : (fun ω => phasedGauge hPF hp hMoment hμ I l (withPhases I π ω)) =
      fun ω => (∑ a, meshTermT hPF hp hMoment hμ I π ω₀ l a ω) / (I.plan.phaseSize : ℝ) :=
    funext (phasedGauge_withPhases_eq hPF hp hMoment hμ I π ω₀ l)
  have hmV : ∀ l' : I.Λ,
      Measurable fun ω => Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω) :=
    fun l' => (Recipes.Integrator.measurable_potential hPF hp hMoment hμ I l').comp
      (measurable_withPhases I π)
  have hterm : ∀ a, Integrable (fun ω => meshTermT hPF hp hMoment hμ I π ω₀ l a ω) (I.Q F) ∧
      ∫ ω, meshTermT hPF hp hMoment hμ I π ω₀ l a ω ∂I.Q F =
        ∫ ω, Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω) ∂I.Q F := by
    intro a
    unfold meshTermT
    exact const_add_kernel_sub I _ _ ((hmV l).sub (hmV _))
      ((integrable_potential_withPhases hPF hp hMoment hμ I π l).sub
        (integrable_potential_withPhases hPF hp hMoment hμ I π _))
  rw [h, integral_div, integral_finsetSum _ (fun a _ => (hterm a).1),
    Finset.sum_congr rfl (fun a _ => (hterm a).2), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hm : ((I.plan.phaseSize : ℕ) : ℝ) ≠ 0 := by
    have := I.plan.phaseSize.pos
    positivity
  field_simp

/-- **At a marked cut, `roadR` is the centered potential minus the phased gauge** of the label. -/
theorem roadR_cut (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel) (ξ : I.Ω) (k : ℤ) :
    roadR (Gauges.calibration hPF hp hMoment hμ I.f) I.f.h (RealizedAccess.environment I o ξ)
        (RealizedAccess.road I o ℓ ξ) (RealizedAccess.gauge hPF hp hMoment hμ I o ℓ ξ)
        (cutParameter (RealizedAccess.road I o ℓ ξ) k) =
      Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ℓ k) ξ -
        phasedGauge hPF hp hMoment hμ I (RealizedAccess.label I o ℓ k) ξ := by
  have hg : RealizedAccess.gauge hPF hp hMoment hμ I o ℓ ξ
      (cutParameter (RealizedAccess.road I o ℓ ξ) k) =
      phasedGauge hPF hp hMoment hμ I (RealizedAccess.label I o ℓ k) ξ :=
    P2.interpolatedGauge_cut _ _ _ _ k
  have hpar : Gauges.anchorParameter I (RealizedAccess.label I o ℓ k) ξ =
      cutParameter (RealizedAccess.road I o ℓ ξ) k :=
    Gauges.anchorParameter_zero I _ _ k ξ
  unfold roadR
  rw [hg]
  unfold Gauges.potential Gauges.anchor
  rw [hpar]
  rfl

end Gauged

/-! ### The meetings in their windows -/

/-- **A corridor meeting is a window meeting** at a tracked sample, with the windows of the
nominal crossing. -/
theorem corridor_windowMeeting (hPF : IsIIDWeights P F) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) (Sp : ℕ+)
    (v : Fin 2 → Fin (Sp : ℕ)) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω)
    (hA : ComparisonTracked I o π ω) (hW : WallTracked I o π ω) (k l : ℤ) :
    P1.windowMeeting (((RealizedAccess.corridorLabel Sp v 1 l).index : ℝ) - 4)
      (((RealizedAccess.corridorLabel Sp v 1 l).index : ℝ) + 4)
      (((RealizedAccess.corridorLabel Sp v 0 k).index : ℝ) -
        wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 l).index - 4)
      (((RealizedAccess.corridorLabel Sp v 0 k).index : ℝ) -
        wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 l).index + 4)
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).A k (withPhases I π ω),
        (RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).B l (withPhases I π ω))
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA k l (withPhases I π ω))
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB k l (withPhases I π ω)) := by
  have h := Recipes.Primary.phaseExact_of_dvd I hdiv o
  have hn : (0 : ℝ) < (I.n : ℝ) := by exact_mod_cast I.n.pos
  have hs0 : 0 ≤ Recipes.Primary.slope I := Recipes.Primary.slope_nonneg I
  have hs1 : Recipes.Primary.slope I < 1 / 4 := Deterministic.Slots.geometry_s_lt_real I.plan.g
  have hδ : (1 + Recipes.Primary.slope I) * (8 * (Recipes.Primary.slope I / 1000)) ≤ 4 := by
    nlinarith
  have hmeet : ∀ kA jB : ℤ, ∃ a b, P1.windowMeeting ((jB : ℝ) - 4) ((jB : ℝ) + 4)
      ((kA : ℝ) - wallFraction I o π jB - 4) ((kA : ℝ) - wallFraction I o π jB + 4)
      (RealizedAccess.road I o ⟨0, kA⟩ (withPhases I π ω),
        RealizedAccess.road I o ⟨1, jB⟩ (withPhases I π ω)) a b := by
    intro kA jB
    obtain ⟨a, b, hab⟩ := (Deterministic.Slots.spareMeetings_of_sourceTracking
      (Recipes.Primary.geometry I o)
      (RealizedAccess.road I o ⟨0, kA⟩ (withPhases I π ω)) (fun j => phasedWall I o π j ω)
      (I.n : ℝ) (Recipes.Primary.slope I / 1000) (kA : ℝ) hn
      (fun j => (j : ℝ) * Recipes.Primary.slope I + wallFraction I o π j) (hA kA) hW).nonempty jB
    rw [Recipes.Primary.geometry_s_real, abs_of_nonneg hs0] at hab
    refine ⟨a, b, ?_⟩
    rw [road_wall_withPhases]
    exact windowMeeting_mono hab (by linarith) (by linarith) (by linarith) (by linarith)
  have hca : RealizedAccess.centerLevel I o (RealizedAccess.corridorLabel Sp v 0 k)
      ((RealizedAccess.corridorLabel Sp v 1 l).index,
        (RealizedAccess.corridorLabel Sp v 0 k).index) (withPhases I π ω) - 1 / 2 =
      ((RealizedAccess.corridorLabel Sp v 1 l).index : ℝ) := by
    rw [centerLevel_comparison I o _ rfl]
    ring
  have hcb : RealizedAccess.centerLevel I o (RealizedAccess.corridorLabel Sp v 1 l)
      ((RealizedAccess.corridorLabel Sp v 1 l).index,
        (RealizedAccess.corridorLabel Sp v 0 k).index) (withPhases I π ω) - 1 / 2 =
      ((RealizedAccess.corridorLabel Sp v 0 k).index : ℝ) -
        wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 l).index := by
    rw [centerLevel_wall I o h _ rfl]
    ring
  have hwin : P1.windowMeeting
      (RealizedAccess.centerLevel I o (RealizedAccess.corridorLabel Sp v 0 k)
        ((RealizedAccess.corridorLabel Sp v 1 l).index,
          (RealizedAccess.corridorLabel Sp v 0 k).index) (withPhases I π ω) - 1 / 2 - 4)
      (RealizedAccess.centerLevel I o (RealizedAccess.corridorLabel Sp v 0 k)
        ((RealizedAccess.corridorLabel Sp v 1 l).index,
          (RealizedAccess.corridorLabel Sp v 0 k).index) (withPhases I π ω) - 1 / 2 + 4)
      (RealizedAccess.centerLevel I o (RealizedAccess.corridorLabel Sp v 1 l)
        ((RealizedAccess.corridorLabel Sp v 1 l).index,
          (RealizedAccess.corridorLabel Sp v 0 k).index) (withPhases I π ω) - 1 / 2 - 4)
      (RealizedAccess.centerLevel I o (RealizedAccess.corridorLabel Sp v 1 l)
        ((RealizedAccess.corridorLabel Sp v 1 l).index,
          (RealizedAccess.corridorLabel Sp v 0 k).index) (withPhases I π ω) - 1 / 2 + 4)
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).A k (withPhases I π ω),
        (RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).B l (withPhases I π ω))
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA k l (withPhases I π ω))
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB k l (withPhases I π ω)) := by
    refine meetPair_window _ _ _ _ _ _ ?_
    rw [hca, hcb]
    exact hmeet _ _
  rw [hca, hcb] at hwin
  exact hwin

theorem wallFraction_nonneg (I : Run P p S) (o : Fin 2)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (j : ℤ) : 0 ≤ wallFraction I o π j := by
  unfold wallFraction
  positivity

theorem wallFraction_lt_one (I : Run P p S) (o : Fin 2)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (j : ℤ) : wallFraction I o π j < 1 := by
  unfold wallFraction
  have hm : (0 : ℝ) < ((I.plan.phaseSize : ℕ) : ℝ) := by
    have := I.plan.phaseSize.pos
    positivity
  rw [div_lt_one hm]
  exact_mod_cast (Recipes.Integrator.Envelope.fixedPhase I
    (Gauges.wallCopy I (RealizedAccess.world o) j) π).isLt

/-! ### The design, the anchors and the cells -/

/-- The fixed design of the endpoint envelopes: the corridor road alone, clock window `10`. -/
def endpointDesign : AccessDesign :=
  { τ := 0, type := Fin.elim0, labelRadius := 0, window := 10, mult := 1, supportRadius := 0,
    margin := 0, candidates := 1, markRadius := 0, separation := 0, localRadius := 0,
    gaugeExponent := 0 }

/-- The `A`-corridor of the low endpoint. -/
def lowRoad (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (L : ℝ) (x : P4.Plane) : RoadLabel :=
  RealizedAccess.corridorLabel Sp v 0 (squareLow L x).1

/-- The `B`-corridor of the high endpoint. -/
def highRoad (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (L : ℝ) (x : P4.Plane) : RoadLabel :=
  RealizedAccess.corridorLabel Sp v 1 (squareHigh L x).2

/-- The crossing cell of the low endpoint. -/
def lowCell (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (L : ℝ) (x : P4.Plane) : ℤ × ℤ :=
  ((RealizedAccess.corridorLabel Sp v 1 (squareLow L x).2).index,
    (RealizedAccess.corridorLabel Sp v 0 (squareLow L x).1).index)

/-- The crossing cell of the high endpoint. -/
def highCell (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (L : ℝ) (x : P4.Plane) : ℤ × ℤ :=
  ((RealizedAccess.corridorLabel Sp v 1 (squareHigh L x).2).index,
    (RealizedAccess.corridorLabel Sp v 0 (squareHigh L x).1).index)

/-- The marked anchor before the low meeting window. -/
def lowMark (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (L : ℝ) (x : P4.Plane) : ℤ :=
  (RealizedAccess.corridorLabel Sp v 1 (squareLow L x).2).index - 5

/-- The marked anchor after the high meeting window. -/
def highMark (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (L : ℝ) (x : P4.Plane) : ℤ :=
  (RealizedAccess.corridorLabel Sp v 0 (squareHigh L x).1).index + 5

theorem lowRoad_mem (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (L : ℝ) (x : P4.Plane) :
    lowRoad Sp v L x ∈ nearLabels endpointDesign.labelRadius (lowCell Sp v L x) := by
  unfold nearLabels
  rw [Finset.mem_image]
  exact ⟨(0, 0), by simp [endpointDesign], by simp [lowRoad, lowCell, RealizedAccess.corridorLabel]⟩

theorem highRoad_mem (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (L : ℝ) (x : P4.Plane) :
    highRoad Sp v L x ∈ nearLabels endpointDesign.labelRadius (highCell Sp v L x) := by
  unfold nearLabels
  rw [Finset.mem_image]
  exact ⟨(1, 0), by simp [endpointDesign], by simp [highRoad, highCell, RealizedAccess.corridorLabel]⟩

theorem endpointDesign_window : ((endpointDesign.window : ℕ) : ℝ) = 10 := by
  simp [endpointDesign]

/-! ### The endpoint as a difference of `roadR` -/

section Endpoint

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- `R` at the low anchor: the centered potential minus the phased gauge of the marked label. -/
def anchorLow (I : Run P p S) (o : Fin 2) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (L : ℝ) (x : P4.Plane) (ω : I.Ω) : ℝ :=
  Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o (lowRoad Sp v L x)
      (lowMark Sp v L x)) (withPhases I π ω) -
    phasedGauge hPF hp hMoment hμ I (RealizedAccess.label I o (lowRoad Sp v L x)
      (lowMark Sp v L x)) (withPhases I π ω)

/-- `R` at the high anchor. -/
def anchorHigh (I : Run P p S) (o : Fin 2) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (L : ℝ) (x : P4.Plane) (ω : I.Ω) : ℝ :=
  Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o (highRoad Sp v L x)
      (highMark Sp v L x)) (withPhases I π ω) -
    phasedGauge hPF hp hMoment hμ I (RealizedAccess.label I o (highRoad Sp v L x)
      (highMark Sp v L x)) (withPhases I π ω)

/-- The envelope of the low crossing cell. -/
def envLow (I : Run P p S) (o : Fin 2) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (L : ℝ) (x : P4.Plane) (ω : I.Ω) : ℝ :=
  (RealizedAccess.accessEnvelope hPF hp hMoment hμ endpointDesign I o (lowCell Sp v L x)
    (withPhases I π ω)).toReal

/-- The envelope of the high crossing cell. -/
def envHigh (I : Run P p S) (o : Fin 2) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (L : ℝ) (x : P4.Plane) (ω : I.Ω) : ℝ :=
  (RealizedAccess.accessEnvelope hPF hp hMoment hμ endpointDesign I o (highCell Sp v L x)
    (withPhases I π ω)).toReal

/-- **`β · endpoint = R_A(t_A) − R_B(t_B)`** when the high meeting is a common vertex. -/
theorem beta_mul_endpoint (I : Run P p S) (o : Fin 2) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (L : ℝ) (x : P4.Plane) (ω : I.Ω)
    (hvert : ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).A (squareHigh L x).1
        (withPhases I π ω)).1.1 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA
          (squareHigh L x).1 (squareHigh L x).2 (withPhases I π ω)) =
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).B (squareHigh L x).2
        (withPhases I π ω)).1.1 ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB
          (squareHigh L x).1 (squareHigh L x).2 (withPhases I π ω))) :
    I.β * RealizedAccess.endpoint hPF hp hMoment hμ I o Sp v π L x ω =
      roadR (Gauges.calibration hPF hp hMoment hμ I.f) I.f.h
          (RealizedAccess.environment I o (withPhases I π ω))
          ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).A (squareLow L x).1
            (withPhases I π ω))
          ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).gA (squareLow L x).1
            (withPhases I π ω))
          ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (squareLow L x).1
            (squareLow L x).2 (withPhases I π ω)) -
        roadR (Gauges.calibration hPF hp hMoment hμ I.f) I.f.h
          (RealizedAccess.environment I o (withPhases I π ω))
          ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).B (squareHigh L x).2
            (withPhases I π ω))
          ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).gB (squareHigh L x).2
            (withPhases I π ω))
          ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (squareHigh L x).1
            (squareHigh L x).2 (withPhases I π ω)) := by
  have hβ := I.β_pos
  have hpt : (RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).pt (withPhases I π ω)
      (squareHigh L x) = Roads.walkPointGraph
        ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).B (squareHigh L x).2
          (withPhases I π ω))
        ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (squareHigh L x).1
          (squareHigh L x).2 (withPhases I π ω)) := by
    unfold CorridorGrid.pt
    rw [Roads.walkPointGraph_int, Roads.walkPointGraph_int, hvert]
  have hE : RealizedAccess.endpoint hPF hp hMoment hμ I o Sp v π L x ω =
      -(Calibration.graphIncrement (Gauges.calibration hPF hp hMoment hμ I.f)
          (RealizedAccess.environment I o (withPhases I π ω))
          ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).pt (withPhases I π ω)
            (squareLow L x))
          ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).pt (withPhases I π ω)
            (squareHigh L x)) -
        I.f.h (((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).pt (withPhases I π ω)
            (squareHigh L x)).val -
          ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).pt (withPhases I π ω)
            (squareLow L x)).val) -
        (RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).endGauge (withPhases I π ω)
          (squareHigh L x) +
        (RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).startGauge (withPhases I π ω)
          (squareLow L x)) / I.β := rfl
  rw [hE, hpt]
  have hv : ∀ (R : ParametrizedWalk) (u : ℝ), (Roads.walkPointGraph R u).val = walkPoint R u :=
    fun _ _ => rfl
  simp only [roadR, Calibration.graphIncrement, CorridorGrid.pt, CorridorGrid.startGauge,
    CorridorGrid.endGauge, map_sub, hv]
  field_simp
  ring

/-- **The pointwise endpoint bound** at a tracked sample with nonnegative interval defects. -/
theorem endpoint_pointwise_le (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) (Sp : ℕ+)
    (v : Fin 2 → Fin (Sp : ℕ)) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (L : ℝ)
    (x : P4.Plane) (ω : I.Ω) (hA : ComparisonTracked I o π ω) (hW : WallTracked I o π ω)
    (hdef : ∀ (q : ParametrizedWalk) (a b : ℝ), a ≤ b →
      0 ≤ Roads.intervalDefect (Gauges.calibration hPF hp hMoment hμ I.f)
        (RealizedAccess.environment I o (withPhases I π ω)) q a b) :
    I.β * RealizedAccess.endpoint hPF hp hMoment hμ I o Sp v π L x ω ≤
      anchorLow hPF hp hMoment hμ I o Sp v π L x ω - anchorHigh hPF hp hMoment hμ I o Sp v π L x ω +
        envLow hPF hp hMoment hμ I o Sp v π L x ω + envHigh hPF hp hMoment hμ I o Sp v π L x ω := by
  unfold anchorLow anchorHigh envLow envHigh
  have hPE := Recipes.Primary.phaseExact_of_dvd I hdiv o
  have wlo := corridor_windowMeeting hPF hp hMoment hμ I hdiv o Sp v π ω hA hW
    (squareLow L x).1 (squareLow L x).2
  have whi := corridor_windowMeeting hPF hp hMoment hμ I hdiv o Sp v π ω hA hW
    (squareHigh L x).1 (squareHigh L x).2
  have hend := beta_mul_endpoint hPF hp hMoment hμ I o Sp v π L x ω whi.2.2.2.2
  have eA : roadR (Gauges.calibration hPF hp hMoment hμ I.f) I.f.h
      (RealizedAccess.environment I o (withPhases I π ω))
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).A (squareLow L x).1
        (withPhases I π ω))
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).gA (squareLow L x).1
        (withPhases I π ω)) =
      roadR (Gauges.calibration hPF hp hMoment hμ I.f) I.f.h
        (RealizedAccess.environment I o (withPhases I π ω))
        (RealizedAccess.road I o (lowRoad Sp v L x) (withPhases I π ω))
        (RealizedAccess.gauge hPF hp hMoment hμ I o (lowRoad Sp v L x) (withPhases I π ω)) := rfl
  have eB : roadR (Gauges.calibration hPF hp hMoment hμ I.f) I.f.h
      (RealizedAccess.environment I o (withPhases I π ω))
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).B (squareHigh L x).2
        (withPhases I π ω))
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).gB (squareHigh L x).2
        (withPhases I π ω)) =
      roadR (Gauges.calibration hPF hp hMoment hμ I.f) I.f.h
        (RealizedAccess.environment I o (withPhases I π ω))
        (RealizedAccess.road I o (highRoad Sp v L x) (withPhases I π ω))
        (RealizedAccess.gauge hPF hp hMoment hμ I o (highRoad Sp v L x) (withPhases I π ω)) := rfl
  rw [eA, eB] at hend
  -- the low end
  have hlo1 : ((RealizedAccess.corridorLabel Sp v 1 (squareLow L x).2).index : ℝ) - 4 ≤
      (RealizedAccess.road I o (lowRoad Sp v L x) (withPhases I π ω)).1.2
        ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (squareLow L x).1
          (squareLow L x).2 (withPhases I π ω)) := wlo.1
  have hlo2 : (RealizedAccess.road I o (lowRoad Sp v L x) (withPhases I π ω)).1.2
        ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (squareLow L x).1
          (squareLow L x).2 (withPhases I π ω)) ≤
      ((RealizedAccess.corridorLabel Sp v 1 (squareLow L x).2).index : ℝ) + 4 := wlo.2.1
  have hlm : ((lowMark Sp v L x : ℤ) : ℝ) =
      ((RealizedAccess.corridorLabel Sp v 1 (squareLow L x).2).index : ℝ) - 5 := by
    unfold lowMark
    push_cast
    ring
  have hs : cutParameter (RealizedAccess.road I o (lowRoad Sp v L x) (withPhases I π ω))
      (lowMark Sp v L x) ≤ ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA
        (squareLow L x).1 (squareLow L x).2 (withPhases I π ω) : ℝ) := by
    by_contra h
    push Not at h
    have hc := P1.clock_monotone (RealizedAccess.road I o (lowRoad Sp v L x) (withPhases I π ω))
      h.le
    rw [P1.clock_cutParameter] at hc
    linarith
  have hstep := roadR_sub_le (h := I.f.h) hdef (RealizedAccess.road I o (lowRoad Sp v L x) (withPhases I π ω))
    (RealizedAccess.gauge hPF hp hMoment hμ I o (lowRoad Sp v L x) (withPhases I π ω)) hs
  have hcL : RealizedAccess.centerLevel I o (lowRoad Sp v L x) (lowCell Sp v L x)
      (withPhases I π ω) =
      ((RealizedAccess.corridorLabel Sp v 1 (squareLow L x).2).index : ℝ) + 1 / 2 :=
    centerLevel_comparison I o _ rfl _ π ω
  have hcc := abs_correctedCost_le_envelope hPF hp hMoment hμ endpointDesign I o (lowCell Sp v L x)
    (withPhases I π ω) (le_refl 1) (lowRoad_mem Sp v L x)
    (u := cutParameter (RealizedAccess.road I o (lowRoad Sp v L x) (withPhases I π ω))
      (lowMark Sp v L x))
    (v := ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (squareLow L x).1
      (squareLow L x).2 (withPhases I π ω) : ℝ))
    ⟨by rw [P1.clock_cutParameter, hcL, endpointDesign_window, hlm]; linarith,
      by rw [P1.clock_cutParameter, hcL, endpointDesign_window, hlm]; linarith⟩
    ⟨by rw [hcL, endpointDesign_window]; linarith, by rw [hcL, endpointDesign_window]; linarith⟩
  have hanc := roadR_cut hPF hp hMoment hμ I o (lowRoad Sp v L x) (withPhases I π ω)
    (lowMark Sp v L x)
  unfold RealizedAccess.correctedCost at hcc
  -- the high end
  have hwf0 := wallFraction_nonneg I o π (RealizedAccess.corridorLabel Sp v 1 (squareHigh L x).2).index
  have hwf1 := wallFraction_lt_one I o π
    (RealizedAccess.corridorLabel Sp v 1 (squareHigh L x).2).index
  have hhi1 : ((RealizedAccess.corridorLabel Sp v 0 (squareHigh L x).1).index : ℝ) -
        wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 (squareHigh L x).2).index - 4 ≤
      (RealizedAccess.road I o (highRoad Sp v L x) (withPhases I π ω)).1.2
        ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (squareHigh L x).1
          (squareHigh L x).2 (withPhases I π ω)) := whi.2.2.1
  have hhi2 : (RealizedAccess.road I o (highRoad Sp v L x) (withPhases I π ω)).1.2
        ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (squareHigh L x).1
          (squareHigh L x).2 (withPhases I π ω)) ≤
      ((RealizedAccess.corridorLabel Sp v 0 (squareHigh L x).1).index : ℝ) -
        wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 (squareHigh L x).2).index + 4 :=
    whi.2.2.2.1
  have hhm : ((highMark Sp v L x : ℤ) : ℝ) =
      ((RealizedAccess.corridorLabel Sp v 0 (squareHigh L x).1).index : ℝ) + 5 := by
    unfold highMark
    push_cast
    ring
  have hs' : ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (squareHigh L x).1
        (squareHigh L x).2 (withPhases I π ω) : ℝ) ≤
      cutParameter (RealizedAccess.road I o (highRoad Sp v L x) (withPhases I π ω))
        (highMark Sp v L x) := by
    by_contra h
    push Not at h
    have hc := P1.clock_monotone (RealizedAccess.road I o (highRoad Sp v L x) (withPhases I π ω))
      h.le
    rw [P1.clock_cutParameter] at hc
    linarith
  have hstep' := roadR_sub_le (h := I.f.h) hdef
    (RealizedAccess.road I o (highRoad Sp v L x) (withPhases I π ω))
    (RealizedAccess.gauge hPF hp hMoment hμ I o (highRoad Sp v L x) (withPhases I π ω)) hs'
  have hcH : RealizedAccess.centerLevel I o (highRoad Sp v L x) (highCell Sp v L x)
      (withPhases I π ω) =
      ((RealizedAccess.corridorLabel Sp v 0 (squareHigh L x).1).index : ℝ) + 1 / 2 -
        wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 (squareHigh L x).2).index :=
    centerLevel_wall I o hPE _ rfl _ π ω
  have hcc' := abs_correctedCost_le_envelope hPF hp hMoment hμ endpointDesign I o
    (highCell Sp v L x) (withPhases I π ω) (le_refl 1) (highRoad_mem Sp v L x)
    (u := ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (squareHigh L x).1
      (squareHigh L x).2 (withPhases I π ω) : ℝ))
    (v := cutParameter (RealizedAccess.road I o (highRoad Sp v L x) (withPhases I π ω))
      (highMark Sp v L x))
    ⟨by rw [hcH, endpointDesign_window]; linarith, by rw [hcH, endpointDesign_window]; linarith⟩
    ⟨by rw [P1.clock_cutParameter, hcH, endpointDesign_window, hhm]; linarith,
      by rw [P1.clock_cutParameter, hcH, endpointDesign_window, hhm]; linarith⟩
  have hanc' := roadR_cut hPF hp hMoment hμ I o (highRoad Sp v L x) (withPhases I π ω)
    (highMark Sp v L x)
  unfold RealizedAccess.correctedCost at hcc'
  have a1 := le_abs_self (P2.rawOccurrenceCost I.f.h
      (RealizedAccess.environment I o (withPhases I π ω))
      (RealizedAccess.road I o (lowRoad Sp v L x) (withPhases I π ω))
      (cutParameter (RealizedAccess.road I o (lowRoad Sp v L x) (withPhases I π ω))
        (lowMark Sp v L x))
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (squareLow L x).1
        (squareLow L x).2 (withPhases I π ω)) -
    RealizedAccess.gauge hPF hp hMoment hμ I o (lowRoad Sp v L x) (withPhases I π ω)
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mA (squareLow L x).1
        (squareLow L x).2 (withPhases I π ω)) +
    RealizedAccess.gauge hPF hp hMoment hμ I o (lowRoad Sp v L x) (withPhases I π ω)
      (cutParameter (RealizedAccess.road I o (lowRoad Sp v L x) (withPhases I π ω))
        (lowMark Sp v L x)))
  have a2 := le_abs_self (P2.rawOccurrenceCost I.f.h
      (RealizedAccess.environment I o (withPhases I π ω))
      (RealizedAccess.road I o (highRoad Sp v L x) (withPhases I π ω))
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (squareHigh L x).1
        (squareHigh L x).2 (withPhases I π ω))
      (cutParameter (RealizedAccess.road I o (highRoad Sp v L x) (withPhases I π ω))
        (highMark Sp v L x)) -
    RealizedAccess.gauge hPF hp hMoment hμ I o (highRoad Sp v L x) (withPhases I π ω)
      (cutParameter (RealizedAccess.road I o (highRoad Sp v L x) (withPhases I π ω))
        (highMark Sp v L x)) +
    RealizedAccess.gauge hPF hp hMoment hμ I o (highRoad Sp v L x) (withPhases I π ω)
      ((RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).mB (squareHigh L x).1
        (squareHigh L x).2 (withPhases I π ω)))
  linarith

end Endpoint

/-! ### The mean -/

/-- **The signed endpoint mean**: with `C` the envelope constant of
`endpointDesign`, `E endpoint ≤ 2 C`. -/
theorem endpoint_mean_le (hPF : IsIIDWeights P F) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ)) (o : Fin 2)
    (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (L : ℝ) (x : P4.Plane)
    (hint : Integrable (RealizedAccess.endpoint hPF hp hMoment hμ I o Sp v π L x) (I.Q F))
    {C : ℝ} (hC : 0 ≤ C)
    (hU : ∀ (c : ℤ × ℤ) (π' : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)),
      ∫⁻ ω, RealizedAccess.localU hPF hp hMoment hμ endpointDesign I o c (withPhases I π' ω) ∂I.Q F ≤
        ENNReal.ofReal (C * I.β)) :
    ∫ ω, RealizedAccess.endpoint hPF hp hMoment hμ I o Sp v π L x ω ∂I.Q F ≤ 2 * C := by
  have hβ := I.β_pos
  -- the envelope means
  have hUmean : ∀ c, Integrable (fun ω => (RealizedAccess.accessEnvelope hPF hp hMoment hμ
      endpointDesign I o c (withPhases I π ω)).toReal) (I.Q F) ∧
      ∫ ω, (RealizedAccess.accessEnvelope hPF hp hMoment hμ endpointDesign I o c
        (withPhases I π ω)).toReal ∂I.Q F ≤ C * I.β := by
    intro c
    have hm : Measurable fun ω => RealizedAccess.accessEnvelope hPF hp hMoment hμ endpointDesign I o
        c (withPhases I π ω) :=
      (measurable_accessEnvelope hPF hp hMoment hμ endpointDesign I o c).comp
        (measurable_withPhases I π)
    have heq : ∫⁻ ω, RealizedAccess.accessEnvelope hPF hp hMoment hμ endpointDesign I o c
        (withPhases I π ω) ∂I.Q F = ∫⁻ ω, RealizedAccess.localU hPF hp hMoment hμ endpointDesign I o
          c (withPhases I π ω) ∂I.Q F :=
      lintegral_congr_ae (localU_ae_eq hPF hp hMoment hμ endpointDesign I hdiv hfine o c π).symm
    have hle : ∫⁻ ω, RealizedAccess.accessEnvelope hPF hp hMoment hμ endpointDesign I o c
        (withPhases I π ω) ∂I.Q F ≤ ENNReal.ofReal (C * I.β) := heq ▸ hU c π
    have hne := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hne, ?_⟩
    rw [integral_toReal hm.aemeasurable (ae_lt_top hm hne)]
    calc _ ≤ (ENNReal.ofReal (C * I.β)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = C * I.β := ENNReal.toReal_ofReal (by positivity)
  -- the almost sure pointwise bound
  have hdefae : ∀ᵐ ω ∂I.Q F, ∀ (q : ParametrizedWalk) (a b : ℝ), a ≤ b →
      0 ≤ Roads.intervalDefect (Gauges.calibration hPF hp hMoment hμ I.f)
        (RealizedAccess.environment I o (withPhases I π ω)) q a b := by
    have h := (Recipes.Integrator.measurePreserving_environment hPF I
      (RealizedAccess.world o)).quasiMeasurePreserving.ae
      (Roads.ae_all_intervalDefect_nonneg (Gauges.calibration_spec hPF hp hMoment hμ I.f))
    filter_upwards [h] with ω hω
    have he : RealizedAccess.environment I o (withPhases I π ω) =
        Gauges.environment I (RealizedAccess.world o) ω :=
      Recipes.Integrator.Envelope.environment_withPhases I _ _ π ω
    rw [he]
    exact hω
  have hpt := (ae_tracked I hPF hdiv o π).and hdefae
  -- integrability of the parts
  have hAL : Integrable (anchorLow hPF hp hMoment hμ I o Sp v π L x) (I.Q F) :=
    (integrable_potential_withPhases hPF hp hMoment hμ I π _).sub
      (integrable_phasedGauge_template hPF hp hMoment hμ I π _)
  have hAH : Integrable (anchorHigh hPF hp hMoment hμ I o Sp v π L x) (I.Q F) :=
    (integrable_potential_withPhases hPF hp hMoment hμ I π _).sub
      (integrable_phasedGauge_template hPF hp hMoment hμ I π _)
  have hEL : Integrable (envLow hPF hp hMoment hμ I o Sp v π L x) (I.Q F) :=
    (hUmean (lowCell Sp v L x)).1
  have hEH : Integrable (envHigh hPF hp hMoment hμ I o Sp v π L x) (I.Q F) :=
    (hUmean (highCell Sp v L x)).1
  have hA0 : ∫ ω, anchorLow hPF hp hMoment hμ I o Sp v π L x ω ∂I.Q F = 0 := by
    unfold anchorLow
    rw [integral_sub (integrable_potential_withPhases hPF hp hMoment hμ I π _)
      (integrable_phasedGauge_template hPF hp hMoment hμ I π _), integral_phasedGauge_template]
    ring
  have hB0 : ∫ ω, anchorHigh hPF hp hMoment hμ I o Sp v π L x ω ∂I.Q F = 0 := by
    unfold anchorHigh
    rw [integral_sub (integrable_potential_withPhases hPF hp hMoment hμ I π _)
      (integrable_phasedGauge_template hPF hp hMoment hμ I π _), integral_phasedGauge_template]
    ring
  have hI12 : Integrable (fun ω => anchorLow hPF hp hMoment hμ I o Sp v π L x ω -
      anchorHigh hPF hp hMoment hμ I o Sp v π L x ω) (I.Q F) := hAL.sub hAH
  have hI3 : Integrable (fun ω => anchorLow hPF hp hMoment hμ I o Sp v π L x ω -
      anchorHigh hPF hp hMoment hμ I o Sp v π L x ω + envLow hPF hp hMoment hμ I o Sp v π L x ω)
      (I.Q F) := hI12.add hEL
  have hI4 : Integrable (fun ω => anchorLow hPF hp hMoment hμ I o Sp v π L x ω -
      anchorHigh hPF hp hMoment hμ I o Sp v π L x ω + envLow hPF hp hMoment hμ I o Sp v π L x ω +
        envHigh hPF hp hMoment hμ I o Sp v π L x ω) (I.Q F) := hI3.add hEH
  have hmono : ∫ ω, I.β * RealizedAccess.endpoint hPF hp hMoment hμ I o Sp v π L x ω ∂I.Q F ≤
      ∫ ω, (anchorLow hPF hp hMoment hμ I o Sp v π L x ω -
        anchorHigh hPF hp hMoment hμ I o Sp v π L x ω + envLow hPF hp hMoment hμ I o Sp v π L x ω +
          envHigh hPF hp hMoment hμ I o Sp v π L x ω) ∂I.Q F :=
    integral_mono_ae (hint.const_mul I.β) hI4 (by
      filter_upwards [hpt] with ω hω
      exact endpoint_pointwise_le hPF hp hMoment hμ I hdiv o Sp v π L x ω hω.1.1 hω.1.2 hω.2)
  rw [integral_add hI3 hEH, integral_add hI12 hEL, integral_sub hAL hAH, integral_const_mul, hA0,
    hB0] at hmono
  have h1 : ∫ ω, envLow hPF hp hMoment hμ I o Sp v π L x ω ∂I.Q F ≤ C * I.β :=
    (hUmean (lowCell Sp v L x)).2
  have h2 : ∫ ω, envHigh hPF hp hMoment hμ I o Sp v π L x ω ∂I.Q F ≤ C * I.β :=
    (hUmean (highCell Sp v L x)).2
  have key : I.β * ∫ ω, RealizedAccess.endpoint hPF hp hMoment hμ I o Sp v π L x ω ∂I.Q F ≤
      I.β * (2 * C) := by
    linarith
  exact le_of_mul_le_mul_left key hβ

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPhysical
