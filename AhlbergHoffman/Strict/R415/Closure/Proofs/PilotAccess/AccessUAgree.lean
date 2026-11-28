/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessGauge
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessTransport
public import AhlbergHoffman.Strict.R415.Closure.Defs.LocalizedAccess
import Mathlib.Tactic

/-! # The access envelope agrees with its local kernel

For a near label of a cell, two samples agreeing on the declared neighbourhood, the first of whose
roads tracks its nominal line, have window-shifted roads with the same windows, gauges, walk points
and raw costs up to the index shift (`near_transport`). The suprema of the access envelope are then
equal term by term (`accessEnvelope_congr`). At a phase template, almost every sample has tracking
roads for every near label (`ae_tracking_withPhases`), so the envelope is constant along the merges
defining its kernel and equals it (`localU_ae_eq`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access AhlbergHoffman.Strict.R415.Closure
  AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
  AhlbergHoffman.Strict.R415.Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem centerLevel_congr (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel) (c : ℤ × ℤ) {x x' : I.Ω}
    (hph : Gauges.phase I (RealizedAccess.copy I o ℓ) x =
      Gauges.phase I (RealizedAccess.copy I o ℓ) x') :
    RealizedAccess.centerLevel I o ℓ c x = RealizedAccess.centerLevel I o ℓ c x' := by
  simp only [RealizedAccess.centerLevel, Gauges.displacement, hph]

theorem phasedRadius_ge (I : Run P p S) : (20 : ℝ) ≤ phasedRadius I := by
  have h : 20 ≤ phasedRadius I := by unfold phasedRadius; omega
  exact_mod_cast h

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-! ### Transport along a near label -/

/-- **Transport along a near label.** -/
theorem near_transport (I : Run P p S)
    (hdiv : Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (hfine : Fine I) (o : Fin 2)
    {Lr W R : ℕ} (c : ℤ × ℤ) {ℓ : RoadLabel} (hℓ : ℓ ∈ nearLabels Lr c) {x x' : I.Ω}
    (hagree : ∀ q ∈ RealizedAccess.neighborhood I o R c, x q = x' q)
    (htr : ∀ u, ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint (RealizedAccess.road I o ℓ x) u -
      toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) -
        (RealizedAccess.road I o ℓ x).1.2 u •
          Recipes.Integrator.copyDirection I (RealizedAccess.copy I o ℓ))‖ ≤ (I.plan.g.s : ℝ) / 1000)
    (hLR : Lr ≤ R) (hR : 4 * (phasedRadius I : ℝ) + ((W : ℝ) + 2) + Lr + 5 ≤ R) :
    ∃ d : ℤ,
      (∀ u, RealizedAccess.InWindow I o W ℓ c x' u ↔
        RealizedAccess.InWindow I o W ℓ c x (u - d)) ∧
      (∀ u, RealizedAccess.InWindow I o W ℓ c x u →
        RealizedAccess.gauge hPF hp hMoment hμ I o ℓ x' (u + d) =
          RealizedAccess.gauge hPF hp hMoment hμ I o ℓ x u ∧
        walkPoint (RealizedAccess.road I o ℓ x') (u + d) =
          walkPoint (RealizedAccess.road I o ℓ x) u) ∧
      (∀ u t, RealizedAccess.InWindow I o W ℓ c x u → RealizedAccess.InWindow I o W ℓ c x t →
        P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o x')
            (RealizedAccess.road I o ℓ x') (u + d) (t + d) =
          P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o x)
            (RealizedAccess.road I o ℓ x) u t) := by
  have hpR := phasedRadius_ge I
  obtain ⟨cl, hcl⟩ : ∃ cl, RealizedAccess.centerLevel I o ℓ c x = cl := ⟨_, rfl⟩
  have hcl' : RealizedAccess.centerLevel I o ℓ c x' = cl :=
    (centerLevel_congr I o ℓ c (phase_copy_agree I o c hℓ hLR hagree)).symm.trans hcl
  have hA : |(cl - W - 2) - RealizedAccess.centerLevel I o ℓ c x| ≤ (W : ℝ) + 2 := by
    rw [hcl, abs_le]; constructor <;> linarith
  have hB : |(cl + W + 2) - RealizedAccess.centerLevel I o ℓ c x| ≤ (W : ℝ) + 2 := by
    rw [hcl, abs_le]; constructor <;> linarith
  obtain ⟨d, hw⟩ := windowShift_near I hdiv hfine o c hℓ hLR hagree (by linarith) hA hB
    (by linarith)
  have henv := fun k hk1 hk2 =>
    env_agree_near I hdiv hfine o c hℓ hagree htr hA hB (by linarith) k hk1 hk2
  have hG : ∀ i : ℤ, |(i : ℝ) - cl| ≤ (W : ℝ) + 2 →
      RealizedAccess.markedGauge hPF hp hMoment hμ I o ℓ x' i =
        RealizedAccess.markedGauge hPF hp hMoment hμ I o ℓ x i := fun i hi =>
    (phasedGauge_label_agree hPF hp hMoment hμ I hdiv o c hℓ hagree (by rwa [hcl]) hLR hR).symm
  set Rd := RealizedAccess.road I o ℓ x with hRd
  -- facts at window parameters
  have hwinx : ∀ u, RealizedAccess.InWindow I o W ℓ c x u ↔
      Rd.1.2 u ∈ Icc (cl - W) (cl + W) := by
    intro u
    simp only [RealizedAccess.InWindow, hcl, Rd]
  have hpar : ∀ u, RealizedAccess.InWindow I o W ℓ c x u →
      cutParameter Rd (cl - W - 2) ≤ u ∧ u < P1.lastParameter Rd (cl + W + 2) := by
    intro u hu
    rw [hwinx] at hu
    refine ⟨(P1.cutParameter_le_iff Rd _ u).mpr (by linarith [hu.1]), ?_⟩
    by_contra hcon
    push Not at hcon
    have h := P1.clock_monotone Rd hcon
    rw [P1.clock_lastParameter] at h
    linarith [hu.2]
  refine ⟨d, fun u => ?_, fun u hu => ?_, fun u t hu ht => ?_⟩
  · simp only [RealizedAccess.InWindow, hcl, hcl']
    exact windowShift_mem_iff hw (by linarith) (by linarith) (by linarith) u
  · obtain ⟨h1, h2⟩ := hpar u hu
    have hu' := (hwinx u).mp hu
    have hfl1 := Int.floor_le (Rd.1.2 u)
    have hfl2 := Int.lt_floor_add_one (Rd.1.2 u)
    refine ⟨?_, ?_⟩
    · unfold RealizedAccess.gauge
      refine interpolatedGauge_shift I.f.h hw henv (by linarith [hu'.1]) (by linarith [hu'.2])
        (hG _ ?_) (hG _ ?_)
      · rw [abs_le]; constructor <;> linarith [hu'.1, hu'.2]
      · push_cast
        rw [abs_le]; constructor <;> linarith [hu'.1, hu'.2]
    · refine walkPoint_eq_of_windowShift hw (Int.floor_mono h1) ?_
      have hlt : (⌊u⌋ : ℝ) < ⌈P1.lastParameter Rd (cl + W + 2)⌉ :=
        lt_of_le_of_lt (Int.floor_le u) (lt_of_lt_of_le h2 (Int.le_ceil _))
      have hlt' : ⌊u⌋ < ⌈P1.lastParameter Rd (cl + W + 2)⌉ := by exact_mod_cast hlt
      omega
  · obtain ⟨hu1, hu2⟩ := hpar u hu
    obtain ⟨ht1, ht2⟩ := hpar t ht
    have mu := mem_shiftRange hu1 hu2.le
    have mt := mem_shiftRange ht1 ht2.le
    exact rawOccurrenceCost_shift I.f.h hw henv mu.1 mu.2 mt.1 mt.2

/-! ### The suprema of the access envelope -/

theorem costSup_congr (I : Run P p S) (o : Fin 2) {W : ℕ} (c : ℤ × ℤ) {ℓ : RoadLabel} {x x' : I.Ω}
    {d : ℤ}
    (hwin : ∀ u, RealizedAccess.InWindow I o W ℓ c x' u ↔
      RealizedAccess.InWindow I o W ℓ c x (u - d))
    (hgw : ∀ u, RealizedAccess.InWindow I o W ℓ c x u →
      RealizedAccess.gauge hPF hp hMoment hμ I o ℓ x' (u + d) =
        RealizedAccess.gauge hPF hp hMoment hμ I o ℓ x u ∧
      walkPoint (RealizedAccess.road I o ℓ x') (u + d) = walkPoint (RealizedAccess.road I o ℓ x) u)
    (hraw : ∀ u t, RealizedAccess.InWindow I o W ℓ c x u → RealizedAccess.InWindow I o W ℓ c x t →
      P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o x')
          (RealizedAccess.road I o ℓ x') (u + d) (t + d) =
        P2.rawOccurrenceCost I.f.h (RealizedAccess.environment I o x)
          (RealizedAccess.road I o ℓ x) u t) :
    (⨆ (u : ℝ) (t : ℝ)
        (_ : RealizedAccess.InWindow I o W ℓ c x' u ∧ RealizedAccess.InWindow I o W ℓ c x' t),
        ENNReal.ofReal |RealizedAccess.correctedCost hPF hp hMoment hμ I o ℓ x' u t|) =
      ⨆ (u : ℝ) (t : ℝ)
        (_ : RealizedAccess.InWindow I o W ℓ c x u ∧ RealizedAccess.InWindow I o W ℓ c x t),
        ENNReal.ofReal |RealizedAccess.correctedCost hPF hp hMoment hμ I o ℓ x u t| := by
  refine iSup_shift₂ (d : ℝ) (d : ℝ) (fun u t => ?_) (fun u t h => ?_)
  · rw [hwin, hwin]
  · simp only [RealizedAccess.correctedCost]
    rw [hraw u t h.1 h.2, (hgw t h.2).1, (hgw u h.1).1]

theorem switchSup_congr (I : Run P p S) (o : Fin 2) {W : ℕ} (c : ℤ × ℤ) {ℓ ℓ' : RoadLabel}
    {x x' : I.Ω} {d d' : ℤ}
    (hwin : ∀ u, RealizedAccess.InWindow I o W ℓ c x' u ↔
      RealizedAccess.InWindow I o W ℓ c x (u - d))
    (hgw : ∀ u, RealizedAccess.InWindow I o W ℓ c x u →
      RealizedAccess.gauge hPF hp hMoment hμ I o ℓ x' (u + d) =
        RealizedAccess.gauge hPF hp hMoment hμ I o ℓ x u ∧
      walkPoint (RealizedAccess.road I o ℓ x') (u + d) = walkPoint (RealizedAccess.road I o ℓ x) u)
    (hwin' : ∀ v, RealizedAccess.InWindow I o W ℓ' c x' v ↔
      RealizedAccess.InWindow I o W ℓ' c x (v - d'))
    (hgw' : ∀ v, RealizedAccess.InWindow I o W ℓ' c x v →
      RealizedAccess.gauge hPF hp hMoment hμ I o ℓ' x' (v + d') =
        RealizedAccess.gauge hPF hp hMoment hμ I o ℓ' x v ∧
      walkPoint (RealizedAccess.road I o ℓ' x') (v + d') =
        walkPoint (RealizedAccess.road I o ℓ' x) v) :
    (⨆ (u : ℝ) (v : ℝ) (_ : RealizedAccess.InWindow I o W ℓ c x' u ∧
        RealizedAccess.InWindow I o W ℓ' c x' v ∧
        walkPoint (RealizedAccess.road I o ℓ x') u = walkPoint (RealizedAccess.road I o ℓ' x') v),
        ENNReal.ofReal |RealizedAccess.gauge hPF hp hMoment hμ I o ℓ x' u -
          RealizedAccess.gauge hPF hp hMoment hμ I o ℓ' x' v|) =
      ⨆ (u : ℝ) (v : ℝ) (_ : RealizedAccess.InWindow I o W ℓ c x u ∧
        RealizedAccess.InWindow I o W ℓ' c x v ∧
        walkPoint (RealizedAccess.road I o ℓ x) u = walkPoint (RealizedAccess.road I o ℓ' x) v),
        ENNReal.ofReal |RealizedAccess.gauge hPF hp hMoment hμ I o ℓ x u -
          RealizedAccess.gauge hPF hp hMoment hμ I o ℓ' x v| := by
  refine iSup_shift₂ (d : ℝ) (d' : ℝ) (fun u v => ?_) (fun u v h => ?_)
  · constructor
    · rintro ⟨h1, h2, h3⟩
      have h1' := (hwin u).mp h1
      have h2' := (hwin' v).mp h2
      refine ⟨h1', h2', ?_⟩
      have e1 := (hgw _ h1').2
      have e2 := (hgw' _ h2').2
      rw [sub_add_cancel] at e1 e2
      rw [← e1, ← e2, h3]
    · rintro ⟨h1, h2, h3⟩
      have e1 := (hgw _ h1).2
      have e2 := (hgw' _ h2).2
      rw [sub_add_cancel] at e1 e2
      refine ⟨(hwin u).mpr h1, (hwin' v).mpr h2, ?_⟩
      rw [e1, e2, h3]
  · obtain ⟨h1, h2, -⟩ := h
    rw [(hgw u h1).1, (hgw' v h2).1]

/-- **The access envelope reads only the declared neighbourhood** of its cell, at a sample whose
near roads track their nominal lines. -/
theorem accessEnvelope_congr (D : AccessDesign) (I : Run P p S)
    (hdiv : Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (hfine : Fine I) (o : Fin 2)
    (c : ℤ × ℤ) {R : ℕ} {x x' : I.Ω}
    (hagree : ∀ q ∈ RealizedAccess.neighborhood I o R c, x q = x' q)
    (htr : ∀ ℓ ∈ nearLabels D.labelRadius c, ∀ u,
      ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint (RealizedAccess.road I o ℓ x) u -
        toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) -
          (RealizedAccess.road I o ℓ x).1.2 u •
            Recipes.Integrator.copyDirection I (RealizedAccess.copy I o ℓ))‖ ≤
        (I.plan.g.s : ℝ) / 1000)
    (hLR : D.labelRadius ≤ R)
    (hR : 4 * (phasedRadius I : ℝ) + ((D.window : ℝ) + 2) + D.labelRadius + 5 ≤ R) :
    RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c x' =
      RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c x := by
  unfold RealizedAccess.accessEnvelope
  refine congrArg ((D.mult : ℝ≥0∞) * ·) (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    obtain ⟨d, hwin, hgw, hraw⟩ := near_transport hPF hp hMoment hμ I hdiv hfine o (W := D.window)
      c hℓ hagree (htr ℓ hℓ) hLR hR
    exact costSup_congr hPF hp hMoment hμ I o c hwin hgw hraw
  · refine Finset.sum_congr rfl fun ℓ hℓ => Finset.sum_congr rfl fun ℓ' hℓ' => ?_
    obtain ⟨d, hwin, hgw, -⟩ := near_transport hPF hp hMoment hμ I hdiv hfine o (W := D.window)
      c hℓ hagree (htr ℓ hℓ) hLR hR
    obtain ⟨d', hwin', hgw', -⟩ := near_transport hPF hp hMoment hμ I hdiv hfine o (W := D.window)
      c hℓ' hagree (htr ℓ' hℓ') hLR hR
    exact switchSup_congr hPF hp hMoment hμ I o c hwin hgw hwin' hgw'

end Gauged

/-! ### Tracking at a phase template -/

theorem withPhases_spatial (I : Run P p S) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (ω : I.Ω) {q : I.Coord} (hq : q ∈ spatialSet I) : withPhases I π ω q = ω q := by
  rcases q with e | r | k
  · rfl
  · rfl
  · exact absurd rfl (hq k)

theorem roadAtPhase_withPhases (I : Run P p S)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) {w : WorldKey}
    {r : RoadCopy I.periods I.plan.phaseSize} (hr : r.1.1 = w) (a : Fin (I.plan.phaseSize : ℕ))
    (ω : I.Ω) :
    Gauges.roadAtPhase I w r a (withPhases I π ω) = Gauges.roadAtPhase I w r a ω :=
  PilotReplacement.roadAtPhase_world_congr I w r hr a
    (fun _ hq => withPhases_spatial I π ω (worldCoords_spatial I w hq))

/-- **At a phase template, almost every sample has tracking near roads.** -/
theorem ae_tracking_withPhases {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (I : Run P p S) (o : Fin 2) (Lr : ℕ) (c : ℤ × ℤ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    ∀ᵐ ω ∂I.Q F, ∀ ℓ ∈ nearLabels Lr c, ∀ u,
      ‖I.plan.g.frame ((1 / (I.n : ℝ)) •
        (walkPoint (RealizedAccess.road I o ℓ (withPhases I π ω)) u -
          toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) (withPhases I π ω))) -
          (RealizedAccess.road I o ℓ (withPhases I π ω)).1.2 u •
            Recipes.Integrator.copyDirection I (RealizedAccess.copy I o ℓ))‖ ≤
        (I.plan.g.s : ℝ) / 1000 := by
  rw [Filter.eventually_all_finset]
  intro ℓ _
  have h := ae_all_iff.mpr (fun a => Recipes.Integrator.ae_roadAtPhase_tracking hPF I
    (RealizedAccess.world o) (RealizedAccess.copy I o ℓ) a)
  filter_upwards [h] with ω hω
  have h2 := hω (Gauges.phase I (RealizedAccess.copy I o ℓ) (withPhases I π ω))
  rw [← roadAtPhase_withPhases I π (copy_world I o ℓ)] at h2
  exact h2

theorem envelopeRadius_bound (D : AccessDesign) (I : Run P p S) :
    4 * (phasedRadius I : ℝ) + ((D.window : ℝ) + 2) + D.labelRadius + 5 ≤
      RealizedAccess.envelopeRadius D I.plan.H := by
  have h : 4 * phasedRadius I + (D.window + 2) + D.labelRadius + 5 ≤
      RealizedAccess.envelopeRadius D I.plan.H := by
    unfold phasedRadius RealizedAccess.envelopeRadius
    omega
  exact_mod_cast h

theorem labelRadius_le_envelopeRadius (D : AccessDesign) (I : Run P p S) :
    D.labelRadius ≤ RealizedAccess.envelopeRadius D I.plan.H := by
  unfold RealizedAccess.envelopeRadius
  omega

/-! ### The local kernel of the access envelope -/

/-- **The access envelope equals its local product kernel** at almost every sample of a
phase template. -/
theorem localU_ae_eq {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ) (D : AccessDesign)
    (I : Run P p S) (hdiv : Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : Fine I) (o : Fin 2) (c : ℤ × ℤ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    (fun ω => RealizedAccess.localU hPF hp hMoment hμ D I o c (withPhases I π ω)) =ᵐ[I.Q F]
      fun ω => RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c (withPhases I π ω) := by
  filter_upwards [ae_tracking_withPhases hPF I o D.labelRadius c π] with ω hω
  have hconst : ∀ y, RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c
      (merge (RealizedAccess.neighborhood I o (RealizedAccess.envelopeRadius D I.plan.H) c)
        (withPhases I π ω) y) =
      RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c (withPhases I π ω) := fun y =>
    accessEnvelope_congr hPF hp hMoment hμ D I hdiv hfine o c
      (fun q hq => (ite_eq_left hq).symm) hω (labelRadius_le_envelopeRadius D I)
      (envelopeRadius_bound D I)
  simp only [RealizedAccess.localU, spatialKernel, hconst, lintegral_const, measure_univ, mul_one]

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
