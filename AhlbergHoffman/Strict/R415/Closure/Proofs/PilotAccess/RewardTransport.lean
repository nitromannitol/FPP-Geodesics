/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessUAgree
import Mathlib.Tactic

/-! # Transport along a near label for samples agreeing near its window

The transport lemmas for near labels of an access cell (`windowShift_near`, `env_agree_near`, `phasedGauge_label_agree`,
`near_transport`) assume agreement on a whole cell neighbourhood, whose spatial radius must exceed
`4 R_H` only because it also lists the reference wall phases. Here the two samples agree on every phase
coordinate and on the spatial coordinates within `ε` of the label's nominal line at clocks within `M` of
its center level (`AgreeNear`). With `ε ≥ R_H + 4` and `M ≥ W + 3` the same conclusions hold
(`near_transport'`).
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

/-- Two samples agree on every phase coordinate and on the spatial coordinates within `ε` of the
nominal line of the label `ℓ` at clocks within `M` of its center level at the cell `c` (measured at
the first sample). -/
def AgreeNear (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel) (c : ℤ × ℤ) (M ε : ℝ) (x x' : I.Ω) :
    Prop :=
  (∀ k, x (phaseCoord I k) = x' (phaseCoord I k)) ∧
    ∀ q ∈ spatialSet I, ∀ t : ℝ, |t - RealizedAccess.centerLevel I o ℓ c x| ≤ M →
      (∀ i, |meshV I o (Gauges.primitiveLocation I q) i -
        meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) i -
          t * (Pi.single (labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) i| ≤ ε) → x q = x' q

theorem AgreeNear.mono {I : Run P p S} {o : Fin 2} {ℓ : RoadLabel} {c : ℤ × ℤ} {M ε M' ε' : ℝ}
    {x x' : I.Ω} (h : AgreeNear I o ℓ c M ε x x') (hM : M' ≤ M) (hε : ε' ≤ ε) :
    AgreeNear I o ℓ c M' ε' x x' :=
  ⟨h.1, fun q hq t ht hloc => h.2 q hq t (ht.trans hM) fun i => (hloc i).trans hε⟩

theorem phase_copy_agree' (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel) {x x' : I.Ω}
    (hph : ∀ k, x (phaseCoord I k) = x' (phaseCoord I k)) :
    Gauges.phase I (RealizedAccess.copy I o ℓ) x = Gauges.phase I (RealizedAccess.copy I o ℓ) x' :=
  PilotReplacement.phase_congr I _ (hph _)

/-- **Window shifts of near roads**, for samples agreeing near the window. -/
theorem windowShift_near' (I : Run P p S) (hfine : Fine I) (o : Fin 2)
    (c : ℤ × ℤ) {ℓ : RoadLabel} {x x' : I.Ω} {M ε : ℝ}
    (hagree : AgreeNear I o ℓ c M ε x x') (hε : 21 ≤ ε) {a₀ b₀ : ℝ} (hab : a₀ < b₀)
    (ha : |a₀ - RealizedAccess.centerLevel I o ℓ c x| ≤ M)
    (hb : |b₀ - RealizedAccess.centerLevel I o ℓ c x| ≤ M) :
    ∃ d, PilotReplacement.WindowShift (RealizedAccess.road I o ℓ x) (RealizedAccess.road I o ℓ x')
      a₀ b₀ d := by
  have hph := phase_copy_agree' I o ℓ hagree.1
  have hdir : comparisonFrame I o (Recipes.Integrator.LocalComparison.direction I
      (Gauges.copyOrientation I (RealizedAccess.copy I o ℓ))) = Pi.single (labAxis ℓ) 1 := by
    rw [← copyDirection_eq_direction]
    exact comparisonFrame_copyDirection I o ℓ
  have htt : ∀ t ∈ Icc a₀ b₀, |t - RealizedAccess.centerLevel I o ℓ c x| ≤ M := by
    intro t ht
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith [ht.1, ht.2, ha.1, hb.2]
  rw [road_eq_roadAtPhase, road_eq_roadAtPhase, ← hph, roadAtPhase_eq_world,
    nominal_add_offset_phase]
  refine PilotReplacement.worldRoad_windowShift I _ _ _ _ _ hab {q | x q = x' q} ?_ ?_ x x'
    (fun q hq => hq)
  · intro e he
    obtain ⟨x₁, y₁, hxy, θ, t, ht, htube⟩ := he
    have hadj : grid.Adj x₁ y₁ := by simpa only [hxy, SimpleGraph.mem_edgeSet] using e.property
    refine hagree.2 _ (envCoord_spatial I _ _ _) t (htt t ht) fun i => ?_
    rw [location_envCoord, Output.edgeMidpoint_edgeShift, meshV_add,
      PilotReplacement.edgeMidpoint_eq e hxy]
    have h1 := meshV_near I o hdir htube i
    have h2 := abs_meshV_le_fine I hfine o ((1 / 2 : ℝ) • (toPlane x₁ + toPlane y₁) -
      ((1 - (θ : ℝ)) • toPlane x₁ + (θ : ℝ) • toPlane y₁)) i
    have h3 := midpoint_sub_segment_norm_le_one hadj θ
    rw [meshV_sub] at h2
    simp only [Pi.add_apply, Pi.sub_apply] at h2 ⊢
    have h4 := abs_le.mp h1
    have h5 := abs_le.mp h2
    rw [abs_le]
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
  · intro i hi
    obtain ⟨t, ht, htube⟩ := hi
    refine hagree.2 _ (seed_spatial I _ _) t (htt t ht) fun j => ?_
    change |meshV I o (I.U.location (I.U.shift _ i)) j - _ - _| ≤ _
    rw [I.U.location_shift, meshV_add]
    have h1 := meshV_near I o hdir htube j
    simp only [Pi.add_apply]
    have h4 := abs_le.mp h1
    rw [abs_le]
    constructor <;> linarith [h4.1, h4.2]

/-- **Under tracking, the weights on the edges traversed by a near road agree**, for samples
agreeing near the window. -/
theorem env_agree_near' (I : Run P p S) (hfine : Fine I) (o : Fin 2) (c : ℤ × ℤ) {ℓ : RoadLabel}
    {x x' : I.Ω} {M ε : ℝ} (hagree : AgreeNear I o ℓ c M ε x x') (hε : 1 / 10 ≤ ε)
    (htr : ∀ u, ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint (RealizedAccess.road I o ℓ x) u -
      toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) -
        (RealizedAccess.road I o ℓ x).1.2 u •
          Recipes.Integrator.copyDirection I (RealizedAccess.copy I o ℓ))‖ ≤ (I.plan.g.s : ℝ) / 1000)
    {A₀ B₀ M₀ : ℝ} (hA : |A₀ - RealizedAccess.centerLevel I o ℓ c x| ≤ M₀)
    (hB : |B₀ - RealizedAccess.centerLevel I o ℓ c x| ≤ M₀) (hM : M₀ + 1 ≤ M) (k : ℤ)
    (hk1 : ⌊cutParameter (RealizedAccess.road I o ℓ x) A₀⌋ ≤ k)
    (hk2 : k ≤ ⌈P1.lastParameter (RealizedAccess.road I o ℓ x) B₀⌉) :
    RealizedAccess.environment I o x' (edgeAt (RealizedAccess.road I o ℓ x) k) =
      RealizedAccess.environment I o x (edgeAt (RealizedAccess.road I o ℓ x) k) := by
  set Rd := RealizedAccess.road I o ℓ x with hRd
  have htc : ∀ u i, |meshV I o (walkPoint Rd u) i -
      meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) i -
        Rd.1.2 u * (Pi.single (labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) i| ≤ 1 / 10 := by
    intro u i
    have h := tracking_components I o Rd (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)
      (Recipes.Integrator.copyDirection I (RealizedAccess.copy I o ℓ)) (labAxis ℓ)
      (comparisonFrame_copyDirection I o ℓ) _ htr u i
    exact h.trans (twice_tracking_radius_le I)
  have hax : ∀ u, |meshV I o (walkPoint Rd u) (labAxis ℓ) -
      meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) (labAxis ℓ) -
        Rd.1.2 u| ≤ 1 / 10 := by
    intro u
    have h := htc u (labAxis ℓ)
    simpa only [Pi.single_eq_same, mul_one] using h
  set u := (k : ℝ) + 1 / 2 with hu_def
  have hcl1 : A₀ - 1 ≤ Rd.1.2 u := by
    have hc : cutParameter Rd A₀ - 1 < (k : ℝ) := by
      have := Int.lt_floor_add_one (cutParameter Rd A₀)
      have hk1' : (⌊cutParameter Rd A₀⌋ : ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    by_cases hu : cutParameter Rd A₀ ≤ u
    · have := (P1.cutParameter_le_iff Rd A₀ u).mp hu
      linarith
    · push Not at hu
      have h1 := clock_le_of_track I hfine o hax hu.le (by linarith)
      rw [P1.clock_cutParameter] at h1
      linarith
  have hcl2 : Rd.1.2 u ≤ B₀ + 1 := by
    have hk2' : (k : ℝ) ≤ ⌈P1.lastParameter Rd B₀⌉ := by exact_mod_cast hk2
    have hc : (k : ℝ) < P1.lastParameter Rd B₀ + 1 := by
      have := Int.ceil_lt_add_one (P1.lastParameter Rd B₀)
      linarith
    by_cases hu : u ≤ P1.lastParameter Rd B₀
    · have := (P1.le_lastParameter_iff Rd B₀ u).mp hu
      linarith
    · push Not at hu
      have h1 := clock_le_of_track I hfine o hax hu.le (by linarith)
      rw [P1.clock_lastParameter] at h1
      linarith
  have ht : |Rd.1.2 u - RealizedAccess.centerLevel I o ℓ c x| ≤ M := by
    rw [abs_le] at hA hB ⊢
    constructor <;> linarith [hA.1, hB.2]
  have hmem := hagree.2 _
    (envCoord_spatial I (Gauges.retained I (RealizedAccess.world o)) (RealizedAccess.world o)
      (edgeAt Rd k)) _ ht (fun i => by
        rw [location_envCoord, edgeMidpoint_edgeAt]
        exact (htc u i).trans hε)
  exact hmem.symm

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The marked gauges of a near label agree** at period indices within `M` of the center
level, for samples agreeing near the window. -/
theorem phasedGauge_label_agree' (I : Run P p S) (o : Fin 2)
    (c : ℤ × ℤ) {ℓ : RoadLabel} {x x' : I.Ω} {M ε : ℝ}
    (hagree : AgreeNear I o ℓ c M ε x x') (hε : (phasedRadius I : ℝ) + 4 ≤ ε) {k : ℤ}
    (hk : |(k : ℝ) - RealizedAccess.centerLevel I o ℓ c x| ≤ M) :
    phasedGauge hPF hp hMoment hμ I (RealizedAccess.label I o ℓ k) x =
      phasedGauge hPF hp hMoment hμ I (RealizedAccess.label I o ℓ k) x' := by
  have hreg (a : Fin (I.plan.phaseSize : ℕ)) :
      |((phasedRegistration I a (RealizedAccess.label I o ℓ k) x).1 : ℝ) -
          (meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) 0 +
            (k : ℝ) * (Pi.single (labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) 0)| ≤ 1 / 2 ∧
        |((phasedRegistration I a (RealizedAccess.label I o ℓ k) x).2 : ℝ) -
          (meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) 1 +
            (k : ℝ) * (Pi.single (labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) 1)| ≤ 3 / 2 := by
    have hφ := phaseFraction_mem I a
    rw [phasedRegistration_label, meshV_phasedNominalPoint]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    generalize meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) 0 +
      (k : ℝ) * (Pi.single (labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) 0 = y₀
    generalize meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) 1 +
      (k : ℝ) * (Pi.single (labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) 1 = y₁
    have c0 := Int.le_ceil (y₀ - 1 / 2)
    have c1 := Int.ceil_lt_add_one (y₀ - 1 / 2)
    have c2 := Int.le_ceil (y₁ - Gauges.phaseFraction I a - 1 / 2)
    have c3 := Int.ceil_lt_add_one (y₁ - Gauges.phaseFraction I a - 1 / 2)
    constructor <;> rw [abs_le] <;> constructor <;> linarith [hφ.1, hφ.2]
  apply phasedGauge_congr_access hPF hp hMoment hμ I (RealizedAccess.label I o ℓ k)
    (copy_world I o ℓ)
  · rintro q ⟨-, rfl⟩
    exact hagree.1 _
  · rintro q hq ⟨a, ha⟩
    change Gauges.cell I (RealizedAccess.world o) a q ∈ Fields.square (phasedRadius I)
      (phasedRegistration I a (RealizedAccess.label I o ℓ k) x) at ha
    rw [cell_offset_eq] at ha
    obtain ⟨h1, h2⟩ := ha
    have h1' : |((⌊meshV I o (Gauges.primitiveLocation I q) 0⌋ : ℤ) : ℝ) -
        ((phasedRegistration I a (RealizedAccess.label I o ℓ k) x).1 : ℝ)| ≤ phasedRadius I := by
      exact_mod_cast h1
    have h2' : |((⌊meshV I o (Gauges.primitiveLocation I q) 1 - Gauges.phaseFraction I a⌋ : ℤ) : ℝ) -
        ((phasedRegistration I a (RealizedAccess.label I o ℓ k) x).2 : ℝ)| ≤ phasedRadius I := by
      exact_mod_cast h2
    have hφ := phaseFraction_mem I a
    have f0 := Int.floor_le (meshV I o (Gauges.primitiveLocation I q) 0)
    have f1 := Int.lt_floor_add_one (meshV I o (Gauges.primitiveLocation I q) 0)
    have f2 := Int.floor_le (meshV I o (Gauges.primitiveLocation I q) 1 - Gauges.phaseFraction I a)
    have f3 := Int.lt_floor_add_one
      (meshV I o (Gauges.primitiveLocation I q) 1 - Gauges.phaseFraction I a)
    obtain ⟨r0, r1⟩ := hreg a
    rw [abs_le] at h1' h2' r0 r1
    refine hagree.2 _ (worldCoords_spatial I _ hq) _ hk fun j => ?_
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · rw [abs_le]
      constructor <;> linarith [h1'.1, h1'.2, r0.1, r0.2]
    · rw [abs_le]
      constructor <;> linarith [h2'.1, h2'.2, r1.1, r1.2]
  · intro a
    exact hagree.1 _

/-- **Transport along a near label**, for samples agreeing near its window. -/
theorem near_transport' (I : Run P p S) (hfine : Fine I) (o : Fin 2)
    {W : ℕ} (c : ℤ × ℤ) {ℓ : RoadLabel} {x x' : I.Ω} {M ε : ℝ}
    (hagree : AgreeNear I o ℓ c M ε x x')
    (htr : ∀ u, ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint (RealizedAccess.road I o ℓ x) u -
      toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) -
        (RealizedAccess.road I o ℓ x).1.2 u •
          Recipes.Integrator.copyDirection I (RealizedAccess.copy I o ℓ))‖ ≤ (I.plan.g.s : ℝ) / 1000)
    (hM : (W : ℝ) + 3 ≤ M) (hε : (phasedRadius I : ℝ) + 21 ≤ ε) :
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
            (RealizedAccess.road I o ℓ x) u t) ∧
      RealizedAccess.centerLevel I o ℓ c x' = RealizedAccess.centerLevel I o ℓ c x ∧
      RealizedAccess.center I o ℓ c x' = RealizedAccess.center I o ℓ c x + d := by
  have hpR := phasedRadius_ge I
  obtain ⟨cl, hcl⟩ : ∃ cl, RealizedAccess.centerLevel I o ℓ c x = cl := ⟨_, rfl⟩
  have hcl' : RealizedAccess.centerLevel I o ℓ c x' = cl :=
    (centerLevel_congr I o ℓ c (phase_copy_agree' I o ℓ hagree.1)).symm.trans hcl
  have hA : |(cl - W - 2) - RealizedAccess.centerLevel I o ℓ c x| ≤ (W : ℝ) + 2 := by
    rw [hcl, abs_le]; constructor <;> linarith
  have hB : |(cl + W + 2) - RealizedAccess.centerLevel I o ℓ c x| ≤ (W : ℝ) + 2 := by
    rw [hcl, abs_le]; constructor <;> linarith
  obtain ⟨d, hw⟩ := windowShift_near' I hfine o c (hagree.mono le_rfl le_rfl)
    (by linarith) (by linarith) (hA.trans (by linarith)) (hB.trans (by linarith))
  have henv := fun k hk1 hk2 =>
    env_agree_near' I hfine o c hagree (by linarith) htr hA hB (by linarith) k hk1 hk2
  have hG : ∀ i : ℤ, |(i : ℝ) - cl| ≤ (W : ℝ) + 2 →
      RealizedAccess.markedGauge hPF hp hMoment hμ I o ℓ x' i =
        RealizedAccess.markedGauge hPF hp hMoment hμ I o ℓ x i := fun i hi =>
    (phasedGauge_label_agree' hPF hp hMoment hμ I o c hagree (by linarith)
      (by rw [hcl]; exact hi.trans (by linarith))).symm
  set Rd := RealizedAccess.road I o ℓ x with hRd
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
  refine ⟨d, fun u => ?_, fun u hu => ?_, fun u t hu ht => ?_, hcl'.trans hcl.symm, ?_⟩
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
  · unfold RealizedAccess.center
    rw [hcl', hcl]
    exact hw.cutParameter_eq (by linarith) (by linarith)

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
