/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.TunnelTransport
import Mathlib.Tactic

/-! # The raw reward reads phases only through the test's keys

A marked label of an endpoint road at a period index within `1` of its center level is registered near
the endpoint cell's column (`A`-road) or at the wall's own column (`B`-wall), so its reference wall,
`4 R_H` columns further, is among the walls of radius `testRadius` (`wallPhase_mem_keys`). Hence, for two
samples agreeing on every spatial coordinate and on the test's phase keys, the endpoint roads, centers,
environment and center gauges agree, so do the improvement and the charge (`rawReward_dependsOn`).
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

/-- A wall phase coordinate within `R` columns of `c` is among the keys of radius `R`. -/
theorem wallPhase_mem_keys (I : Run P p S) (o : Fin 2) (R : ℕ) (c : ℤ × ℤ) {j : ℤ}
    (hj : |j - c.1| ≤ R) :
    PilotReplacement.copyPhaseCoord I (Gauges.wallCopy I (RealizedAccess.world o) j) ∈
      phaseCoord I '' range (RealizedAccess.keys I o R c) := by
  have h := wallPhase_mem_neighborhood I o R c hj
  rcases h with ⟨-, hsp⟩ | h
  · exact absurd rfl (hsp _)
  · exact h

/-- The registration column of a marked label at a period index within `1` of the center level. -/
theorem registration_column (I : Run P p S)
    (hdiv : Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) (ℓ : RoadLabel)
    (c : ℤ × ℤ) (x : I.Ω) {k : ℤ}
    (hk : |(k : ℝ) - RealizedAccess.centerLevel I o ℓ c x| ≤ 1) (a : Fin (I.plan.phaseSize : ℕ)) :
    |(phasedRegistration I a (RealizedAccess.label I o ℓ k) x).1 -
      (if ℓ.family = 0 then c.1 else ℓ.index)| ≤ 2 := by
  rw [phasedRegistration_label, meshV_phasedNominalPoint]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [centerLevel_eq] at hk
  have hkr := abs_le.mp hk
  by_cases hf : ℓ.family = 1
  · have hz : meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) =
        (ℓ.index : ℝ) • Pi.single 0 1 +
          Gauges.phaseFraction I (Gauges.phase I (RealizedAccess.copy I o ℓ) x) • Pi.single 1 1 := by
      rw [displacement_eq_labZ, labZ, copy_of_family_eq I o ℓ hf]
      exact meshV_wallPhaseOrigin I hdiv o ℓ.index _
    have hf0 : ℓ.family ≠ 0 := by rw [hf]; decide
    have hs0 : (Pi.single (labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) 0 = 0 := by simp [labAxis, hf]
    rw [ite_eq_right hf0, hz, hs0]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_one, mul_zero, add_zero]
    have c0 := Int.le_ceil ((ℓ.index : ℝ) - 1 / 2)
    have c1 := Int.ceil_lt_add_one ((ℓ.index : ℝ) - 1 / 2)
    have h : |((⌈(ℓ.index : ℝ) - 1 / 2⌉ : ℤ) : ℝ) - (ℓ.index : ℝ)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith
    exact_mod_cast h
  · have hf0 : ℓ.family = 0 := by
      rcases Fin.exists_fin_two.mp ⟨ℓ.family, rfl⟩ with h | h
      · exact h
      · exact absurd h hf
    have hs0 : (Pi.single (labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) 0 = 1 := by simp [labAxis, hf]
    rw [ite_eq_left hf0] at hkr ⊢
    rw [hs0, mul_one]
    set r := meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) 0
    have c0 := Int.le_ceil (r + (k : ℝ) - 1 / 2)
    have c1 := Int.ceil_lt_add_one (r + (k : ℝ) - 1 / 2)
    have h : |((⌈r + (k : ℝ) - 1 / 2⌉ : ℤ) : ℝ) - (c.1 : ℝ)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [hkr.1, hkr.2]
    exact_mod_cast h

/-- The reference walls and the copy phase of an endpoint road are among the test's keys. -/
theorem endpoint_phases_mem_keys (I : Run P p S)
    (hdiv : Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) (z : Site)
    {R : ℕ} (L : RoadLabel) (C : ℤ × ℤ)
    (hR : 4 * phasedRadius I + 2 + C.1.natAbs + L.index.natAbs ≤ R) (x : I.Ω) :
    (∀ q ∈ copyPhaseSet I (RealizedAccess.copy I o (shiftLabel L z)),
      q ∈ phaseCoord I '' range (RealizedAccess.keys I o R (siteVec z))) ∧
    ∀ k : ℤ, |(k : ℝ) - RealizedAccess.centerLevel I o (shiftLabel L z) (C + siteVec z) x| ≤ 1 →
      ∀ a : Fin (I.plan.phaseSize : ℕ),
        PilotReplacement.copyPhaseCoord I (Gauges.wallCopy I (RealizedAccess.world o)
          ((phasedRegistration I a (RealizedAccess.label I o (shiftLabel L z) k) x +
            (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ))).1 +
              Gauges.absoluteStartColumn I (RealizedAccess.world o))) ∈
          phaseCoord I '' range (RealizedAccess.keys I o R (siteVec z)) := by
  have hC : |C.1| = (C.1.natAbs : ℤ) := Int.abs_eq_natAbs _
  have hL : |L.index| = (L.index.natAbs : ℤ) := Int.abs_eq_natAbs _
  have hR' : (4 * (phasedRadius I : ℤ) + 2 + C.1.natAbs + L.index.natAbs) ≤ R := by exact_mod_cast hR
  refine ⟨?_, fun k hk a => ?_⟩
  · rintro q ⟨hw, rfl⟩
    by_cases hf : (shiftLabel L z).family = 1
    · rw [copy_of_family_eq I o _ hf]
      apply wallPhase_mem_keys
      have hf0 : L.family ≠ 0 := by
        intro h0
        simp only [shiftLabel] at hf
        rw [h0] at hf
        exact absurd hf (by decide)
      change |L.index + (if L.family = 0 then (siteVec z).2 else (siteVec z).1) - (siteVec z).1| ≤ R
      rw [ite_eq_right hf0, add_sub_cancel_right]
      omega
    · exfalso
      rw [copy_of_family_ne I o _ hf] at hw
      exact absurd hw (by show RoadKind.comparison ≠ RoadKind.wall; decide)
  · have hstart : Gauges.absoluteStartColumn I (RealizedAccess.world o) = 0 := by
      have h := Gauges.absoluteStartColumn_worldKey_period I WorldKind.primary o 0
      rwa [zero_smul] at h
    apply wallPhase_mem_keys
    rw [hstart, add_zero, Prod.fst_add]
    have hreg := registration_column I hdiv o (shiftLabel L z) (C + siteVec z) x hk a
    have hreg' := abs_le.mp hreg
    by_cases hf0 : L.family = 0
    · have : (shiftLabel L z).family = 0 := hf0
      rw [ite_eq_left this, Prod.fst_add] at hreg'
      rw [abs_le]
      constructor <;> omega
    · have : (shiftLabel L z).family ≠ 0 := hf0
      rw [ite_eq_right this] at hreg'
      change -2 ≤ _ - (L.index + (if L.family = 0 then (siteVec z).2 else (siteVec z).1)) ∧
        _ - (L.index + (if L.family = 0 then (siteVec z).2 else (siteVec z).1)) ≤ 2 at hreg'
      rw [ite_eq_right hf0] at hreg'
      rw [abs_le]
      constructor <;> omega

theorem endpoint_radius_bound (D : AccessDesign) (I : Run P p S) (t : Fin D.τ) :
    4 * phasedRadius I + 2 + (D.type t).inCell.1.natAbs + (D.type t).incoming.index.natAbs ≤
        RealizedAccess.testRadius D I.plan.H ∧
      4 * phasedRadius I + 2 + (D.type t).outCell.1.natAbs + (D.type t).outgoing.index.natAbs ≤
        RealizedAccess.testRadius D I.plan.H := by
  have hs := Finset.le_sup (f := fun t : Fin D.τ =>
      (D.type t).box + (D.type t).window +
      ((D.type t).inCell.1.natAbs + (D.type t).inCell.2.natAbs) +
      ((D.type t).outCell.1.natAbs + (D.type t).outCell.2.natAbs) +
      (D.type t).incoming.index.natAbs + (D.type t).outgoing.index.natAbs) (Finset.mem_univ t)
  unfold RealizedAccess.testRadius RealizedAccess.envelopeRadius phasedRadius
  constructor <;> omega

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **An endpoint road and its center gauge read phases only through the test's keys.** -/
theorem endpoint_congr (I : Run P p S)
    (hdiv : Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) (z : Site)
    {R : ℕ} (L : RoadLabel) (C : ℤ × ℤ)
    (hR : 4 * phasedRadius I + 2 + C.1.natAbs + L.index.natAbs ≤ R) {x x' : I.Ω}
    (hsp : ∀ q ∈ spatialSet I, x q = x' q)
    (hph : ∀ q ∈ phaseCoord I '' range (RealizedAccess.keys I o R (siteVec z)), x q = x' q) :
    RealizedAccess.road I o (shiftLabel L z) x = RealizedAccess.road I o (shiftLabel L z) x' ∧
      RealizedAccess.centerLevel I o (shiftLabel L z) (C + siteVec z) x =
        RealizedAccess.centerLevel I o (shiftLabel L z) (C + siteVec z) x' ∧
      RealizedAccess.center I o (shiftLabel L z) (C + siteVec z) x =
        RealizedAccess.center I o (shiftLabel L z) (C + siteVec z) x' ∧
      RealizedAccess.gauge hPF hp hMoment hμ I o (shiftLabel L z) x
          (RealizedAccess.center I o (shiftLabel L z) (C + siteVec z) x) =
        RealizedAccess.gauge hPF hp hMoment hμ I o (shiftLabel L z) x'
          (RealizedAccess.center I o (shiftLabel L z) (C + siteVec z) x') := by
  obtain ⟨hcp, href⟩ := endpoint_phases_mem_keys I hdiv o z L C hR x
  have hphase : Gauges.phase I (RealizedAccess.copy I o (shiftLabel L z)) x =
      Gauges.phase I (RealizedAccess.copy I o (shiftLabel L z)) x' :=
    phase_congr_set I _ fun q hq => hph q (hcp q hq)
  have hroad : RealizedAccess.road I o (shiftLabel L z) x =
      RealizedAccess.road I o (shiftLabel L z) x' := by
    rw [road_eq_roadAtPhase, road_eq_roadAtPhase, hphase]
    exact PilotReplacement.roadAtPhase_world_congr I _ _ (copy_world I o _) _
      fun q hq => hsp q (worldCoords_spatial I _ hq)
  have hcl := centerLevel_congr I o (shiftLabel L z) (C + siteVec z) hphase
  have hcen : RealizedAccess.center I o (shiftLabel L z) (C + siteVec z) x =
      RealizedAccess.center I o (shiftLabel L z) (C + siteVec z) x' := by
    unfold RealizedAccess.center
    rw [hroad, hcl]
  have henv : RealizedAccess.environment I o x = RealizedAccess.environment I o x' :=
    PilotReplacement.environment_world_congr I _ fun q hq => hsp q (worldCoords_spatial I _ hq)
  have hmk : ∀ k : ℤ, |(k : ℝ) - RealizedAccess.centerLevel I o (shiftLabel L z) (C + siteVec z) x|
      ≤ 1 → RealizedAccess.markedGauge hPF hp hMoment hμ I o (shiftLabel L z) x k =
        RealizedAccess.markedGauge hPF hp hMoment hμ I o (shiftLabel L z) x' k := by
    intro k hk
    apply phasedGauge_congr_access hPF hp hMoment hμ I (RealizedAccess.label I o (shiftLabel L z) k)
      (copy_world I o _)
    · exact fun q hq => hph q (hcp q hq)
    · exact fun q hq _ => hsp q (worldCoords_spatial I _ hq)
    · exact fun a => hph _ (href k hk a)
  refine ⟨hroad, hcl, hcen, ?_⟩
  have hclock : (RealizedAccess.road I o (shiftLabel L z) x).1.2
      (RealizedAccess.center I o (shiftLabel L z) (C + siteVec z) x) =
        RealizedAccess.centerLevel I o (shiftLabel L z) (C + siteVec z) x :=
    P1.clock_cutParameter _ _
  set u := RealizedAccess.center I o (shiftLabel L z) (C + siteVec z) x
  set cl := RealizedAccess.centerLevel I o (shiftLabel L z) (C + siteVec z) x
  have hfl1 := Int.floor_le cl
  have hfl2 := Int.lt_floor_add_one cl
  have h0 := hmk ⌊cl⌋ (abs_le.mpr ⟨by linarith, by linarith⟩)
  have h1 := hmk (⌊cl⌋ + 1) (abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩)
  rw [← hcen]
  unfold RealizedAccess.gauge P2.interpolatedGauge P2.gaugeInPeriod P2.correctedPeriod
  rw [← henv, ← hroad, hclock, h0, h1]

/-- **The raw reward reads phases only through the test's keys.** -/
theorem rawReward_dependsOn (D : AccessDesign) (I : Run P p S)
    (hdiv : Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) (z : Site)
    (t : Fin D.τ) :
    DependsOn I (RealizedAccess.rawReward hPF hp hMoment hμ D I o z t)
      (spatialSet I ∪ phaseCoord I '' range (RealizedAccess.keys I o
        (RealizedAccess.testRadius D I.plan.H) (siteVec z))) := by
  intro x x' hxx'
  have hsp : ∀ q ∈ spatialSet I, x q = x' q := fun q hq => hxx' q (Or.inl hq)
  have hph : ∀ q ∈ phaseCoord I '' range (RealizedAccess.keys I o
      (RealizedAccess.testRadius D I.plan.H) (siteVec z)), x q = x' q :=
    fun q hq => hxx' q (Or.inr hq)
  obtain ⟨hb1, hb2⟩ := endpoint_radius_bound D I t
  obtain ⟨hrm, hclm, hcm, hgm⟩ := endpoint_congr hPF hp hMoment hμ I hdiv o z
    (D.type t).incoming (D.type t).inCell hb1 hsp hph
  obtain ⟨hrp, hclp, hcp, hgp⟩ := endpoint_congr hPF hp hMoment hμ I hdiv o z
    (D.type t).outgoing (D.type t).outCell hb2 hsp hph
  have henv : RealizedAccess.environment I o x = RealizedAccess.environment I o x' :=
    PilotReplacement.environment_world_congr I _ fun q hq => hsp q (worldCoords_spatial I _ hq)
  have hch := charge_dependsOn hPF hp hMoment hμ D I o z t x x' (by
    rintro q (⟨-, hq⟩ | hq)
    · exact hsp q hq
    · exact hph q hq)
  simp only [RealizedAccess.rawReward, RealizedAccess.improvement, RealizedAccess.infimum]
  rw [hgm, hgp, henv, hrm, hrp, hcm, hcp, hclm, hclp, hch]

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
