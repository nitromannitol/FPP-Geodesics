/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.RewardPhases
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.RewardWrapper
import Mathlib.Tactic

/-! # The local tunnel reward agrees with the raw reward

Two samples agreeing on all phases and on the test cells, whose endpoint roads track, have equal tunnel
infima: if the tunnel class of the first is nonempty, its attachments put both windows near the
polygon, so the samples agree near both windows (`agreeNear_of_attachment`); the endpoint roads then
correspond up to index shifts (`near_transport'`) and so do the tunnel classes, with equal costs
(`tunnelInfimum_eq_of_transport`); if the second class is nonempty the roles are swapped; otherwise both
infima are `⊤` (`infimum_congr`). The charge is exactly local, so the raw rewards agree. Merges are
measure preserving and the endpoint roads track at almost every template sample, so the template raw
reward is constant along almost every merge keeping the reward set, and the reward is the raw reward
(`reward_ae_eq`).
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

/-- Tracking of the road of a label. -/
abbrev Tracks (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel) (x : I.Ω) : Prop :=
  ∀ u, ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint (RealizedAccess.road I o ℓ x) u -
    toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) -
      (RealizedAccess.road I o ℓ x).1.2 u •
        Recipes.Integrator.copyDirection I (RealizedAccess.copy I o ℓ))‖ ≤ (I.plan.g.s : ℝ) / 1000

/-- **At a phase template, the road of a label tracks at almost every sample.** -/
theorem ae_tracks_withPhases {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    ∀ᵐ ω ∂I.Q F, Tracks I o ℓ (withPhases I π ω) := by
  have h := ae_all_iff.mpr (fun a => Recipes.Integrator.ae_roadAtPhase_tracking hPF I
    (RealizedAccess.world o) (RealizedAccess.copy I o ℓ) a)
  filter_upwards [h] with ω hω
  have h2 := hω (Gauges.phase I (RealizedAccess.copy I o ℓ) (withPhases I π ω))
  rw [← roadAtPhase_withPhases I π (copy_world I o ℓ)] at h2
  exact h2

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The road transport of an endpoint road whose window is covered. -/
theorem endpoint_roadTransport (I : Run P p S) (hfine : Fine I) (o : Fin 2) {W : ℕ} (c : ℤ × ℤ)
    {ℓ : RoadLabel} {x x' : I.Ω}
    (hag : AgreeNear I o ℓ c ((W : ℝ) + 3) ((phasedRadius I : ℝ) + 21) x x') (htr : Tracks I o ℓ x) :
    ∃ d : ℤ, RoadTransport I.f.h (RealizedAccess.environment I o x)
        (RealizedAccess.environment I o x') (RealizedAccess.road I o ℓ x)
        (RealizedAccess.road I o ℓ x')
        (RealizedAccess.centerLevel I o ℓ c x - W) (RealizedAccess.centerLevel I o ℓ c x + W) d ∧
      RealizedAccess.centerLevel I o ℓ c x' = RealizedAccess.centerLevel I o ℓ c x ∧
      RealizedAccess.center I o ℓ c x' = RealizedAccess.center I o ℓ c x + d ∧
      RealizedAccess.gauge hPF hp hMoment hμ I o ℓ x' (RealizedAccess.center I o ℓ c x + d) =
        RealizedAccess.gauge hPF hp hMoment hμ I o ℓ x (RealizedAccess.center I o ℓ c x) := by
  obtain ⟨d, hmem, hpt, hraw, hcl, hcen⟩ :=
    near_transport' hPF hp hMoment hμ I hfine o (W := W) c hag htr le_rfl le_rfl
  have hwin : ∀ u, RealizedAccess.InWindow I o W ℓ c x u ↔
      (RealizedAccess.road I o ℓ x).1.2 u ∈ Icc (RealizedAccess.centerLevel I o ℓ c x - W)
        (RealizedAccess.centerLevel I o ℓ c x + W) := fun u => Iff.rfl
  have hc0 : RealizedAccess.InWindow I o W ℓ c x (RealizedAccess.center I o ℓ c x) := by
    rw [hwin]
    have : (RealizedAccess.road I o ℓ x).1.2 (RealizedAccess.center I o ℓ c x) =
        RealizedAccess.centerLevel I o ℓ c x := P1.clock_cutParameter _ _
    rw [this]
    constructor <;> linarith [(Nat.cast_nonneg W : (0 : ℝ) ≤ W)]
  refine ⟨d, ⟨fun u => ?_, fun u hu => (hpt u hu).2, fun u t hu ht => hraw u t hu ht⟩, hcl, hcen,
    (hpt _ hc0).1⟩
  have h := hmem u
  simp only [RealizedAccess.InWindow, hcl] at h
  exact h

/-- **One direction of the tunnel congruence**: if the class of `x` is nonempty. -/
theorem infimum_eq_of_nonempty (D : AccessDesign) (I : Run P p S) (hfine : Fine I) (o : Fin 2)
    (z : Site) (t : Fin D.τ) (hmargin : 8 * I.plan.H + 2 * (D.type t).window + 100 ≤ D.margin)
    {x x' : I.Ω} (hag : AgreeTest D I o z (D.type t) x x')
    (htm : Tracks I o (shiftLabel (D.type t).incoming z) x)
    (htp : Tracks I o (shiftLabel (D.type t).outgoing z) x)
    (hne : Nonempty (RealizedAccess.TestPath I o (D.type t) z x)) :
    RealizedAccess.infimum hPF hp hMoment hμ I o (D.type t) z x' =
      RealizedAccess.infimum hPF hp hMoment hμ I o (D.type t) z x := by
  obtain ⟨q⟩ := hne
  have hm2 : 2 ≤ D.margin := by omega
  have hl : |(RealizedAccess.road I o (shiftLabel (D.type t).incoming z) x).1.2 q.leftOccurrence -
      RealizedAccess.centerLevel I o (shiftLabel (D.type t).incoming z)
        ((D.type t).inCell + siteVec z) x| ≤ (D.type t).window := by
    have h := q.left_mem
    exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  have hr : |(RealizedAccess.road I o (shiftLabel (D.type t).outgoing z) x).1.2 q.rightOccurrence -
      RealizedAccess.centerLevel I o (shiftLabel (D.type t).outgoing z)
        ((D.type t).outCell + siteVec z) x| ≤ (D.type t).window := by
    have h := q.right_mem
    exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  obtain ⟨dm, hTm, hclm, hcm, hgm⟩ := endpoint_roadTransport hPF hp hMoment hμ I hfine o
    ((D.type t).inCell + siteVec z)
    (agreeNear_of_attachment D I o z (D.type t) hmargin hag htm hl q.left_in) htm
  obtain ⟨dp, hTp, hclp, hcp, hgp⟩ := endpoint_roadTransport hPF hp hMoment hμ I hfine o
    ((D.type t).outCell + siteVec z)
    (agreeNear_of_attachment D I o z (D.type t) hmargin hag htp hr q.right_in) htp
  have hu₀ : (RealizedAccess.road I o (shiftLabel (D.type t).incoming z) x).1.2
      (RealizedAccess.center I o (shiftLabel (D.type t).incoming z) ((D.type t).inCell + siteVec z) x)
      ∈ Icc (RealizedAccess.centerLevel I o (shiftLabel (D.type t).incoming z)
          ((D.type t).inCell + siteVec z) x - (D.type t).window)
        (RealizedAccess.centerLevel I o (shiftLabel (D.type t).incoming z)
          ((D.type t).inCell + siteVec z) x + (D.type t).window) := by
    rw [show (RealizedAccess.road I o (shiftLabel (D.type t).incoming z) x).1.2
        (RealizedAccess.center I o (shiftLabel (D.type t).incoming z)
          ((D.type t).inCell + siteVec z) x) = RealizedAccess.centerLevel I o
            (shiftLabel (D.type t).incoming z) ((D.type t).inCell + siteVec z) x from
      P1.clock_cutParameter _ _]
    constructor <;> linarith [(Nat.cast_nonneg (D.type t).window : (0 : ℝ) ≤ (D.type t).window)]
  have hv₀ : (RealizedAccess.road I o (shiftLabel (D.type t).outgoing z) x).1.2
      (RealizedAccess.center I o (shiftLabel (D.type t).outgoing z) ((D.type t).outCell + siteVec z) x)
      ∈ Icc (RealizedAccess.centerLevel I o (shiftLabel (D.type t).outgoing z)
          ((D.type t).outCell + siteVec z) x - (D.type t).window)
        (RealizedAccess.centerLevel I o (shiftLabel (D.type t).outgoing z)
          ((D.type t).outCell + siteVec z) x + (D.type t).window) := by
    rw [show (RealizedAccess.road I o (shiftLabel (D.type t).outgoing z) x).1.2
        (RealizedAccess.center I o (shiftLabel (D.type t).outgoing z)
          ((D.type t).outCell + siteVec z) x) = RealizedAccess.centerLevel I o
            (shiftLabel (D.type t).outgoing z) ((D.type t).outCell + siteVec z) x from
      P1.clock_cutParameter _ _]
    constructor <;> linarith [(Nat.cast_nonneg (D.type t).window : (0 : ℝ) ≤ (D.type t).window)]
  have h := tunnelInfimum_eq_of_transport hTm hTp
    (RealizedAccess.gauge hPF hp hMoment hμ I o (shiftLabel (D.type t).incoming z) x
      (RealizedAccess.center I o (shiftLabel (D.type t).incoming z) ((D.type t).inCell + siteVec z) x))
    (RealizedAccess.gauge hPF hp hMoment hμ I o (shiftLabel (D.type t).outgoing z) x
      (RealizedAccess.center I o (shiftLabel (D.type t).outgoing z)
        ((D.type t).outCell + siteVec z) x))
    _ _ hu₀ hv₀
    (D := RealizedAccess.polygon I o (D.type t) z)
    (fun q e he => (env_agree_polygon D I hfine o z (D.type t) hm2 hag q.path q.contained e he).symm)
    (fun q e he => env_agree_polygon D I hfine o z (D.type t) hm2 hag q.path q.contained e he)
  simp only [RealizedAccess.infimum]
  rw [hclm, hclp, hcm, hcp, hgm, hgp]
  exact h

/-- **The tunnel infima of two agreeing tracking samples are equal.** -/
theorem infimum_congr (D : AccessDesign) (I : Run P p S) (hfine : Fine I) (o : Fin 2)
    (z : Site) (t : Fin D.τ) (hmargin : 8 * I.plan.H + 2 * (D.type t).window + 100 ≤ D.margin)
    {x x' : I.Ω} (hag : AgreeTest D I o z (D.type t) x x')
    (htm : Tracks I o (shiftLabel (D.type t).incoming z) x)
    (htp : Tracks I o (shiftLabel (D.type t).outgoing z) x)
    (htm' : Tracks I o (shiftLabel (D.type t).incoming z) x')
    (htp' : Tracks I o (shiftLabel (D.type t).outgoing z) x') :
    RealizedAccess.infimum hPF hp hMoment hμ I o (D.type t) z x' =
      RealizedAccess.infimum hPF hp hMoment hμ I o (D.type t) z x := by
  by_cases hne : Nonempty (RealizedAccess.TestPath I o (D.type t) z x)
  · exact infimum_eq_of_nonempty hPF hp hMoment hμ D I hfine o z t hmargin hag htm htp hne
  by_cases hne' : Nonempty (RealizedAccess.TestPath I o (D.type t) z x')
  · exact (infimum_eq_of_nonempty hPF hp hMoment hμ D I hfine o z t hmargin hag.symm htm' htp'
      hne').symm
  have e1 := not_nonempty_iff.mp hne
  have e2 := not_nonempty_iff.mp hne'
  have h1 : RealizedAccess.infimum hPF hp hMoment hμ I o (D.type t) z x = ⊤ := by
    simp only [RealizedAccess.infimum, tunnelInfimum]
    exact top_le_iff.mp (le_iInf fun q => (e1.false q).elim)
  have h2 : RealizedAccess.infimum hPF hp hMoment hμ I o (D.type t) z x' = ⊤ := by
    simp only [RealizedAccess.infimum, tunnelInfimum]
    exact top_le_iff.mp (le_iInf fun q => (e2.false q).elim)
  rw [h1, h2]

/-- **At almost every sample of a phase template the local reward is the raw reward.** -/
theorem reward_ae_eq (D : AccessDesign) (I : Run P p S)
    (hdiv : Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (hfine : Fine I) (o : Fin 2)
    (z : Site) (t : Fin D.τ) (hmargin : 8 * I.plan.H + 2 * (D.type t).window + 100 ≤ D.margin)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    (fun ω => RealizedAccess.reward hPF hp hMoment hμ D I o z t (withPhases I π ω)) =ᵐ[I.Q F]
      fun ω => RealizedAccess.rawReward hPF hp hMoment hμ D I o z t (withPhases I π ω) := by
  refine reward_ae_eq_of hPF hp hMoment hμ D I o z t π
    (rawReward_dependsOn hPF hp hMoment hμ D I hdiv o z t) ?_
  have hG : ∀ᵐ ω ∂I.Q F, Tracks I o (shiftLabel (D.type t).incoming z) (withPhases I π ω) ∧
      Tracks I o (shiftLabel (D.type t).outgoing z) (withPhases I π ω) := by
    filter_upwards [ae_tracks_withPhases hPF I o (shiftLabel (D.type t).incoming z) π,
      ae_tracks_withPhases hPF I o (shiftLabel (D.type t).outgoing z) π] with ω h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [ae_ae_merge I (rewardSet D I o z t) hG] with ω hω
  filter_upwards [hω] with y ⟨⟨h1, h2⟩, h1', h2'⟩
  set ω' := merge (rewardSet D I o z t) ω y
  have hag : AgreeTest D I o z (D.type t) (withPhases I π ω) (withPhases I π ω') := by
    refine ⟨fun k => by rw [withPhases_phase, withPhases_phase], fun q hq hc => ?_⟩
    rw [withPhases_spatial I π _ hq, withPhases_spatial I π _ hq]
    have hA : q ∈ rewardSet D I o z t := Or.inl ⟨hc, hq⟩
    simp only [ω', merge, hA, ite_true]
  have hinf := infimum_congr hPF hp hMoment hμ D I hfine o z t hmargin hag h1 h2 h1' h2'
  have hch := charge_dependsOn hPF hp hMoment hμ D I o z t (withPhases I π ω) (withPhases I π ω')
    (by
      rintro q (⟨hc, hq⟩ | ⟨k, -, rfl⟩)
      · exact hag.2 q hq hc
      · exact hag.1 k)
  simp only [RealizedAccess.rawReward, RealizedAccess.improvement]
  rw [hinf, hch]

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
