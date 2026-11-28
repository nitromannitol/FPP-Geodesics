/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.RewardLocal
import Mathlib.Tactic

/-! # The reward kernel at a phase template

If the raw reward reads phases only through the test's keys, the reward kernel at a template is the
kernel of the template function (a merge keeping the reward set agrees with the template of the
merged sample on the spatial coordinates and the keys, `merge_withPhases_agree`). If moreover the
template raw reward is constant along almost every merge, the reward is the raw reward
(`reward_ae_eq_of`). Merges are measure preserving, so an almost sure event holds at almost every merge
(`ae_ae_merge`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- A merge keeping a set `A` containing the phase keys `K` agrees with the template of the merged
sample on the spatial coordinates and the keys. -/
theorem merge_withPhases_agree (I : Run P p S)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) {A : Set I.Coord}
    {K : Set (WorldKey × (ℤ × ℤ))} (hK : phaseCoord I '' K ⊆ A) (ω y : I.Ω) :
    ∀ q ∈ spatialSet I ∪ phaseCoord I '' K,
      merge A (withPhases I π ω) y q = withPhases I π (merge A ω y) q := by
  rintro q (hq | ⟨k, hk, rfl⟩)
  · rw [withPhases_spatial I π _ hq]
    simp only [merge]
    split_ifs
    · exact withPhases_spatial I π ω hq
    · rfl
  · have hA : phaseCoord I k ∈ A := hK ⟨k, hk, rfl⟩
    simp only [merge, withPhases_phase]
    exact ite_eq_left hA

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- An almost sure event holds at almost every sample and almost every merge with it. -/
theorem ae_ae_merge (I : Run P p S) (A : Set I.Coord) {G : I.Ω → Prop}
    (hG : ∀ᵐ ω ∂I.Q F, G ω) : ∀ᵐ ω ∂I.Q F, ∀ᵐ y ∂I.Q F, G ω ∧ G (merge A ω y) := by
  have hm := measurePreserving_merge (World.coordinateLaw I.U I.periods I.plan.phaseSize F) A
  have h1 : ∀ᵐ q ∂(I.Q F).prod (I.Q F), G (merge A q.1 q.2) :=
    hm.quasiMeasurePreserving.ae hG
  have h2 := Measure.ae_ae_of_ae_prod h1
  filter_upwards [hG, h2] with ω hω hω'
  filter_upwards [hω'] with y hy
  exact ⟨hω, hy⟩

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **Assembly of the local reward.** If the raw reward reads phases only through the test's keys and the template raw
reward is constant along almost every merge keeping the reward set, the reward is the raw reward at
almost every template sample. -/
theorem reward_ae_eq_of (D : AccessDesign) (I : Run P p S) (o : Fin 2) (z : Site) (t : Fin D.τ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (hph : DependsOn I (RealizedAccess.rawReward hPF hp hMoment hμ D I o z t)
      (spatialSet I ∪ phaseCoord I '' range (RealizedAccess.keys I o
        (RealizedAccess.testRadius D I.plan.H) (siteVec z))))
    (hcore : ∀ᵐ ω ∂I.Q F, ∀ᵐ y ∂I.Q F,
      RealizedAccess.rawReward hPF hp hMoment hμ D I o z t
          (withPhases I π (merge (rewardSet D I o z t) ω y)) =
        RealizedAccess.rawReward hPF hp hMoment hμ D I o z t (withPhases I π ω)) :
    (fun ω => RealizedAccess.reward hPF hp hMoment hμ D I o z t (withPhases I π ω)) =ᵐ[I.Q F]
      fun ω => RealizedAccess.rawReward hPF hp hMoment hμ D I o z t (withPhases I π ω) := by
  filter_upwards [hcore] with ω hω
  have hK : phaseCoord I '' range (RealizedAccess.keys I o (RealizedAccess.testRadius D I.plan.H)
      (siteVec z)) ⊆ rewardSet D I o z t := fun q hq => Or.inr hq
  have hmerge : ∀ y, RealizedAccess.rawReward hPF hp hMoment hμ D I o z t
      (merge (rewardSet D I o z t) (withPhases I π ω) y) =
      RealizedAccess.rawReward hPF hp hMoment hμ D I o z t
        (withPhases I π (merge (rewardSet D I o z t) ω y)) := fun y =>
    hph _ _ (merge_withPhases_agree I π hK ω y)
  have hint : spatialKernel (I.Q F) (rewardSet D I o z t)
      (fun x => (RealizedAccess.rawReward hPF hp hMoment hμ D I o z t x : ℝ≥0∞))
        (withPhases I π ω) =
      (RealizedAccess.rawReward hPF hp hMoment hμ D I o z t (withPhases I π ω) : ℝ≥0∞) := by
    unfold spatialKernel
    simp only [hmerge]
    rw [lintegral_congr_ae (hω.mono fun y hy => by rw [hy]), lintegral_const, measure_univ,
      mul_one]
  unfold RealizedAccess.reward
  change (spatialKernel (I.Q F) (rewardSet D I o z t)
      (fun x => (RealizedAccess.rawReward hPF hp hMoment hμ D I o z t x : ℝ≥0∞))
        (withPhases I π ω)).toNNReal = _
  rw [hint, ENNReal.toNNReal_coe]

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
