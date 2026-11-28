/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.ChargeCovariance
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.RewardMeasurable
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.TunnelCoding
public import AhlbergHoffman.Strict.R415.Closure.Defs.Collection
import Mathlib.Tactic

/-! # The laws of the template rewards at two sparse sites

Two sites differ by `relativeSite o d` for `d = relativeSite o (z' − z)` (`relativeSite` is an
involution). The completed coarse shift of a phase template is the template of the shifted sample
with the shifted assignment (`completedCoarseShift_withPhases`), which agrees at the wall keys of `z`
with the indexed template of `z` (the keys are injective, `keys_injective`; `shiftTemplate_keys`). The
reward reads only spatial coordinates and those keys (`reward_withPhases_congr`). So, almost surely,
`reward_{z'}` at its template is the raw reward (by the agreement of `RewardAgree`), which is the raw reward at `z` after the
shift (by the covariance of the improvement and of the charge), which is the reward at `z` at its template
after the shift (again by `RewardAgree`, through the measure-preserving shift). The shift preserves the law,
so the two template rewards are identically distributed (`reward_template_laws_of`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access AhlbergHoffman.Strict.R415.Closure

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-! ### Sites -/

theorem siteOfInt_siteCoord (x : Site) : siteOfInt (siteCoord x) = x :=
  siteBasis.equivFun.symm_apply_apply x

theorem relativeSite_relativeSite (o : Fin 2) (x : Site) :
    RealizedAccess.relativeSite o (RealizedAccess.relativeSite o x) = x := by
  have hσ : ∀ i : Fin 2, (if (if i = 0 then o else Gauges.transverse o) = 0 then o
      else Gauges.transverse o) = i := by
    intro i
    fin_cases o <;> fin_cases i <;> rfl
  unfold RealizedAccess.relativeSite
  simp only [siteCoord_siteOfInt, hσ]
  exact siteOfInt_siteCoord x

theorem add_relativeSite_relativeSite (o : Fin 2) (z z' : Site) :
    z + RealizedAccess.relativeSite o (RealizedAccess.relativeSite o (z' - z)) = z' := by
  rw [relativeSite_relativeSite, add_sub_cancel]

/-! ### Templates -/

theorem keys_injective (I : Run P p S) (o : Fin 2) (R : ℕ) (c : ℤ × ℤ) :
    Function.Injective (RealizedAccess.keys I o R c) := by
  intro i j h
  have hi := Gauges.cell_phaseKey_wallCopy I WorldKind.primary o (c.1 + (i : ℕ) - R)
  have hj := Gauges.cell_phaseKey_wallCopy I WorldKind.primary o (c.1 + (j : ℕ) - R)
  have h' : Gauges.phaseKey I (Gauges.wallCopy I (Gauges.worldKey WorldKind.primary o 0)
      (c.1 + (i : ℕ) - R)) = Gauges.phaseKey I (Gauges.wallCopy I
        (Gauges.worldKey WorldKind.primary o 0) (c.1 + (j : ℕ) - R)) := h
  rw [h'] at hi
  have hij : (c.1 + (i : ℕ) - R : ℤ) = c.1 + (j : ℕ) - R := hi.symm.trans hj
  exact Fin.ext (by omega)

theorem indexedTemplate_key (I : Run P p S) {ι : Type*} {key : ι → WorldKey × (ℤ × ℤ)}
    (hinj : Function.Injective key) (a : ι → Fin (I.plan.phaseSize : ℕ)) (j : ι) :
    indexedTemplate I key a (key j) = a j := by
  have h : ∃ i, key i = key j := ⟨j, rfl⟩
  unfold indexedTemplate
  rw [dite_eq_left h, hinj (Classical.choose_spec h)]

/-- The phase assignment read by the shift of a template. -/
def shiftTemplate (I : Run P p S) (d : Site)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ) :=
  fun k => π (k.1, k.2 + -wallLongitudinalDisplacement I d k.1 + siteDisplacement I d)

/-- **The shift of a phase template is the template of the shifted sample.** -/
theorem completedCoarseShift_withPhases (I : Run P p S) (w : WorldKey) (d : Site)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) :
    completedCoarseShift I w d (withPhases I π ω) =
      withPhases I (shiftTemplate I d π) (completedCoarseShift I w d ω) := by
  funext q
  rcases q with ⟨k, e⟩ | ⟨r, i⟩ | ⟨v, x⟩ <;> rfl

theorem shiftTemplate_keys (I : Run P p S) (o : Fin 2) (d : Site) (R : ℕ) (c : ℤ × ℤ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (j : Fin (2 * R + 1)) :
    shiftTemplate I d π (RealizedAccess.keys I o R c j) =
      π (RealizedAccess.keys I o R (c + siteVec (RealizedAccess.relativeSite o d)) j) := by
  have h := ccsCoord_key I o d R c j
  have h' : (((RealizedAccess.keys I o R c j).1, (RealizedAccess.keys I o R c j).2 +
      -wallLongitudinalDisplacement I d (RealizedAccess.keys I o R c j).1 + siteDisplacement I d) :
        WorldKey × (ℤ × ℤ)) =
      RealizedAccess.keys I o R (c + siteVec (RealizedAccess.relativeSite o d)) j :=
    Sum.inr.inj (Sum.inr.inj h)
  unfold shiftTemplate
  rw [h']

section Gauged

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The reward reads only spatial coordinates and the phases of its wall keys.** -/
theorem reward_withPhases_congr (D : AccessDesign) (I : Run P p S) (o : Fin 2) (z : Site)
    (t : Fin D.τ) {π₁ π₂ : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)}
    (h : ∀ j, π₁ (RealizedAccess.keys I o (RealizedAccess.testRadius D I.plan.H) (siteVec z) j) =
      π₂ (RealizedAccess.keys I o (RealizedAccess.testRadius D I.plan.H) (siteVec z) j))
    (ξ : I.Ω) :
    RealizedAccess.reward hPF hp hMoment hμ D I o z t (withPhases I π₁ ξ) =
      RealizedAccess.reward hPF hp hMoment hμ D I o z t (withPhases I π₂ ξ) := by
  have hdep : ∀ i ∈ (RealizedAccess.cell I o ⁻¹' RealizedAccess.testCells D I o (D.type t) z ∩
      spatialSet I) ∪ phaseCoord I '' Set.range
        (RealizedAccess.keys I o (RealizedAccess.testRadius D I.plan.H) (siteVec z)),
      withPhases I π₁ ξ i = withPhases I π₂ ξ i := by
    intro i hi
    rcases hi with ⟨-, hsp⟩ | ⟨k, ⟨j, rfl⟩, rfl⟩
    · have hnp : i ∉ Fields.phaseCoordinates (I := I) := by
        rintro ⟨a, b, rfl⟩
        exact hsp (a, b) rfl
      rw [withPhases_of_not_mem I π₁ ξ hnp, withPhases_of_not_mem I π₂ ξ hnp]
    · show π₁ (RealizedAccess.keys I o (RealizedAccess.testRadius D I.plan.H) (siteVec z) j) =
        π₂ (RealizedAccess.keys I o (RealizedAccess.testRadius D I.plan.H) (siteVec z) j)
      exact h j
  unfold RealizedAccess.reward
  rw [spatialKernel_dependsOn I (I.Q F) _ _ _ _ hdep]

/-- **The template rewards at `z + relativeSite o d` and at `z` are identically
distributed.** -/
theorem reward_template_laws_of (D : AccessDesign) (I : Run P p S) (o : Fin 2)
    (ν : Fin (2 * RealizedAccess.testRadius D I.plan.H + 1) → Fin (I.plan.phaseSize : ℕ))
    (t : Fin D.τ) (z d : Site)
    (h014 : ∀ (z : Site) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)),
      (fun ω => RealizedAccess.reward hPF hp hMoment hμ D I o z t (withPhases I π ω)) =ᵐ[I.Q F]
        fun ω => RealizedAccess.rawReward hPF hp hMoment hμ D I o z t (withPhases I π ω))
    (h003 : ∀ π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ),
      (fun ω => RealizedAccess.improvement hPF hp hMoment hμ I o (D.type t)
          (z + RealizedAccess.relativeSite o d) (withPhases I π ω)) =ᵐ[I.Q F]
        fun ω => RealizedAccess.improvement hPF hp hMoment hμ I o (D.type t) z
          (completedCoarseShift I (RealizedAccess.world o) d (withPhases I π ω)))
    (h032c : ∀ π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ),
      (fun ω => RealizedAccess.charge hPF hp hMoment hμ D I o (D.type t)
          (z + RealizedAccess.relativeSite o d) (withPhases I π ω)) =ᵐ[I.Q F]
        fun ω => RealizedAccess.charge hPF hp hMoment hμ D I o (D.type t) z
          (completedCoarseShift I (RealizedAccess.world o) d (withPhases I π ω)))
    (h076 : MeasurePreserving (completedCoarseShift I (RealizedAccess.world o) d) (I.Q F) (I.Q F)) :
    IdentDistrib (rewardTemplate hPF hp hMoment hμ D I o ν (z + RealizedAccess.relativeSite o d) t)
      (rewardTemplate hPF hp hMoment hμ D I o ν z t) (I.Q F) (I.Q F) := by
  set w := RealizedAccess.world o with hw
  set z' := z + RealizedAccess.relativeSite o d with hz'
  set π' := indexedTemplate I (RealizedAccess.keys I o (RealizedAccess.testRadius D I.plan.H)
    (siteVec z')) ν with hπ'
  set πz := indexedTemplate I (RealizedAccess.keys I o (RealizedAccess.testRadius D I.plan.H)
    (siteVec z)) ν with hπz
  set T := completedCoarseShift I w d with hT
  have hmeas : ∀ y : Site, Measurable (RealizedAccess.reward hPF hp hMoment hμ D I o y t) :=
    fun y => measurable_reward hPF hp hMoment hμ D I o y t
      (fun c => measurable_accessEnvelope hPF hp hMoment hμ D I o c)
      (fun ty y => measurable_infimum hPF hp hMoment hμ I o ty y)
  -- the shifted assignment agrees with the template of `z` on its keys
  have hagree : ∀ j, shiftTemplate I d π'
      (RealizedAccess.keys I o (RealizedAccess.testRadius D I.plan.H) (siteVec z) j) =
      πz (RealizedAccess.keys I o (RealizedAccess.testRadius D I.plan.H) (siteVec z) j) := by
    intro j
    rw [shiftTemplate_keys, hπ', hπz, ← PilotAudited.siteVec_add,
      indexedTemplate_key I (keys_injective I o _ _), indexedTemplate_key I (keys_injective I o _ _)]
  -- the raw rewards after the shift
  have hraw : (fun ω => RealizedAccess.rawReward hPF hp hMoment hμ D I o z' t (withPhases I π' ω)) =ᵐ[I.Q F]
      fun ω => RealizedAccess.rawReward hPF hp hMoment hμ D I o z t (T (withPhases I π' ω)) := by
    filter_upwards [h003 π', h032c π'] with ω h1 h2
    unfold RealizedAccess.rawReward
    rw [h1, h2]
  -- the reward equals the raw reward at the shifted template, pulled back through the shift
  have hback : ∀ᵐ ω ∂I.Q F,
      RealizedAccess.reward hPF hp hMoment hμ D I o z t (withPhases I (shiftTemplate I d π') (T ω)) =
        RealizedAccess.rawReward hPF hp hMoment hμ D I o z t
          (withPhases I (shiftTemplate I d π') (T ω)) :=
    h076.quasiMeasurePreserving.ae (h014 z (shiftTemplate I d π'))
  have hae : rewardTemplate hPF hp hMoment hμ D I o ν z' t =ᵐ[I.Q F]
      rewardTemplate hPF hp hMoment hμ D I o ν z t ∘ T := by
    filter_upwards [h014 z' π', hraw, hback] with ω h1 h2 h3
    change RealizedAccess.reward hPF hp hMoment hμ D I o z' t (withPhases I π' ω) =
      RealizedAccess.reward hPF hp hMoment hμ D I o z t (withPhases I πz (T ω))
    have hc : T (withPhases I π' ω) = withPhases I (shiftTemplate I d π') (T ω) :=
      completedCoarseShift_withPhases I w d π' ω
    rw [h1, h2, hc, ← h3]
    exact reward_withPhases_congr hPF hp hMoment hμ D I o z t hagree (T ω)
  have hm1 : Measurable (rewardTemplate hPF hp hMoment hμ D I o ν z' t) :=
    (hmeas z').comp (measurable_withPhases I π')
  have hm2 : Measurable (rewardTemplate hPF hp hMoment hμ D I o ν z t) :=
    (hmeas z).comp (measurable_withPhases I πz)
  have hmap : Measure.map (rewardTemplate hPF hp hMoment hμ D I o ν z' t) (I.Q F) =
      Measure.map (rewardTemplate hPF hp hMoment hμ D I o ν z t) (I.Q F) := by
    rw [Measure.map_congr hae, ← Measure.map_map hm2 h076.measurable, h076.map_eq]
  exact ⟨hm1.aemeasurable, hm2.aemeasurable, hmap⟩

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
