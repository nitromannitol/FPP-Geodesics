/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.WallShift
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Preserved
import Mathlib.Tactic

/-! # Almost-sure covariance of the baseline and spare roads

The primary baseline and the spare road are generated along the slot displacement `δ = k • periods o`
in completions whose keys the slot shift fixes and whose position classes it preserves (classes are
taken modulo the period). After the shift their input is the shifted input
(`input_slotShift_fixed`), so `AdmissibleRoad.covariance`, transported to the world by
`World.measurePreserving_translated_input`, gives the road relation almost surely
(`ae_worldRoad_slotShift`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Output AhlbergHoffman.Strict.R415.Closure.Improvement
  AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- `R'` is `R` reindexed by some `m`, translated by `-z`, with nominal clock lowered by `c` (the body of
`Closure.Improvement.RoadShift`). -/
def RoadShiftRel (R R' : ParametrizedWalk) (z : ℤ × ℤ) (c : ℤ) : Prop :=
  ∃ m : ℤ, (∀ i : ℤ, R.1.1 (i + m) = R'.1.1 i + z) ∧ ∀ t : ℝ, R.1.2 (t + m) = R'.1.2 t + c

/-- After the slot shift the input of a road of a fixed-key completion is the shifted input. -/
theorem input_slotShift_fixed (I : Run P p S) (o : Fin 2) (k : ℤ) (T : Set Edge) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (z : ℤ × ℤ)
    (hT : ∀ e, Bridge.edgeShift (k • I.periods o) e ∈ T ↔ e ∈ T)
    (hw : transitionKeyShift.act (k • I.periods o) w = w)
    (hr : copyShift transitionKeyShift (k • I.periods o) r = r) (ω : I.Ω) :
    World.input T w r z (slotShift I o k ω) =
      Roads.inputShift I.U (k • I.periods o) (World.input T w r z ω) := by
  have henv : World.environment T w (slotShift I o k ω) =
      Shape.shift (k • I.periods o) (World.environment T w ω) := by
    funext e
    rw [Shape.shift_apply_apply]
    by_cases he : e ∈ T
    · have he' := (hT e).mpr he
      rw [World.environment_retained _ _ _ he, World.environment_retained _ _ _ he']
      rfl
    · have he' : Bridge.edgeShift (k • I.periods o) e ∉ T := fun h => he ((hT e).mp h)
      rw [environment_exterior _ _ _ he, environment_exterior _ _ _ he']
      change ω (.inl (some (transitionKeyShift.act (k • I.periods o) w),
        Bridge.edgeShift (k • I.periods o) e)) = _
      rw [hw]
  have hseeds : World.seeds r (slotShift I o k ω) =
      Roads.privateShift I.U (k • I.periods o) (World.seeds r ω) := by
    rw [seeds_slotShift, hr]
  unfold World.input
  rw [henv, hseeds]
  show Roads.inputShift I.U z (Roads.inputShift I.U (k • I.periods o)
    (World.environment T w ω, World.seeds r ω)) = _
  exact AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.inputShift_comm I z
    (k • I.periods o) _

theorem periods_toPlane_zsmul (I : Run P p S) (o : Fin 2) (k : ℤ) :
    toPlane (k • I.periods o) = (I.n : ℝ) • ((k : ℝ) • direction I o) := by
  rw [R418.toPlane_zsmul, periods_toPlane, smul_comm]

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

include P in
/-- **A fixed-key road along the slot displacement is covariant almost surely.** -/
theorem ae_worldRoad_slotShift (hPF : IsIIDWeights P F) (I : Run P p S) (o : Fin 2) (k : ℤ)
    (T : Set Edge) (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize) (z : ℤ × ℤ)
    (hT : ∀ e, Bridge.edgeShift (k • I.periods o) e ∈ T ↔ e ∈ T)
    (hw : transitionKeyShift.act (k • I.periods o) w = w)
    (hr : copyShift transitionKeyShift (k • I.periods o) r = r) :
    ∀ᵐ ω ∂I.Q F, RoadShiftRel (World.road (inputRoad I o) T w r z ω)
      (World.road (inputRoad I o) T w r z (slotShift I o k ω)) (k • I.periods o) k := by
  let := I.U.sampleMeasurable
  have hm := World.measurePreserving_translated_input (U := I.U) hPF T w r z
  filter_upwards [hm.quasiMeasurePreserving.ae (inputRoad I o).covariance] with ω hω
  set q := World.input (U := I.U) T w r z ω
  obtain ⟨m, hv, hc⟩ := hω k (k • I.periods o) (periods_toPlane_zsmul I o k)
  have he : World.input (U := I.U) T w r z (slotShift I o k ω) =
      (q.1 ∘ Bridge.edgeShift (k • I.periods o), q.2 ∘ I.U.shift (k • I.periods o)) := by
    rw [input_slotShift_fixed I o k T w r z hT hw hr ω]
    simp only [Roads.inputShift, Roads.privateShift, Shape.shift_apply, q]
  refine ⟨m, fun j => ?_, fun t => ?_⟩
  · change ((inputRoad I o).rule q).1.1 (j + m) + z =
      ((inputRoad I o).rule (World.input T w r z (slotShift I o k ω))).1.1 j + z +
        k • I.periods o
    rw [he, hv]
    abel
  · change ((inputRoad I o).rule q).1.2 (t + m) =
      ((inputRoad I o).rule (World.input T w r z (slotShift I o k ω))).1.2 t + k
    rw [he]
    exact hc t

end Gauged

/-! ### The baseline and spare copies are fixed -/

theorem keyShift_fixed (kind : WorldKind) (hk : kind ∉ transKinds) (o : Fin 2) (x z : ℤ × ℤ) :
    transitionKeyShift.act z (Gauges.worldKey kind o x) = Gauges.worldKey kind o x := by
  rw [keyShift_worldKey]
  simp only [hk, ↓reduceIte]

theorem baselineKey_fixed (I : Run P p S) (o : Fin 2) (k : ℤ) :
    transitionKeyShift.act (k • I.periods o) (baselineKey o) = baselineKey o :=
  keyShift_fixed _ (by decide) o 0 _

theorem spareKey_fixed (I : Run P p S) (o : Fin 2) (k : ℤ) :
    transitionKeyShift.act (k • I.periods o) (spareKey o) = spareKey o :=
  keyShift_fixed _ (by decide) o 0 _

theorem retained_fixedKey (I : Run P p S) (kind : WorldKind) (hk : kind ∉ transKinds) (o : Fin 2)
    (k : ℤ) (e : Edge) :
    Bridge.edgeShift (k • I.periods o) e ∈ Gauges.retained I (Gauges.worldKey kind o 0) ↔
      e ∈ Gauges.retained I (Gauges.worldKey kind o 0) := by
  have h := retained_keyShift I kind o 0 k e
  rwa [keyShift_fixed kind hk] at h

theorem mk_period_zero (I : Run P p S) (o : Fin 2) (k : ℤ) :
    ((k • I.periods o : ℤ × ℤ) : RoadPosition (I.periods o)) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩)

/-- A seed copy of a fixed-key copy along orientation `o` is fixed by the slot copy shift. -/
theorem copyShift_seedCopy_fixed (I : Run P p S) (o : Fin 2) (k : ℤ)
    (r : RoadCopy I.periods I.plan.phaseSize) (hk : transitionKeyShift.act (k • I.periods o) r.1.1 = r.1.1)
    (ho : Gauges.copyOrientation I r = o) (z : ℤ × ℤ) :
    copyShift transitionKeyShift (k • I.periods o) (Gauges.seedCopy I r z) = Gauges.seedCopy I r z := by
  obtain ⟨⟨w, a, kind⟩, pos⟩ := r
  simp only at hk
  obtain rfl | rfl : o = 0 ∨ o = 1 := by fin_cases o <;> simp
  · cases pos with
    | inl q =>
      simp only [Gauges.seedCopy, copyShift, positionShift, Equiv.prodCongr_apply, Prod.map_apply,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.coe_addRight, Equiv.coe_refl, id_eq, hk,
        mk_period_zero I 0 k, add_zero]
    | inr q => exact absurd ho (by simp [Gauges.copyOrientation])
  · cases pos with
    | inl q => exact absurd ho (by simp [Gauges.copyOrientation])
    | inr q =>
      simp only [Gauges.seedCopy, copyShift, positionShift, Equiv.prodCongr_apply, Prod.map_apply,
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.coe_addRight, Equiv.coe_refl, id_eq, hk,
        mk_period_zero I 1 k, add_zero]

theorem copyOrientation_baselineCopy (I : Run P p S) (o : Fin 2) :
    Gauges.copyOrientation I (baselineCopy I o) = o := by
  obtain rfl | rfl : o = 0 ∨ o = 1 := by fin_cases o <;> simp
  · rfl
  · rfl

section Gauged2

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

include P in
/-- **Almost sure covariance of the baseline and spare roads under the slot shift.** -/
theorem ae_road_slotShift_eq (hPF : IsIIDWeights P F) (S : Schedule μ) (I : Run P p S) (o : Fin 2)
    (k : ℤ) :
    ∀ᵐ ω ∂I.Q F,
      RoadShiftRel (baselineRoad I o ω) (baselineRoad I o (slotShift I o k ω)) (k • I.periods o) k ∧
        RoadShiftRel (spareRoad I o ω) (spareRoad I o (slotShift I o k ω)) (k • I.periods o) k := by
  have hb := ae_worldRoad_slotShift hPF I o k (Gauges.retained I (baselineKey o)) (baselineKey o)
    (Gauges.seedCopy I (baselineCopy I o) (baselineShift I o)) (baselineShift I o)
    (retained_fixedKey I _ (by decide) o k) (baselineKey_fixed I o k)
    (copyShift_seedCopy_fixed I o k _ (baselineKey_fixed I o k) (copyOrientation_baselineCopy I o) _)
  have hs := ae_worldRoad_slotShift hPF I o k (Gauges.retained I (spareKey o)) (spareKey o)
    (Gauges.seedCopy I (spareCopy I o) (spareShift I o)) (spareShift I o)
    (retained_fixedKey I _ (by decide) o k) (spareKey_fixed I o k)
    (copyShift_seedCopy_fixed I o k _ (spareKey_fixed I o k) (copyOrientation_spareCopy I o) _)
  filter_upwards [hb, hs] with ω h1 h2
  rw [baselineRoad_eq_inputRoad, baselineRoad_eq_inputRoad, spareRoad_eq_inputRoad,
    spareRoad_eq_inputRoad]
  exact ⟨h1, h2⟩

end Gauged2

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement
