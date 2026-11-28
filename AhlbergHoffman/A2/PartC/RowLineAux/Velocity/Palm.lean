/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.RowLineAux.Velocity.Move
public import AhlbergHoffman.A2.PartC.RowLineAux.Velocity.Pieces
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! # The finite measure on oriented transversal roots and its preserving successor -/

@[expose] public section

open MeasureTheory Set Classical
open scoped ENNReal

namespace AhlbergHoffman.A2.PartC.RowVelocity

noncomputable def palmMeasure (ν : Measure LineState) (ζ : ℤ × ℤ) (H : Set LineState) :
    Measure PalmData := (ν.prod (Measure.count : Measure (ℤ × Bool))).restrict (occupiedData ζ H)

noncomputable def swapEquiv (i j : ℤ × Bool) : (ℤ × Bool) ≃ᵐ (ℤ × Bool) where
  toEquiv := Equiv.swap i j
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_of_countable _

noncomputable def pieceEquiv (ξ : ℤ × ℤ) (p : ℤ × (ℤ × Bool) × (ℤ × Bool)) : PalmData ≃ᵐ PalmData :=
  (stateShiftEquiv (p.1 • rotZ ξ)).prodCongr (swapEquiv p.2.1 p.2.2)

theorem measurePreserving_move {ν : Measure LineState} [SFinite ν]
    {ξ ζ : ℤ × ℤ} (hζ : dotZ ξ ζ = 1)
    (hν : MeasurePreserving (stateShift (rotZ ξ)) ν ν)
    {H : Set LineState} (hHm : MeasurableSet H) (hHg : H ⊆ goodState)
    (hHi : ∀ (j : ℤ) (s : LineState), stateShift (j • rotZ ξ) s ∈ H ↔ s ∈ H) :
    MeasurePreserving (move ξ ζ H 1) (ν.prod Measure.count) (ν.prod Measure.count) := by
  let c : PalmData → ℤ × (ℤ × Bool) × (ℤ × Bool) := fun d =>
    (if d ∈ occupiedData ζ H then stepIndex ζ 1 d else 0, d.2, (move ξ ζ H 1 d).2)
  have hc : Measurable c :=
    (Measurable.ite (measurableSet_occupiedData ζ hHm) (measurable_stepIndex ζ 1) measurable_const).prodMk
      (measurable_snd.prodMk ((measurable_move ξ ζ hHm 1).snd))
  have hp (p : ℤ × (ℤ × Bool) × (ℤ × Bool)) :
      MeasurePreserving (pieceEquiv ξ p) (ν.prod Measure.count) (ν.prod Measure.count) :=
    (measurePreserving_stateShift_zsmul hν p.1).prod (measurePreserving_count_equiv (swapEquiv p.2.1 p.2.2))
  apply measurePreserving_of_countable_pieces _ (pieceEquiv ξ) hp c hc _
    (measurable_move ξ ζ hHm 1) (successorEquiv hζ hHm hHg hHi).bijective
  intro d
  change move ξ ζ H 1 d =
    (stateShift ((if d ∈ occupiedData ζ H then stepIndex ζ 1 d else 0) • rotZ ξ) d.1,
      Equiv.swap d.2 (move ξ ζ H 1 d).2 d.2)
  rw [Equiv.swap_apply_left]
  refine Prod.ext ?_ rfl
  by_cases hd : d ∈ occupiedData ζ H
  · rw [move, ite_eq_left hd, ite_eq_left hd]
    rfl
  · rw [move, ite_eq_right hd, ite_eq_right hd, zero_smul, stateShift_zero]

theorem measurePreserving_successor {ν : Measure LineState} [SFinite ν]
    {ξ ζ : ℤ × ℤ} (hζ : dotZ ξ ζ = 1)
    (hν : MeasurePreserving (stateShift (rotZ ξ)) ν ν)
    {H : Set LineState} (hHm : MeasurableSet H) (hHg : H ⊆ goodState)
    (hHi : ∀ (j : ℤ) (s : LineState), stateShift (j • rotZ ξ) s ∈ H ↔ s ∈ H) :
    MeasurePreserving (successorEquiv hζ hHm hHg hHi) (palmMeasure ν ζ H) (palmMeasure ν ζ H) := by
  have hpre : (move ξ ζ H 1) ⁻¹' occupiedData ζ H = occupiedData ζ H :=
    Set.ext fun d => move_mem_iff hζ hHg hHi 1 d
  have hh := (measurePreserving_move hζ hν hHm hHg hHi).restrict_preimage
    (measurableSet_occupiedData ζ hHm)
  rw [hpre] at hh
  exact hh

theorem palmMeasure_finite {ν : Measure LineState} [SFinite ν]
    {ζ : ℤ × ℤ} {H : Set LineState} (hHm : MeasurableSet H)
    (hmass : ∑' a : ℤ, ν {s | a • ζ ∈ occupied s} ≠ ∞) :
    IsFiniteMeasure (palmMeasure ν ζ H) := by
  have hb : (ν.prod (Measure.count : Measure (ℤ × Bool))) (occupiedData ζ H) ≤
      ∑' i : ℤ × Bool, ν {s | i.1 • ζ ∈ occupied s} := by
    rw [Measure.prod_apply_symm (measurableSet_occupiedData ζ hHm), lintegral_count]
    apply ENNReal.tsum_le_tsum
    intro i
    exact measure_mono fun s hs => hs.2
  have hs : ∑' i : ℤ × Bool, ν {s | i.1 • ζ ∈ occupied s} ≠ ∞ := by
    rw [ENNReal.tsum_prod' (f := fun i : ℤ × Bool => ν {s | i.1 • ζ ∈ occupied s})]
    simp only [tsum_bool]
    rw [ENNReal.tsum_add]
    exact ENNReal.add_ne_top.2 ⟨hmass, hmass⟩
  constructor
  rw [palmMeasure, Measure.restrict_apply_univ]
  exact lt_of_le_of_lt hb (lt_top_iff_ne_top.2 hs)

/-- Recentring by any of the countably many transverse roots preserves absolute
continuity of the environment marginal. -/
theorem rootEnv_absolutelyContinuous {P : Measure Config} [IsProbabilityMeasure P]
    (hP : IsTranslationInvariant P) {ν : Measure LineState} [SFinite ν]
    (hac : ν.map Prod.fst ≪ P) (ζ : ℤ × ℤ) {H : Set LineState} :
    (palmMeasure ν ζ H).map (rootEnv ζ) ≪ P := by
  apply Measure.AbsolutelyContinuous.mk
  intro N hNm hN
  rw [Measure.map_apply (measurable_rootEnv ζ) hNm]
  have hz : (ν.prod (Measure.count : Measure (ℤ × Bool))) ((rootEnv ζ) ⁻¹' N) = 0 := by
    rw [Measure.prod_apply_symm (hNm.preimage (measurable_rootEnv ζ)), lintegral_count]
    apply ENNReal.tsum_eq_zero.2
    intro i
    have he : P ((R418.envAct (i.1 • ζ)) ⁻¹' N) = 0 := by
      rw [(hP.measurePreserving_shift (i.1 • ζ)).measure_preimage hNm.nullMeasurableSet, hN]
    have hn := hac he
    rw [Measure.map_apply measurable_fst
      (hNm.preimage (Shape.shift (i.1 • ζ)).measurable)] at hn
    exact hn
  change (ν.prod (Measure.count : Measure (ℤ × Bool))).restrict (occupiedData ζ H)
    ((rootEnv ζ) ⁻¹' N) = 0
  rw [Measure.restrict_apply (hNm.preimage (measurable_rootEnv ζ))]
  exact measure_mono_null inter_subset_left hz

end AhlbergHoffman.A2.PartC.RowVelocity
