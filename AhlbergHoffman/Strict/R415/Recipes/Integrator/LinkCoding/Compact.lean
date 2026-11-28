/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Compact constrained endpoint minima

Textbook extrema, used by the physical route coding in this directory. Empty
constraint sets have value `⊤`. The value is measurable for arbitrary
measurable local inputs, without a measurable-space hypothesis on those
inputs beyond pointwise measurability of the continuous constraints/cost.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]

def constrainedMinimum (F c : C(K, ℝ)) : EReal :=
  ⨅ x : {x : K // F x = 0}, (c x : EReal)

omit [CompactSpace K] [T2Space K] in
theorem constrainedMinimum_empty (F c : C(K, ℝ)) (he : ¬∃ x, F x = 0) :
    constrainedMinimum F c = ⊤ := by
  apply le_antisymm le_top
  apply le_iInf
  intro x
  exact (he ⟨x.1, x.2⟩).elim

omit [T2Space K] in
theorem constrainedMinimum_attained (F c : C(K, ℝ)) (hne : ∃ x, F x = 0) :
    ∃ x, F x = 0 ∧ constrainedMinimum F c = (c x : EReal) ∧
      ∀ y, F y = 0 → c x ≤ c y := by
  have hc : IsCompact {x : K | F x = 0} := (isClosed_eq F.continuous continuous_const).isCompact
  obtain ⟨x, hx, hmin⟩ := hc.exists_isMinOn hne c.continuous.continuousOn
  refine ⟨x, hx, le_antisymm (iInf_le (fun y : {x : K // F x = 0} => (c y : EReal)) ⟨x, hx⟩) (le_iInf fun y => ?_), hmin⟩
  exact EReal.coe_le_coe_iff.mpr (hmin y.2)

omit [T2Space K] in
theorem constrainedMinimum_le_iff (F c : C(K, ℝ)) {r : EReal} (hr : r ≠ ⊤) :
    constrainedMinimum F c ≤ r ↔ ∃ x, F x = 0 ∧ (c x : EReal) ≤ r := by
  by_cases hn : ∃ x, F x = 0
  · obtain ⟨x, hx, heq, _⟩ := constrainedMinimum_attained F c hn
    constructor
    · intro h
      exact ⟨x, hx, heq ▸ h⟩
    · rintro ⟨y, hy, hcy⟩
      exact (iInf_le (fun y : {x : K // F x = 0} => (c y : EReal)) ⟨y, hy⟩).trans hcy
  · rw [constrainedMinimum_empty F c hn]
    constructor
    · intro h
      exact (hr (top_le_iff.mp h)).elim
    · rintro ⟨x, hx, _⟩
      exact (hn ⟨x, hx⟩).elim

omit [T2Space K] in
/-- Closed sublevel sets follow by projection along the compact fraction
space. This also covers constraints supported only at boundary fractions. -/
theorem lowerSemicontinuous_constrainedMinimum :
    LowerSemicontinuous (fun p : C(K, ℝ) × C(K, ℝ) => constrainedMinimum p.1 p.2) := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro r
  by_cases hr : r = ⊤
  · subst r
    simpa only [Iic_top, preimage_univ] using isClosed_univ
  · have hF : Continuous (fun p : (C(K, ℝ) × C(K, ℝ)) × K => p.1.1 p.2) :=
      continuous_eval.comp ((continuous_fst.fst).prodMk continuous_snd)
    have hc : Continuous (fun p : (C(K, ℝ) × C(K, ℝ)) × K => (p.1.2 p.2 : EReal)) :=
      continuous_coe_real_ereal.comp
        (continuous_eval.comp ((continuous_fst.snd).prodMk continuous_snd))
    have hs : IsClosed {p : (C(K, ℝ) × C(K, ℝ)) × K | p.1.1 p.2 = 0 ∧
        (p.1.2 p.2 : EReal) ≤ r} :=
      (isClosed_eq hF continuous_const).inter (isClosed_le hc continuous_const)
    have heq : (fun p : C(K, ℝ) × C(K, ℝ) => constrainedMinimum p.1 p.2) ⁻¹' Iic r =
        Prod.fst '' {p : (C(K, ℝ) × C(K, ℝ)) × K | p.1.1 p.2 = 0 ∧
          (p.1.2 p.2 : EReal) ≤ r} := by
      ext p
      change constrainedMinimum p.1 p.2 ≤ r ↔ _
      constructor
      · intro h
        obtain ⟨x, hx, hc⟩ := (constrainedMinimum_le_iff p.1 p.2 hr).mp h
        exact ⟨(p, x), ⟨hx, hc⟩, rfl⟩
      · rintro ⟨⟨p', x⟩, ⟨hx, hc⟩, hpp⟩
        change p' = p at hpp
        subst p'
        exact (constrainedMinimum_le_iff p.1 p.2 hr).mpr ⟨x, hx, hc⟩
    rw [heq]
    exact isClosedMap_fst_of_compactSpace _ hs

theorem measurable_constrainedMinimum [SecondCountableTopology K] :
    Measurable (fun p : C(K, ℝ) × C(K, ℝ) => constrainedMinimum p.1 p.2) :=
  lowerSemicontinuous_constrainedMinimum.measurable

/-- Measurability from literal continuous constraint/cost records. -/
theorem measurable_constrainedMinimum_family [SecondCountableTopology K]
    {Ω : Type*} [MeasurableSpace Ω] (F c : Ω → C(K, ℝ))
    (hF : ∀ x, Measurable (fun ω => F ω x))
    (hc : ∀ x, Measurable (fun ω => c ω x)) :
    Measurable (fun ω => constrainedMinimum (F ω) (c ω)) :=
  measurable_constrainedMinimum.comp
    ((ContinuousMap.measurable_iff_eval.mpr hF).prodMk (ContinuousMap.measurable_iff_eval.mpr hc))

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding
