/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.Supports
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic

/-! # Extending an independent class of indicators by constant zero indicators -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace AhlbergHoffman.Strict.R415.P4

def maskedIndicator {Ω ι κ : Type*} [DecidableEq κ]
    (I : ι → Ω → Bool) (col : ι → κ) (r : κ) (z : ι) (ω : Ω) : Bool :=
  if col z = r then I z ω else false

theorem maskedIndicator_iIndepFun {Ω ι κ : Type*} [mΩ : MeasurableSpace Ω] [DecidableEq κ]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (I : ι → Ω → Bool)
    (hI : ∀ z, Measurable (I z)) (col : ι → κ) (r : κ)
    (hind : iIndepFun (fun z : {z : ι // col z = r} => I z) Q) :
    iIndepFun (maskedIndicator I col r) Q := by
  let σ (u : {z : ι // col z = r}) := MeasurableSpace.comap (I u) inferInstance
  have hσ u : σ u ≤ mΩ := (hI u).comap_le
  have hi : iIndep σ Q := (iIndepFun_iff_iIndep (fun _ => inferInstance) (fun z : {z : ι // col z = r} => I z) Q).1 hind
  let S (z : ι) : Set {z : ι // col z = r} := {u | (u : ι) = z}
  have hS : Pairwise (fun z w => Disjoint (S z) (S w)) := by
    intro z w hzw
    apply Set.disjoint_left.2
    intro u hz hw
    exact hzw (hz.symm.trans hw)
  apply iIndepFun_of_disjoint_supports σ hσ hi S hS
  intro z
  by_cases hz : col z = r
  · change Measurable[⨆ u ∈ S z, σ u] (fun ω => if col z = r then I z ω else false)
    simp only [ite_eq_left hz]
    have hm : Measurable[σ ⟨z, hz⟩] (I z) := measurable_iff_comap_le.2 le_rfl
    exact hm.mono (le_iSup_of_le ⟨z, hz⟩ (le_iSup_of_le rfl le_rfl)) le_rfl
  · change Measurable[⨆ u ∈ S z, σ u] (fun ω => if col z = r then I z ω else false)
    simp only [ite_eq_right hz]
    exact measurable_const

theorem measurable_maskedIndicator {Ω ι κ : Type*} [MeasurableSpace Ω] [DecidableEq κ]
    (I : ι → Ω → Bool) (hI : ∀ z, Measurable (I z)) (col : ι → κ) (r : κ) (z : ι) :
    Measurable (maskedIndicator I col r z) := by
  by_cases hz : col z = r
  · change Measurable (fun ω => if col z = r then I z ω else false)
    simpa only [ite_eq_left hz] using hI z
  · change Measurable (fun ω => if col z = r then I z ω else false)
    simpa only [ite_eq_right hz] using (measurable_const : Measurable (fun _ : Ω => false))

end AhlbergHoffman.Strict.R415.P4
