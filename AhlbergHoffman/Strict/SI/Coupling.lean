/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Interfaces.SI
public import AhlbergHoffman.R413.Lowering.Coupling

/-! # Measurability and simultaneous monotonicity of the literal SI coupling -/

public section

open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.SI

variable {U : Type*} [MeasurableSpace U]

theorem measurable_lowered (bHi : ℝ≥0) (E : Finset Edge) :
    Measurable (siLowered (U := U) bHi E) := by
  refine measurable_pi_iff.2 fun e => ?_
  by_cases he : e ∈ E
  · simp only [siLowered, dite_eq_left he]
    refine Measurable.ite ?_ ((measurable_pi_apply (⟨e, he⟩ : ↥E)).comp measurable_snd).snd
      ((measurable_pi_apply e).comp measurable_fst.fst)
    exact (measurableSet_eq_fun
      ((measurable_pi_apply (⟨e, he⟩ : ↥E)).comp measurable_snd).fst measurable_const).inter
      (measurableSet_lt (f := fun _ : SIInput U E => bHi) (g := fun z => z.1.1 e)
        measurable_const ((measurable_pi_apply e).comp measurable_fst.fst))
  · simpa only [siLowered, dite_eq_right he, Function.comp_def] using
      (measurable_pi_apply e).comp (measurable_fst.fst :
        Measurable (fun z : SIInput U E => z.1.1))

theorem measurable_output (bHi : ℝ≥0) (E : Finset Edge) :
    Measurable (siOutput (U := U) bHi E) :=
  (measurable_lowered bHi E).prodMk measurable_fst.snd

theorem auxiliary_probability (F : Measure ℝ≥0) [IsProbabilityMeasure F] {aLo : ℝ≥0}
    (hL : F (Iic aLo) ≠ 0) (ε : unitInterval) (E : Finset Edge) :
    IsProbabilityMeasure (siAuxiliaryLaw F aLo ε E) := by
  let : IsProbabilityMeasure (F[|Iic aLo]) := cond_isProbabilityMeasure hL
  unfold siAuxiliaryLaw
  infer_instance

theorem ae_low_samples (F : Measure ℝ≥0) [IsProbabilityMeasure F] {aLo : ℝ≥0}
    (hL : F (Iic aLo) ≠ 0) (ε : unitInterval) (E : Finset Edge) :
    ∀ᵐ a ∂siAuxiliaryLaw F aLo ε E, ∀ e : ↥E, (a e).2 ≤ aLo := by
  let : IsProbabilityMeasure (F[|Iic aLo]) := cond_isProbabilityMeasure hL
  rw [ae_all_iff]
  intro e
  have hs : ∀ᵐ x ∂((bernoulliMeasure true false ε).prod (F[|Iic aLo])), x.2 ≤ aLo :=
    measurePreserving_snd.quasiMeasurePreserving.ae (ae_cond_mem measurableSet_Iic)
  exact (measurePreserving_eval
    (fun _ : ↥E => (bernoulliMeasure true false ε).prod (F[|Iic aLo])) e).quasiMeasurePreserving.ae hs

omit [MeasurableSpace U] in
theorem lowered_le {bHi aLo : ℝ≥0} (hab : aLo < bHi) {E : Finset Edge}
    (o : Config × U) (a : SIAuxiliary E) (ha : ∀ e : ↥E, (a e).2 ≤ aLo) :
    ∀ e : Edge, siLowered bHi E (o, a) e ≤ o.1 e := by
  intro e
  by_cases he : e ∈ E
  · simp only [siLowered, dite_eq_left he]
    split_ifs with h
    · exact (ha ⟨e, he⟩).trans (hab.le.trans h.2.le)
    · exact le_rfl
  · simp only [siLowered, dite_eq_right he, le_refl]

theorem ae_lowered_le (P : Measure Config) (ν : Measure U) [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν] (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {bHi aLo : ℝ≥0} (hab : aLo < bHi) (hL : F (Iic aLo) ≠ 0)
    (ε : unitInterval) (E : Finset Edge) :
    ∀ᵐ z ∂siInputLaw P ν F aLo ε E, ∀ e : Edge, siLowered bHi E z e ≤ z.1.1 e := by
  let := auxiliary_probability F hL ε E
  have ha : ∀ᵐ z ∂siInputLaw P ν F aLo ε E, ∀ e : ↥E, (z.2 e).2 ≤ aLo :=
    measurePreserving_snd.quasiMeasurePreserving.ae
      (ae_low_samples F hL ε E)
  filter_upwards [ha] with z hz
  exact lowered_le hab z.1 z.2 hz

theorem walkCost_mono {ω ω' : Config} (h : ∀ e, ω' e ≤ ω e)
    {x y : ℤ × ℤ} (path : grid.Walk x y) : walkCost ω' path ≤ walkCost ω path := by
  unfold walkCost
  induction path.darts with
  | nil => exact le_refl _
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h ⟨d.edge, d.edge_mem⟩) ih

theorem ae_walkCost_le (P : Measure Config) (ν : Measure U) [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν] (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {bHi aLo : ℝ≥0} (hab : aLo < bHi) (hL : F (Iic aLo) ≠ 0)
    (ε : unitInterval) (E : Finset Edge) :
    ∀ᵐ z ∂siInputLaw P ν F aLo ε E, ∀ (x y : ℤ × ℤ) (path : grid.Walk x y),
      walkCost (siLowered bHi E z) path ≤ walkCost z.1.1 path := by
  filter_upwards [ae_lowered_le P ν F hab hL ε E] with z hz x y path
  exact walkCost_mono hz path

end AhlbergHoffman.Strict.SI
