/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.SI.Density
public import AhlbergHoffman.Strict.SI.Product

/-! # The density of the changed complete environment -/

public section

open MeasureTheory ProbabilityTheory Set Classical
open scoped NNReal ENNReal unitInterval

namespace AhlbergHoffman.Strict.SI

variable {U : Type*} [MeasurableSpace U]

theorem output_split {aLo bHi : ℝ≥0} {E : Finset Edge} (z : SIInput U E)
    (ha : ∀ e : ↥E, (z.2 e).2 ≤ aLo) :
    originalSplit E (siOutput bHi E z) =
      (R413.lowerAll bHi aLo ((originalSplit E z.1).1, z.2), (originalSplit E z.1).2) := by
  apply Prod.ext
  · funext e
    change siLowered bHi E z e = R413.lower bHi aLo (z.1.1 e, z.2 e)
    simp only [siLowered, dite_eq_left e.property, R413.lower, min_eq_left (ha e)]
  · apply Prod.ext
    · funext e
      change siLowered bHi E z e = z.1.1 e
      simp only [siLowered, dite_eq_right e.property]
    · rfl

theorem output_law {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    {aLo bHi : ℝ≥0} (hab : aLo < bHi) (hL : F (Iic aLo) ≠ 0)
    (ν : Measure U) [IsProbabilityMeasure ν] (ε : I) (E : Finset Edge) :
    siOutputLaw P ν F bHi aLo ε E = (P.prod ν).withDensity
      (fun o : Config × U => ENNReal.ofReal (siLikelihood F bHi aLo ε E o.1)) := by
  let : IsProbabilityMeasure (R413.Flo F aLo) := cond_isProbabilityMeasure hL
  let := auxiliary_probability F hL ε E
  let e := originalSplit (U := U) E
  let μ := Measure.pi fun _ : ↥E => F
  let ν₀ := (P.map (fun ω : Config => fun i : {i : Edge // i ∉ E} => ω i)).prod ν
  let κ := siAuxiliaryLaw F aLo ε E
  let f := R413.lowerAll (T := ↥E) bHi aLo
  let d := fun y : ↥E → ℝ≥0 => ∏ i, R413.Lden F bHi aLo ε (y i)
  have hd : Measurable d := Finset.measurable_prod _ fun i _ =>
    (R413.measurable_Lden F bHi aLo ε).comp (measurable_pi_apply i)
  have hupdate : Measurable (fun z : ((↥E → ℝ≥0) ×
      (({i : Edge // i ∉ E} → ℝ≥0) × U)) × SIAuxiliary E =>
      (f (z.1.1, z.2), z.1.2)) :=
    ((R413.measurable_lowerAll (bHi := bHi) (aLo := aLo)).comp
      (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd
  have hmap : (siOutputLaw P ν F bHi aLo ε E).map e =
      ((μ.prod κ).map f).prod ν₀ := by
    have ha : ∀ᵐ z ∂siInputLaw P ν F aLo ε E, ∀ i : ↥E, (z.2 i).2 ≤ aLo :=
      measurePreserving_snd.quasiMeasurePreserving.ae (ae_low_samples F hL ε E)
    calc (siOutputLaw P ν F bHi aLo ε E).map e
        = (siInputLaw P ν F aLo ε E).map (e ∘ siOutput bHi E) := by
          rw [siOutputLaw, Measure.map_map e.measurable (measurable_output bHi E)]
      _ = (siInputLaw P ν F aLo ε E).map
          (fun z => (f ((e z.1).1, z.2), (e z.1).2)) :=
            Measure.map_congr (ha.mono fun z hz => output_split z hz)
      _ = ((siInputLaw P ν F aLo ε E).map (Prod.map e id)).map
          (fun z => (f (z.1.1, z.2), z.1.2)) := by
            rw [Measure.map_map hupdate (e.measurable.prodMap measurable_id)]
            rfl
      _ = ((μ.prod ν₀).prod κ).map (fun z => (f (z.1.1, z.2), z.1.2)) := by
            rw [siInputLaw, ← Measure.map_prod_map, Measure.map_id,
              map_originalSplit hPF]
            all_goals fun_prop
      _ = _ := map_update_prod μ ν₀ κ f R413.measurable_lowerAll
  have hfinite : (μ.prod κ).map f = μ.withDensity d := by
    rw [show (μ.prod κ).map f = Measure.pi
        (fun _ : ↥E => F.withDensity (R413.Lden F bHi aLo ε)) from
      R413.map_lowerAll ε hab hL]
    exact R413.pi_withDensity F _ (R413.measurable_Lden F bHi aLo ε)
      (R413.lintegral_Lden ε hab hL)
  apply e.map_measurableEquiv_injective
  rw [hmap, hfinite, prod_withDensity_left hd]
  have hden : (fun o : Config × U => ENNReal.ofReal (siLikelihood F bHi aLo ε E o.1)) =
      (fun w => d w.1) ∘ e := by
    funext o
    exact ofReal_likelihood hab hL ε E o.1
  rw [hden, map_withDensity_comp (P.prod ν) e e.measurable
    (fun w => d w.1) (hd.comp measurable_fst)]
  rw [show (P.prod ν).map e = μ.prod ν₀ from map_originalSplit hPF ν E]

end AhlbergHoffman.Strict.SI
