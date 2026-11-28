/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.SICoupledEvent
public import AhlbergHoffman.Strict.Roads.EventProbabilities

/-! # Integrating conditional saving into a complete-output event bound

The conditional auxiliary-fibre
probability is integrated before the likelihood is applied. The changed
event retains the full original private input and recomputes the route.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace AhlbergHoffman.Strict.Roads

local instance outputEventMeasurablePath : MeasurableSpace SIPath := ⊤
local instance outputEventMeasurableOptionPath : MeasurableSpace (Option SIPath) := ⊤

theorem measureReal_output_event_ge {V : Type*} [MeasurableSpace V]
    (P : Measure Config) [IsProbabilityMeasure P] (ν : Measure V) [IsProbabilityMeasure ν]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (bHi aLo : ℝ≥0)
    (hL : F (Iic aLo) ≠ 0) (ε : unitInterval) (E : Finset Edge)
    (ρ : Config × V → SIPath) (hρ : Measurable ρ)
    (σ : Config × V → Option SIPath) (hσ : Measurable σ) (gap saving : ℝ)
    (failure bad : Set (Config × V)) (hfailure : MeasurableSet failure)
    (hbad : NullMeasurableSet bad (P.prod ν))
    (hcond : ∀ o ∉ failure, ENNReal.ofReal (7/8 : ℝ) ≤
      siAuxiliaryLaw F aLo ε E (Prod.mk o ⁻¹' crossingSavingEvent ρ bHi E gap))
    (himp : ∀ᵐ z ∂siInputLaw P ν F aLo ε E,
      z ∈ crossingSavingEvent ρ bHi E gap → z.1 ∉ bad →
        siOutput bHi E z ∈ routeSavingEvent σ saving) :
    1-(P.prod ν).real failure-1/8-(P.prod ν).real bad ≤
      (siOutputLaw P ν F bHi aLo ε E).real (routeSavingEvent σ saving) := by
  let := SI.auxiliary_probability F hL ε E
  let : IsProbabilityMeasure (siInputLaw P ν F aLo ε E) := by
    unfold siInputLaw
    infer_instance
  have hS := measurableSet_crossingSavingEvent hρ bHi E gap
  have hA := measurableSet_routeSavingEvent hσ saving
  have hs := measureReal_prod_ge_of_fibres (P.prod ν) (siAuxiliaryLaw F aLo ε E)
    hS hfailure (by norm_num : (0 : ℝ) ≤ 1/8) (by norm_num : (1/8 : ℝ) ≤ 1) (by
      norm_num only [show (1 : ℝ)-1/8 = 7/8 by norm_num]
      exact hcond)
  change 1-(P.prod ν).real failure-1/8 ≤
    (siInputLaw P ν F aLo ε E).real (crossingSavingEvent ρ bHi E gap) at hs
  have hfst : MeasurePreserving Prod.fst (siInputLaw P ν F aLo ε E) (P.prod ν) := measurePreserving_fst
  have hbadReal : (siInputLaw P ν F aLo ε E).real (Prod.fst ⁻¹' bad) = (P.prod ν).real bad := by
    change ((siInputLaw P ν F aLo ε E) (Prod.fst ⁻¹' bad)).toReal = ((P.prod ν) bad).toReal
    rw [hfst.measure_preimage hbad]
  have houtput : (siOutputLaw P ν F bHi aLo ε E).real (routeSavingEvent σ saving) =
      (siInputLaw P ν F aLo ε E).real (siOutput bHi E ⁻¹' routeSavingEvent σ saving) := by
    unfold Measure.real siOutputLaw
    rw [Measure.map_apply (SI.measurable_output bHi E) hA]
  have hi := measureReal_sub_le_of_ae_imp (siInputLaw P ν F aLo ε E)
    (crossingSavingEvent ρ bHi E gap) (Prod.fst ⁻¹' bad) (siOutput bHi E ⁻¹' routeSavingEvent σ saving) himp
  rw [hbadReal, ← houtput] at hi
  linarith only [hs, hi]

end AhlbergHoffman.Strict.Roads
