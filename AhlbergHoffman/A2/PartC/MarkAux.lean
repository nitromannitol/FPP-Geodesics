/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.ShiftAction
public import AhlbergHoffman.R418.Basic.Extension
public import Mathlib.Dynamics.Ergodic.RadonNikodym
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Invariant marks on stationary extensions

An absolutely continuous finite invariant measure is a scalar multiple of the ergodic
environment law. Applying this to restrictions by events of an invariant mark proves
independence of the environment and the mark.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace AhlbergHoffman.A2.PartC.Mark

/-- A finite invariant measure absolutely continuous with respect to an ergodic environment
law is the scalar multiple determined by its total mass. -/
theorem eq_smul_of_invariant_ac {P ν : Measure Config} [IsProbabilityMeasure P]
    [IsFiniteMeasure ν] (hP : IsTranslationErgodic P)
    (hν : ∀ z, MeasurePreserving (R418.envAct z) ν ν) (hac : ν ≪ P) :
    ν = ν univ • P := by
  obtain ⟨c, hc⟩ := exists_ae_eq_const_of_latticeShift hP
    (Measure.measurable_rnDeriv ν P).ennreal_toReal (fun z => by
      have hz := (hν z).rnDeriv_comp_aeEq (hP.1.measurePreserving_shift z)
      rw [latticeShift_eq_shift]
      exact hz.fun_comp ENNReal.toReal)
  have hd : ν.rnDeriv P =ᵐ[P] fun _ => ENNReal.ofReal c := by
    filter_upwards [hc, Measure.rnDeriv_ne_top ν P] with x hx hfin
    rw [← ENNReal.ofReal_toReal hfin, hx]
  have heq : ν = ENNReal.ofReal c • P := by
    ext s hs
    calc
      ν s = ∫⁻ x in s, ν.rnDeriv P x ∂P := (Measure.setLIntegral_rnDeriv hac s).symm
      _ = ∫⁻ _ in s, ENNReal.ofReal c ∂P := lintegral_congr_ae (ae_restrict_of_ae hd)
      _ = (ENNReal.ofReal c • P) s := by simp
  have hm := congrArg (fun μ : Measure Config => μ univ) heq
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] at hm
  rwa [← hm] at heq

/-- Restricting to an event determined by an invariant mark gives an invariant environment
measure. -/
theorem measurePreserving_restrict_map {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Config} {Q : Measure Ω} {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config}
    (hE : R418.IsStationaryExtension P Q τ π) {U : Ω → β} (hU : Measurable U)
    (hinv : ∀ z, U ∘ τ z =ᵐ[Q] U) {B : Set β} (hB : MeasurableSet B) (z : ℤ × ℤ) :
    MeasurePreserving (R418.envAct z) ((Q.restrict (U ⁻¹' B)).map π)
      ((Q.restrict (U ⁻¹' B)).map π) := by
  have hpre : τ z ⁻¹' (U ⁻¹' B) =ᵐ[Q] U ⁻¹' B := (hinv z).preimage B
  have hres : MeasurePreserving (τ z) (Q.restrict (U ⁻¹' B))
      (Q.restrict (U ⁻¹' B)) := by
    have h := (hE.measurePreserving_act z).restrict_preimage (hU hB)
    rwa [Measure.restrict_congr_set hpre] at h
  refine ⟨(Shape.shift z).measurable, ?_⟩
  rw [Measure.map_map (Shape.shift z).measurable hE.measurable_factor]
  have hcomp : R418.envAct z ∘ π = π ∘ τ z := funext fun w => (hE.factor_act z w).symm
  rw [hcomp, ← Measure.map_map hE.measurable_factor (hE.measurable_act z), hres.map_eq]

/-- An invariant measurable mark is independent of an ergodic environment factor. -/
theorem map_pair_eq_prod {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Config} [IsProbabilityMeasure P] (hP : IsTranslationErgodic P)
    {Q : Measure Ω} [IsProbabilityMeasure Q] {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config}
    (hE : R418.IsStationaryExtension P Q τ π) {U : Ω → β} (hU : Measurable U)
    (hinv : ∀ z, U ∘ τ z =ᵐ[Q] U) :
    Q.map (fun w => (π w, U w)) = P.prod (Q.map U) := by
  symm
  apply Measure.prod_eq
  intro A B hA hB
  let ν := (Q.restrict (U ⁻¹' B)).map π
  have hle : ν ≤ P := by
    rw [← hE.measurePreserving_factor.map_eq]
    exact Measure.map_mono Measure.restrict_le_self hE.measurable_factor
  have heq : ν = ν univ • P := eq_smul_of_invariant_ac hP
    (measurePreserving_restrict_map hE hU hinv hB) (Measure.absolutelyContinuous_of_le hle)
  have hmass : ν univ = Q (U ⁻¹' B) := by
    simp only [ν, Measure.map_apply hE.measurable_factor MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  have hνA : ν A = P A * Q (U ⁻¹' B) := by
    rw [heq, Measure.smul_apply, hmass, smul_eq_mul, mul_comm]
  rw [Measure.map_apply (hE.measurable_factor.prodMk hU) (hA.prod hB),
    Measure.map_apply hU hB]
  dsimp only [ν] at hνA
  rw [Measure.map_apply hE.measurable_factor hA,
    Measure.restrict_apply (hE.measurable_factor hA)] at hνA
  exact hνA

/-- A measure-preserving map preserving the conditioning variable also preserves almost
every conditional law. -/
theorem ae_measurePreserving_condDistrib {Ω β : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace β] {Q : Measure Ω}
    [IsFiniteMeasure Q] {T : Ω → Ω} (hT : MeasurePreserving T Q Q) {U : Ω → β}
    (hU : Measurable U) (hinv : U ∘ T =ᵐ[Q] U) :
    ∀ᵐ u ∂(Q.map U), MeasurePreserving T (condDistrib id U Q u) (condDistrib id U Q u) := by
  have hmap := condDistrib_map (X := U) (Y := id) (ν := Q) (f := T)
    hU.aemeasurable measurable_id.aemeasurable hT.measurable.aemeasurable
  simp only [hT.map_eq, Measure.map_congr hinv, condDistrib_congr_right hinv] at hmap
  have hcomp := condDistrib_comp (μ := Q) (Y := id) hU.aemeasurable
    measurable_id.aemeasurable hT.measurable
  filter_upwards [hmap, hcomp] with u hmapu hcompu
  refine ⟨hT.measurable, ?_⟩
  rw [← Kernel.map_apply _ hT.measurable]
  exact (hmapu.trans hcompu).symm

/-- Independence of a factor and the conditioning variable fixes the factor marginal
of almost every conditional law. -/
theorem ae_measurePreserving_factor_condDistrib {Ω β : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace β]
    {P : Measure Config} [IsProbabilityMeasure P] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {π : Ω → Config} (hπ : Measurable π) {U : Ω → β} (hU : Measurable U)
    (hind : Q.map (fun w => (π w, U w)) = P.prod (Q.map U)) :
    ∀ᵐ u ∂(Q.map U), MeasurePreserving π (condDistrib id U Q u) P := by
  have hswap : Q.map (fun w => (U w, π w)) = (Q.map U).prod P := by
    calc
      Q.map (fun w => (U w, π w)) =
          (Q.map (fun w => (π w, U w))).map Prod.swap := by
        rw [Measure.map_map measurable_swap (hπ.prodMk hU)]
        rfl
      _ = (Q.map U).prod P := by rw [hind, Measure.prod_swap]
  have hconst := condDistrib_ae_eq_of_measure_eq_compProd (μ := Q) (X := U) (Y := π)
    (κ := Kernel.const β P) hU.aemeasurable hπ.aemeasurable (by
      rw [Measure.compProd_const]
      exact hswap)
  have hcomp := condDistrib_comp (μ := Q) (Y := id) hU.aemeasurable measurable_id.aemeasurable hπ
  filter_upwards [hconst, hcomp] with u hconstu hcompu
  refine ⟨hπ, ?_⟩
  rw [← Kernel.map_apply _ hπ, ← hcompu]
  exact hconstu

end AhlbergHoffman.A2.PartC.Mark
