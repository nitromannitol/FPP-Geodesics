/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Interfaces.SI
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Separating a finite set of coordinates and transporting densities -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Classical
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.SI

def configSplit (E : Finset Edge) :
    Config ≃ᵐ (↥E → ℝ≥0) × ({e : Edge // e ∉ E} → ℝ≥0) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Edge => ℝ≥0) (fun e => e ∈ E)

theorem indep_restrictions {P : Measure Config} {F : Measure ℝ≥0}
    (hPF : IsIIDWeights P F) (E : Finset Edge) :
    IndepFun (fun ω : Config => fun e : ↥E => ω e)
      (fun ω : Config => fun e : {e : Edge // e ∉ E} => ω e) P := by
  have h := indep_iSup_of_disjoint
    (fun e : Edge => (measurable_pi_apply e).comap_le) hPF.1
    (show Disjoint (E : Set Edge) (E : Set Edge)ᶜ from disjoint_compl_right)
  change Indep _ _ P
  simpa only [MeasurableSpace.pi, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp, Function.comp_def, iSup_subtype,
    Finset.mem_coe, mem_compl_iff] using h

theorem map_configSplit {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} (hPF : IsIIDWeights P F) (E : Finset Edge) :
    P.map (configSplit E) = (Measure.pi fun _ : ↥E => F).prod
      (P.map (fun ω : Config => fun e : {e : Edge // e ∉ E} => ω e)) := by
  have hinside := (hPF.1.precomp (g := fun e : ↥E => (e : Edge)) Subtype.val_injective).hasLaw_pi
    (fun e : ↥E => hPF.2 e)
  have h := (indep_restrictions hPF E).map_prod_eq_prod_map_map
    (measurable_pi_iff.2 fun e : ↥E => measurable_pi_apply (e : Edge)).aemeasurable
    (measurable_pi_iff.2 fun e : {e : Edge // e ∉ E} =>
      measurable_pi_apply (e : Edge)).aemeasurable
  change P.map (configSplit E) = _ at h
  rw [hinside.map_eq] at h
  exact h

/-- The original environment as region weights and unchanged exterior/private data. -/
def originalSplit {U : Type*} [MeasurableSpace U] (E : Finset Edge) :
    (Config × U) ≃ᵐ (↥E → ℝ≥0) × (({e : Edge // e ∉ E} → ℝ≥0) × U) :=
  ((configSplit E).prodCongr (MeasurableEquiv.refl U)).trans MeasurableEquiv.prodAssoc

theorem map_originalSplit {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    {U : Type*} [MeasurableSpace U]
    (ν : Measure U) [IsProbabilityMeasure ν] (E : Finset Edge) :
    (P.prod ν).map (originalSplit E) = (Measure.pi fun _ : ↥E => F).prod
      ((P.map (fun ω : Config => fun e : {e : Edge // e ∉ E} => ω e)).prod ν) := by
  change (P.prod ν).map (MeasurableEquiv.prodAssoc ∘ Prod.map (configSplit E) id) = _
  rw [← Measure.map_map MeasurableEquiv.prodAssoc.measurable
    ((configSplit E).measurable.prodMap measurable_id),
    ← Measure.map_prod_map, Measure.map_id, map_configSplit hPF,
    Measure.prodAssoc_prod]
  all_goals fun_prop

section Transport

variable {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]

theorem map_withDensity_comp (μ : Measure A) (g : A → B) (hg : Measurable g)
    (f : B → ℝ≥0∞) (hf : Measurable f) :
    (μ.withDensity (f ∘ g)).map g = (μ.map g).withDensity f := by
  ext s hs
  rw [Measure.map_apply hg hs, withDensity_apply _ (hg hs), withDensity_apply _ hs,
    ← lintegral_indicator (hg hs), ← lintegral_indicator hs,
    lintegral_map (hf.indicator hs) hg]
  rfl

/-- Reordering three independent inputs so the first and third can be changed together. -/
theorem map_update_prod (μ : Measure A) (ν : Measure B) (κ : Measure C)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
    (f : A × C → D) (hf : Measurable f) :
    ((μ.prod ν).prod κ).map (fun z => (f (z.1.1, z.2), z.1.2)) =
      ((μ.prod κ).map f).prod ν := by
  let s : (A × B) × C ≃ᵐ (A × C) × B :=
    MeasurableEquiv.prodAssoc.trans
      ((MeasurableEquiv.refl A).prodCongr MeasurableEquiv.prodComm) |>.trans
        MeasurableEquiv.prodAssoc.symm
  have hs : ((μ.prod ν).prod κ).map s = (μ.prod κ).prod ν := by
    have h₁ := measurePreserving_prodAssoc μ ν κ
    have h₂ := (MeasurePreserving.id μ).prod
      (Measure.measurePreserving_swap (μ := ν) (ν := κ))
    have h₃ : MeasurePreserving
        (MeasurableEquiv.prodAssoc.symm : A × C × B → (A × C) × B)
        (μ.prod (κ.prod ν)) ((μ.prod κ).prod ν) :=
      (measurePreserving_prodAssoc μ κ ν).symm MeasurableEquiv.prodAssoc
    exact (h₃.comp (h₂.comp h₁)).map_eq
  have hmap := Measure.map_prod_map (μ.prod κ) ν hf measurable_id
  rw [Measure.map_id] at hmap
  rw [hmap, ← hs, Measure.map_map (hf.prodMap measurable_id) s.measurable]
  rfl

end Transport

end AhlbergHoffman.Strict.SI
