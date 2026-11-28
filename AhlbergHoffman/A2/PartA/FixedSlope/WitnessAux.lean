/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.BasicAux
public import AhlbergHoffman.A2.PartA.FixedSlope.WitnessAuxSelection

/-!
# Fixed-slope uniqueness: almost everywhere measurable witnesses

The selection is made under the fixed probability measure, with no covariance
or coalescence requirement.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

/-- Almost everywhere measurable uniformization of a Borel relation with a
nonempty standard Borel witness space. -/
theorem exists_aemeasurable_fixed_witness
    (P : Measure Config) [IsProbabilityMeasure P]
    {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (E : Set (Config × Y)) (hE : MeasurableSet E) :
    NullMeasurableSet {ω | ∃ y : Y, (ω, y) ∈ E} P ∧
      ∃ f : Config → Y, AEMeasurable f P ∧
        ∀ᵐ ω ∂P, (∃ y : Y, (ω, y) ∈ E) → (ω, f ω) ∈ E := by
  classical
  let := upgradeStandardBorel Y
  have hA : AnalyticSet E := hE.analyticSet
  rw [AnalyticSet] at hA
  rcases hA with hEmpty | ⟨F, hF, hFE⟩
  · subst E
    have hproj : {ω : Config | ∃ y : Y, (ω, y) ∈ (∅ : Set (Config × Y))} = ∅ := by
      ext ω
      simp only [mem_empty_iff_false, exists_const, mem_ofPred_eq]
    refine ⟨hproj ▸ MeasurableSet.empty.nullMeasurableSet,
      fun _ => Classical.choice (inferInstance : Nonempty Y),
      measurable_const.aemeasurable, ?_⟩
    exact Filter.Eventually.of_forall (fun _ ⟨_, h⟩ => False.elim h)
  · let F₀ : (ℕ → ℕ) → Config := fun b => (F b).1
    obtain ⟨hproj, g, hg, hginv⟩ := FixedWitness.exists_measurable_ae_inverse P F₀
      (continuous_fst.comp hF)
    have hproj_eq : {ω | ∃ y : Y, (ω, y) ∈ E} = range F₀ := by
      rw [← hFE]
      ext ω
      constructor
      · rintro ⟨y, b, hb⟩
        exact ⟨b, congrArg Prod.fst hb⟩
      · rintro ⟨b, hb⟩
        exact ⟨(F b).2, b, Prod.ext hb rfl⟩
    refine ⟨hproj_eq ▸ hproj, fun ω => (F (g ω)).2,
      ((continuous_snd.comp hF).measurable.comp hg).aemeasurable, ?_⟩
    filter_upwards [hginv] with ω hω hex
    have hfirst : (F (g ω)).1 = ω := hω (hproj_eq ▸ hex)
    have hmem : F (g ω) ∈ E := hFE ▸ mem_range_self (g ω)
    have hpair : F (g ω) = (ω, (F (g ω)).2) := Prod.ext hfirst rfl
    exact hpair ▸ hmem

end AhlbergHoffman.A2.PartA
