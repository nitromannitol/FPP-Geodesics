/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.SigmaVarConstructionCurrent

/-! # Coordinate formula for the marked current -/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour
namespace MarkedCrossingAux

/-- The coordinate domain of one outgoing reference occurrence. -/
def outgoingCoordinateSet (W : Set (Config × Slope × ℝ))
    (f : Config × Slope × ℝ → Vertex → ℝ)
    (A : Set (Config × Slope × ℝ × ℝ × Vertex × Fin 4)) (i : Fin 4) :
    Set ((Config × Slope) × (ℝ × ℝ)) :=
  {p | (p.1.1, p.1.2, p.2.1) ∈ W ∧
    (∀ x, f (p.1.1, p.1.2, p.2.1) x ≠ p.2.2) ∧
    IsOutgoing (f (p.1.1, p.1.2, p.2.1)) p.2.2 0 i ∧
    (p.1.1, p.1.2, p.2.1, p.2.2, 0, i) ∈ A}

/-- The outgoing coordinate domain is Borel for Borel profiles and window. -/
theorem measurableSet_outgoingCoordinateSet {W : Set (Config × Slope × ℝ)}
    {f : Config × Slope × ℝ → Vertex → ℝ}
    {A : Set (Config × Slope × ℝ × ℝ × Vertex × Fin 4)}
    (hW : MeasurableSet W) (hf : ∀ x, Measurable (fun q => f q x)) (hA : MeasurableSet A)
    (i : Fin 4) : MeasurableSet (outgoingCoordinateSet W f A i) := by
  have hb : Measurable (fun p : (Config × Slope) × (ℝ × ℝ) => (p.1.1, p.1.2, p.2.1)) := by fun_prop
  have hc : Measurable (fun p : (Config × Slope) × (ℝ × ℝ) =>
      (p.1.1, p.1.2, p.2.1, p.2.2, (0 : Vertex), i)) := by fun_prop
  have hp x := (hf x).comp hb
  have hs : Measurable (fun p : (Config × Slope) × (ℝ × ℝ) => p.2.2) := measurable_snd.snd
  unfold outgoingCoordinateSet IsOutgoing
  simp only [ofPred_and, ofPred_forall]
  exact (hW.preimage hb).inter
    ((MeasurableSet.iInter fun x => (measurableSet_eq_fun (hp x) hs).compl).inter
      (((measurableSet_lt hs (hp _)).inter (measurableSet_lt (hp _) hs)).inter (hA.preimage hc)))

/-- The coordinate domain computes the fixed-environment slice current. -/
theorem marked_slice_coordinate_apply (D : MarkedVarData) (ω : Config) (ρ : Slope)
    {W : Set (Config × Slope × ℝ)} {f : Config × Slope × ℝ → Vertex → ℝ}
    (hw : ∀ t, (ω, ρ, t) ∈ W ↔ t ∈ Ioo 0 (D.L ω ρ))
    (hf : ∀ t ∈ Ioo 0 (D.L ω ρ), ∀ x, f (ω, ρ, t) x = Profile (D.bAt ρ) ω t x)
    {A : Set (Config × Slope × ℝ × ℝ × Vertex × Fin 4)} (hA : MeasurableSet A) :
    ((currentMeasure (Measure.dirac ω) (D.lAt ρ) (D.bAt ρ)).map (MarkedState.mk (D := D) ρ))
      (MarkedState.coord ⁻¹' A) =
      ∑ i : Fin 4, (volume.prod volume) (Prod.mk (ω, ρ) ⁻¹' outgoingCoordinateSet W f A i) := by
  rw [Measure.map_apply (measurable_marked_mk D ρ) ((measurable_marked_coord D) hA),
    currentMeasure_dirac_apply _ _ _
      ((measurable_marked_mk D ρ) ((measurable_marked_coord D) hA))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [levelMeasure_dirac_apply, Measure.restrict_apply' (measurableSet_Ioo.prod MeasurableSet.univ)]
  congr 1
  ext p
  constructor
  · rintro ⟨hp, ht⟩
    obtain ⟨hout, ha⟩ := mem_pull.mp hp
    have ht' : p.1 ∈ Ioo 0 (D.L ω ρ) := ht.1
    have heq : f (ω, ρ, p.1) = Profile (D.bAt ρ) ω p.1 := funext (hf _ ht')
    change (ω, ρ, p.1) ∈ W ∧ _
    rw [heq]
    exact ⟨(hw p.1).mpr ht', hout.2.1, hout.2.2, ha⟩
  · intro hp
    have ht : p.1 ∈ Ioo 0 (D.L ω ρ) := (hw p.1).mp hp.1
    have heq : f (ω, ρ, p.1) = Profile (D.bAt ρ) ω p.1 := funext (hf _ ht)
    change (ω, ρ, p.1) ∈ W ∧ _ at hp
    rw [heq] at hp
    refine ⟨mem_pull.mpr ⟨⟨ht, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩, ht, mem_univ _⟩

end MarkedCrossingAux
end AhlbergHoffman.A2.PartF
