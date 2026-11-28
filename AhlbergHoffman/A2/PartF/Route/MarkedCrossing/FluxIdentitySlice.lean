/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.FluxIdentitySupport
public import AhlbergHoffman.A2.PartB.CornerFlux.Current
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Fixed-environment representations of the cell current

Helpers for the marked flux identity. Represent each outgoing edge by a Borel
time-level domain and verify the finite signed pairing identity.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedCrossingAux

/-- The time-level domain of one outgoing crossing at a fixed environment. -/
def sliceOutgoing (L : Config → ℝ) (B : Config → ℝ → Cocycle) (ω : Config) (i : Fin 4) : Set (ℝ × ℝ) :=
  Prod.mk ω ⁻¹' OutSet L B i

/-- Insert the fixed environment in a time-level crossing. -/
def sliceOutgoingState {L : Config → ℝ} {B : Config → ℝ → Cocycle} {ω : Config} {i : Fin 4}
    (p : sliceOutgoing L B ω i) : CrossingState L B :=
  stateOf i ⟨(ω, p.1), p.2⟩

theorem measurable_sliceOutgoingState (L : Config → ℝ) (B : Config → ℝ → Cocycle) (ω : Config) (i : Fin 4) :
    Measurable (sliceOutgoingState (L := L) (B := B) (ω := ω) (i := i)) := by
  apply measurable_comap_iff.mpr
  exact measurable_const.prodMk
    ((measurable_subtype_coe.fst).prodMk
      ((measurable_subtype_coe.snd).prodMk (measurable_const.prodMk measurable_const)))

/-- The fixed-environment parametrization is a measurable embedding. -/
theorem measurableEmbedding_sliceOutgoingState (L : Config → ℝ) (B : Config → ℝ → Cocycle)
    (ω : Config) (i : Fin 4) :
    MeasurableEmbedding (sliceOutgoingState (L := L) (B := B) (ω := ω) (i := i)) := by
  refine ⟨?_, measurable_sliceOutgoingState L B ω i, ?_⟩
  · intro p q hpq
    exact Subtype.ext (congrArg (fun ξ : CrossingState L B => (ξ.t, ξ.s)) hpq)
  · intro A hA
    change ∃ E, MeasurableSet E ∧ Subtype.val ⁻¹' E = A at hA
    obtain ⟨E, hE, rfl⟩ := hA
    have he : sliceOutgoingState '' (Subtype.val ⁻¹' E : Set (sliceOutgoing L B ω i)) =
        {ξ : CrossingState L B | ξ.ω = ω ∧ ξ.q = 0 ∧ ξ.i = i ∧ (ξ.t, ξ.s) ∈ E} := by
      ext ξ
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨rfl, rfl, rfl, hp⟩
      · rintro ⟨hω, hq, hi, ht⟩
        have hp : (ξ.t, ξ.s) ∈ sliceOutgoing L B ω i := by
          change (ω, ξ.t, ξ.s) ∈ OutSet L B i
          rw [← hω]
          refine ⟨ξ.time_window, fun x hx => ξ.regular ⟨x, hx⟩, ?_⟩
          simpa only [hq, hi] using ξ.outgoing
        refine ⟨⟨(ξ.t, ξ.s), hp⟩, ht, ?_⟩
        exact CrossingState.ext hω.symm rfl rfl hq.symm hi.symm
    rw [he]
    have hc := CrossingState.coord_measurable (L := L) (B := B)
    exact (measurableSet_eq_fun hc.fst measurable_const).inter
      ((measurableSet_eq_fun hc.snd.snd.snd.fst measurable_const).inter
        ((measurableSet_eq_fun hc.snd.snd.snd.snd measurable_const).inter
          (hE.preimage (hc.snd.fst.prodMk hc.snd.snd.fst))))

/-- A Borel coordinate representation of the cell current at an arbitrary fixed environment. -/
theorem currentMeasure_dirac_eq_slices (L : Config → ℝ) (B : Config → ℝ → Cocycle) (ω : Config) :
    currentMeasure (Measure.dirac ω) L B =
      ∑ i : Fin 4, (((volume : Measure ℝ).prod volume).comap
        (Subtype.val : sliceOutgoing L B ω i → ℝ × ℝ)).map sliceOutgoingState := by
  ext A hA
  rw [currentMeasure_dirac_apply L B ω hA, Measure.coe_finsetSum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have hS : MeasurableSet (sliceOutgoing L B ω i) := measurable_outSet_section L B ω i
  rw [Measure.map_apply (measurable_sliceOutgoingState L B ω i) hA,
    (MeasurableEmbedding.subtype_coe hS).comap_apply,
    levelMeasure_dirac_apply,
    Measure.restrict_apply' (measurableSet_Ioo.prod MeasurableSet.univ)]
  congr 1
  ext p
  constructor
  · rintro ⟨hp, _⟩
    obtain ⟨hout, hstate⟩ := mem_pull.mp hp
    exact ⟨⟨p, hout⟩, hstate, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨mem_pull.mpr ⟨q.2, hq⟩, q.2.1, mem_univ _⟩

/-- The vertical step in lattice coordinates. -/
def verticalStep (i : Fin 4) : ℤ := (step i).2

/-- Local pairing exchanges outgoing and incoming edges. -/
theorem sum_vertical_pairing (h : Fin 4 → Bool) :
    (∑ i : Fin 4, if h i = true ∧ h (i + 1) = false then
      verticalStep i - verticalStep (partner h i) else 0) =
    ∑ i : Fin 4, ((if h i = true ∧ h (i + 1) = false then verticalStep i else 0) -
      (if h i = false ∧ h (i + 1) = true then verticalStep i else 0)) := by
  revert h
  decide

end MarkedCrossingAux
end AhlbergHoffman.A2.PartF
