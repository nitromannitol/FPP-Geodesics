/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.WalkCost
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Prescribed.Core.DeletedDistance
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Events
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.R418.Metric.PathEdges

/-!
# Measurability helpers for the level events

Helpers for `measurableSet_level` (Part III, Section 2): the deleted passage
time is a measurable function of the configuration (an infimum over countably many walks), a
cofinal event along a countably based filter is a countable intersection of countable unions, and
the geodesic-extension conditions are countable Boolean combinations of Borel events.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- A cofinal event along a countably based filter of terminals is measurable as soon as every
event at a single terminal is measurable. -/
theorem levelMeas_frequently {F : Filter (ℤ × ℤ)} {T : ℕ → Set (ℤ × ℤ)}
    (hT : F.HasBasis (fun _ : ℕ => True) T) {Q : Config → ℤ × ℤ → Prop}
    (hQ : ∀ z, MeasurableSet {ω : Config | Q ω z}) :
    MeasurableSet {ω : Config | ∃ᶠ z in F, Q ω z} := by
  have h : {ω : Config | ∃ᶠ z in F, Q ω z} = ⋂ j : ℕ, ⋃ z ∈ T j, {ω : Config | Q ω z} := by
    ext ω
    simp only [mem_ofPred_eq, hT.frequently_iff, mem_iInter, mem_iUnion, true_implies,
      exists_prop]
  rw [h]
  exact MeasurableSet.iInter fun j =>
    MeasurableSet.biUnion (Set.to_countable _) fun z _ => hQ z

/-- The deleted passage time is a measurable function of the configuration: it is an infimum over
the countably many walks from `v` to `z`. -/
theorem levelMeas_measurable_deletedPassageTime (E : Set (Sym2 (ℤ × ℤ))) (v z : ℤ × ℤ) :
    Measurable fun ω : Config => deletedPassageTime ω E v z := by
  unfold deletedPassageTime
  refine Measurable.iInf fun p => Measurable.iInf_Prop _ ?_
  exact measurable_coe_nnreal_ennreal.comp (Shape.measurable_walkCost p)

/-- The level inequality at a single terminal is a Borel event. -/
theorem levelMeas_measurableSet_deleted_le (δ : ℝ) (h : ℤ) (E : Set (Sym2 (ℤ × ℤ)))
    (a v z : ℤ × ℤ) :
    MeasurableSet {ω : Config |
      ENNReal.ofReal ((passageTime ω a z : ℝ) + (h : ℝ) * δ) ≤ deletedPassageTime ω E v z} :=
  measurableSet_le
    (ENNReal.measurable_ofReal.comp ((Shape.measurable_passageTime_real a z).add_const _))
    (levelMeas_measurable_deletedPassageTime E v z)

/-- Existence of geodesics through a finite list of starting points, with static side conditions,
is a Borel event at a single terminal. -/
theorem levelMeas_measurableSet_forall_geodesic {ι : Type*} (L : List ι) (s : ι → ℤ × ℤ)
    (z : ℤ × ℤ) (R : ∀ i : ι, grid.Walk (s i) z → Prop) :
    MeasurableSet {ω : Config | ∀ i ∈ L, ∃ p : grid.Walk (s i) z, IsGeodesic ω p ∧ R i p} := by
  have h : {ω : Config | ∀ i ∈ L, ∃ p : grid.Walk (s i) z, IsGeodesic ω p ∧ R i p} =
      ⋂ i ∈ L, ⋃ p : grid.Walk (s i) z,
        ({ω : Config | IsGeodesic ω p} ∩ {_ω : Config | R i p}) := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff]
  rw [h]
  refine MeasurableSet.biInter (L.finite_toSet.countable) fun i _ => ?_
  exact MeasurableSet.iUnion fun p =>
    (PartB.Transfer.measurableSet_isGeodesic measurable_id p).inter
      (PartB.Transfer.measurableSet_const_pred _)

end AhlbergHoffman.A2.Prescribed
