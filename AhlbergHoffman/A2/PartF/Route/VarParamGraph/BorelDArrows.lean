/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamGraph.BorelDCommon
public import AhlbergHoffman.A2.PartE.Core.TightGraph
public import AhlbergHoffman.A2.PartE.Route.T2GraphTraj

/-!
# The first-neighbour rule and unit steps

Elementary facts about the index of a unit step and about `IsFirstNeighbour` used to define
and to measure the arrow field of the graphs `𝒢_{ρ,u}`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace VarParamGraphAux

theorem unitStep_injective : Function.Injective PartE.unitStep := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [PartE.unitStep, Prod.ext_iff]

open scoped Classical in
/-- The index of the unit step from `x` to `y` (`0` when `y` is not a neighbour). -/
noncomputable def stepIndex (x y : Vertex) : Fin 4 :=
  if h : ∃ i : Fin 4, y = x + PartE.unitStep i then Classical.choose h else 0

theorem stepIndex_eq {x y : Vertex} {i : Fin 4} (h : y = x + PartE.unitStep i) :
    stepIndex x y = i := by
  classical
  have hex : ∃ i : Fin 4, y = x + PartE.unitStep i := ⟨i, h⟩
  unfold stepIndex
  simp only [hex, dite_true]
  have hs := Classical.choose_spec hex
  exact unitStep_injective (add_left_cancel (hs.symm.trans h))

theorem add_unitStep_stepIndex {x y : Vertex} (h : ∃ i : Fin 4, y = x + PartE.unitStep i) :
    x + PartE.unitStep (stepIndex x y) = y := by
  obtain ⟨i, hi⟩ := h
  rw [stepIndex_eq hi]
  exact hi.symm

theorem eq_stepIndex_of_add_unitStep {x y : Vertex} {i : Fin 4}
    (h : x + PartE.unitStep i = y) : i = stepIndex x y :=
  (stepIndex_eq h.symm).symm

theorem measurable_stepIndex (x : Vertex) : Measurable (stepIndex x) :=
  measurable_of_countable _

/-- The first step of a ray from `x` is a unit step. -/
theorem exists_unitStep_of_mem_rays {ω : Config} {γ : Ray} (hγ : γ ∈ rays ω (γ 0)) :
    ∃ i : Fin 4, γ 1 = γ 0 + PartE.unitStep i := by
  obtain ⟨ha, -⟩ := hγ.2
  exact PartE.t2Graph_exists_unitStep (ha 0)

theorem firstNeighbour_le {S : Set Ray} {x : Vertex} {i : Fin 4}
    (h : ∃ γ ∈ S, γ 1 = x + PartE.unitStep i) : PartE.firstNeighbour S x ≤ i := by
  classical
  have hex : ∃ j : Fin 4, ∃ γ ∈ S, γ 1 = x + PartE.unitStep j := ⟨i, h⟩
  unfold PartE.firstNeighbour
  simp only [hex, dite_true]
  exact Finset.min'_le _ _ (by simpa using h)

/-- The first neighbour of a set of rays with a unit first step is a first neighbour. -/
theorem isFirstNeighbour_firstNeighbour {S : Set Ray} {x : Vertex}
    (h : ∃ γ ∈ S, ∃ i : Fin 4, γ 1 = x + PartE.unitStep i) :
    IsFirstNeighbour S x (PartE.firstNeighbour S x) := by
  refine ⟨PartE.exists_mem_firstNeighbour h, fun j hj hex => ?_⟩
  exact absurd (firstNeighbour_le hex) (not_le.mpr hj)

/-- `IsFirstNeighbour` determines the index. -/
theorem eq_firstNeighbour_of_isFirstNeighbour {S : Set Ray} {x : Vertex} {i : Fin 4}
    (h : IsFirstNeighbour S x i) : i = PartE.firstNeighbour S x := by
  obtain ⟨hex, hmin⟩ := h
  obtain ⟨γ, hγ, i₀, hi₀⟩ : ∃ γ ∈ S, ∃ i : Fin 4, γ 1 = x + PartE.unitStep i := by
    obtain ⟨γ, hγ, hγi⟩ := hex
    exact ⟨γ, hγ, i, hγi⟩
  have h1 := isFirstNeighbour_firstNeighbour (S := S) (x := x) ⟨γ, hγ, i₀, hi₀⟩
  have hle : PartE.firstNeighbour S x ≤ i := firstNeighbour_le hex
  by_contra hne
  have hlt : PartE.firstNeighbour S x < i := lt_of_le_of_ne hle (Ne.symm hne)
  exact hmin _ hlt h1.1

end VarParamGraphAux

end AhlbergHoffman.A2.PartF
