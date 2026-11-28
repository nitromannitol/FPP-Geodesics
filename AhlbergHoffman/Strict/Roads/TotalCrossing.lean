/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.CrossingLength

/-! # A total measurable crossing for the saving interface

The saving interface requires a valid crossing at
every input. An almost surely valid measurable selector is modified only
on its null exceptional set, using a fixed valid crossing obtained from
that same probability-one set. Both branches are fully proved crossings.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace AhlbergHoffman.Strict.Roads

local instance totalCrossingCountableSIPath : Countable SIPath := countable_siPath
local instance totalCrossingMeasurableSIPath : MeasurableSpace SIPath := ⊤

theorem exists_selected_crossing_ae_eq {V : Type*} [MeasurableSpace V]
    (M : Measure (Config × V)) [IsProbabilityMeasure M] (E : Finset Edge) (m : ℕ)
    (ρ₀ : Config × V → SIPath) (hρ₀ : Measurable ρ₀)
    (hvalid : ∀ᵐ o ∂M, (ρ₀ o).walk.IsPath ∧ m ≤ (ρ₀ o).walk.length ∧
      ∀ d ∈ (ρ₀ o).walk.darts, (⟨d.edge, d.edge_mem⟩ : Edge) ∈ E) :
    ∃ ρ : Config × V → SIPath, si_selected_crossing E m ρ ∧ ρ =ᵐ[M] ρ₀ := by
  classical
  let valid (p : SIPath) := p.walk.IsPath ∧ m ≤ p.walk.length ∧
    ∀ d ∈ p.walk.darts, (⟨d.edge, d.edge_mem⟩ : Edge) ∈ E
  have hvalid' : ∀ᵐ o ∂M, valid (ρ₀ o) := hvalid
  obtain ⟨o₀, ho₀⟩ := hvalid'.exists
  let ρ (o : Config × V) := if valid (ρ₀ o) then ρ₀ o else ρ₀ o₀
  have hG : MeasurableSet {o | valid (ρ₀ o)} :=
    hρ₀ (show MeasurableSet {p : SIPath | valid p} from MeasurableSet.of_discrete)
  have hρ : Measurable ρ := hρ₀.ite hG measurable_const
  refine ⟨ρ, ⟨fun p => hρ (measurableSet_singleton _), ?_⟩, ?_⟩
  · intro o
    change valid (ρ o)
    dsimp only [ρ]
    split_ifs with ho
    · exact ho
    · exact ho₀
  · filter_upwards [hvalid'] with o ho
    exact ite_eq_left ho

end AhlbergHoffman.Strict.Roads
