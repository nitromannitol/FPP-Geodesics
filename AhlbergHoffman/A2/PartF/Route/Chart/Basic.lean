/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Chart
public import AhlbergHoffman.A2.PartD.Route.InvariantEvents
public import AhlbergHoffman.Bigeo.Part2.Obligations.Final
public import AhlbergHoffman.Bigeo.Part1.Obligations.Prelim
public import AhlbergHoffman.R418.Rayb.Cocycle

/-!
# Basic chart constructions

Proves that a bigeodesic exists with probability one as soon as it exists with positive probability, by translation
invariance and the full-group zero-one law, and the existence of canonical families and their common Busemann functions
by choice.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace ChartAux

theorem bigeodesicEvent_shift (z : ℤ × ℤ) (ω : Config) :
    latticeShift z ω ∈ Bigeo.bigeodesicEvent ↔ ω ∈ Bigeo.bigeodesicEvent := by
  have hshift : latticeShift z ω = R418.envAct z ω := by
    rw [R418.envAct, latticeShift_eq_shift]
  rw [hshift]
  constructor
  · rintro ⟨g, hinj, hg⟩
    exact ⟨fun n => g n + z, fun i j hij => hinj (add_right_cancel hij),
      (Bigeo.Part1.isBigeodesic_envAct_iff ω z g).1 hg⟩
  · rintro ⟨g, hinj, hg⟩
    refine ⟨fun n => g n - z, fun i j hij => hinj (by simpa only [sub_add_cancel] using congrArg (fun x => x + z) hij), ?_⟩
    apply (Bigeo.Part1.isBigeodesic_envAct_iff ω z _).2
    simpa only [sub_add_cancel] using hg

end ChartAux

theorem Route.F200 : Stmt.F200 := by
  intro P _ hP hpos
  have hm := Bigeo.Part2.measurableSet_bigeodesicEvent
  have hi : ∀ z : ℤ × ℤ, latticeShift z ⁻¹' Bigeo.bigeodesicEvent =ᵐ[P]
      Bigeo.bigeodesicEvent := by
    intro z
    exact Filter.Eventually.of_forall fun ω => propext (ChartAux.bigeodesicEvent_shift z ω)
  rcases PartD.measure_eq_zero_or_one_of_nullMeasurableSet hP.ergodic hm.nullMeasurableSet hi
    with hzero | hone
  · exact False.elim ((ne_of_gt hpos) hzero)
  · exact ((prob_compl_eq_zero_iff hm).mpr hone : P Bigeo.bigeodesicEventᶜ = 0)

theorem Route.F202 : Stmt.F202 := by
  classical
  intro P _ _
  have hex (r : Slope) : ∃ G : Config → Vertex → ℕ → Vertex,
      r ∈ slopeSet P → IsCanonicalFamily P G r := by
    by_cases hr : r ∈ slopeSet P
    · obtain ⟨G, hG⟩ := hr
      exact ⟨G, fun _ => hG⟩
    · exact ⟨fun _ _ _ => 0, fun h => False.elim (hr h)⟩
  choose G hG using hex
  let B : Slope → Config → Vertex → Vertex → ℝ := fun r ω =>
    Classical.epsilon fun b => IsBusemann ω (G r ω 0) b
  refine ⟨⟨G, B⟩, ?_⟩
  intro r hr
  have hcan := hG r hr
  refine ⟨hcan, ?_⟩
  filter_upwards [hcan.1.2.1, hcan.1.2.2.2] with ω hrays hcoal
  have hB : IsBusemann ω (G r ω 0) (B r ω) :=
    Classical.epsilon_spec (R418.exists_isBusemann ω (hrays 0).2)
  intro x
  exact R418.IsBusemann.of_coalesce hB (hcoal 0 x)

end AhlbergHoffman.A2.PartF
