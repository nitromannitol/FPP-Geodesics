/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Input
public import AhlbergHoffman.A2.PartC.BracketAux.Shift
public import AhlbergHoffman.A2.Shape.Basic

/-!
# The translated heavy event

Deterministic transfer for `tendsto_measure_translated_heavy` (Part III, Section 4.4): the
preimage of the origin event `heavyEvent t γ n` under the lattice shift `θ_c` is the heavy event
centred at `c`, in the form used by the translated (vii)(b) statement.

* `translatedHeavy_countP_darts`: heavy darts correspond along `walkEquivOfIso (shiftIso c)`;
* `translatedHeavy_preimage_subset`: `θ_c ⁻¹' heavyEvent ⊆` the event centred at `c`;
* `translatedHeavy_measure_preimage`: its probability is that of `heavyEvent`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- Heavy darts of a walk correspond, along the shift isomorphism, to the heavy darts of the
shifted walk for the shifted configuration. -/
theorem translatedHeavy_countP_darts (ω : Config) (t : ℝ) (c : ℤ × ℤ) {x y : ℤ × ℤ}
    (q : grid.Walk x y) :
    ((Bridge.walkEquivOfIso (Bridge.shiftIso c) x y q).darts.countP
      fun d => t < (ω ⟨d.edge, d.edge_mem⟩ : ℝ)) =
    q.darts.countP fun d => t < (latticeShift c ω ⟨d.edge, d.edge_mem⟩ : ℝ) := by
  rw [Bridge.walkEquivOfIso_apply, SimpleGraph.Walk.darts_map, List.countP_map]
  rfl

/-- The preimage of the origin heavy event under `θ_c` lies in the heavy event centred at `c`. -/
theorem translatedHeavy_preimage_subset (t γ : ℝ) (c : ℤ × ℤ) (n : ℕ) :
    latticeShift c ⁻¹' PartB.Transfer.heavyEvent t γ n ⊆
      {ω : Config | ∀ x y : ℤ × ℤ,
        max |(x - c).1| |(x - c).2| = (n : ℤ) →
        max |(y - c).1| |(y - c).2| = 2 * (n : ℤ) →
        ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p →
          γ * p.length < (p.darts.countP fun d => t < (ω ⟨d.edge, d.edge_mem⟩ : ℝ) : ℕ)} := by
  intro ω hω x y hx hy p hp hgeo
  obtain ⟨x', rfl⟩ : ∃ x', x = x' + c := ⟨x - c, by simp⟩
  obtain ⟨y', rfl⟩ : ∃ y', y = y' + c := ⟨y - c, by simp⟩
  obtain ⟨q, rfl⟩ := (Bridge.walkEquivOfIso (Bridge.shiftIso c) x' y').surjective p
  simp only [add_sub_cancel_right] at hx hy
  have hq := hω x' y' hx hy q ((Bridge.isPath_walkEquivOfIso _ q).1 hp)
    ((PartC.isGeodesic_latticeShift_iff c ω q).2 hgeo)
  rw [← Bridge.length_walkEquivOfIso (Bridge.shiftIso c) q,
    ← translatedHeavy_countP_darts ω t c q] at hq
  exact hq

/-- Under translation invariance the translated heavy event has the probability of the origin
heavy event. -/
theorem translatedHeavy_measure_preimage {P : Measure Config} (hinv : IsTranslationInvariant P)
    (t γ : ℝ) (c : ℤ × ℤ) (n : ℕ) :
    P (latticeShift c ⁻¹' PartB.Transfer.heavyEvent t γ n) =
      P (PartB.Transfer.heavyEvent t γ n) :=
  (hinv c).measure_preimage (PartB.Transfer.measurableSet_heavyEvent t γ n).nullMeasurableSet

end AhlbergHoffman.A2.Prescribed
