/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSplits.ChainVertical
import Mathlib.Tactic

/-! # The primary pieces stay in their slots

On the cut event and the tracking events of the primary baseline and walls, with `s` the
slope and `r = s/1000`:
* the cut clock lies within `8r` of `j` and the baseline tracks within `r`, so the cut vertex has
  network coordinates `|x₀ − j| ≤ 9r` and `|x₁| ≤ r`: it is in the slot region of `j`;
* the selected primary walk is the forward baseline portion between the cuts `j` and `j + 1`, or
  the crossing candidate (the selected link with its forward wall arms), and both stay in the
  slot edges of `j` (`PilotPrimary.baseline_slot_edges`, `PilotSplits.crossing_slotEdges_of`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSlots

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure.Improvement AhlbergHoffman.Strict.R415.Deterministic.Slots

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- On the cut and tracking events, every cut vertex is in its slot region and every selected
primary walk uses only its slot's edges. -/
theorem slotsGood_of (I : Run P p S) (o : Fin 2) (ω : I.Ω)
    (hR : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
        walkPoint (baselineRoad I o ω) u - (baselineRoad I o ω).1.2 u •
          Roads.directionA (Recipes.Primary.geometry I o))‖ ≤ Recipes.Primary.slope I / 1000)
    (hW : ∀ (j : ℤ) (u : ℝ), ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
      walkPoint (primaryWall I o j ω) u -
        ((j : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
          wallHeight I (primaryKey o) j ω • Roads.directionB (Recipes.Primary.geometry I o) +
          (primaryWall I o j ω).1.2 u • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000)
    (hcut : ∀ i, CutHit I o i ω) (j : ℤ) :
    Closure.Output.cutVertex I o j ω ∈ Recipes.Output.slotRegion I o j ∧
      ∀ d ∈ (Closure.Output.selectedPrimary hPF hp hMoment hμ I o j ω).darts,
        (⟨d.edge, d.edge_mem⟩ : Edge) ∈ Recipes.Output.slotEdges I o j := by
  have D : PrimaryMeetings (baselineRoad I o ω) (Closure.Output.walls I o ω)
      (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)
      (Closure.Output.offsets I o ω) := ⟨hcut⟩
  constructor
  · rw [show Closure.Output.cutVertex I o j ω = D.vertex j from (D.totalPrimaryVertex_eq j).2]
    have hb0 : (j : ℝ) - 8 * (Recipes.Primary.slope I / 1000) ≤
        (baselineRoad I o ω).1.2 ((D.pair j).1 : ℝ) := (D.baseline_cut_bounds j).1
    have hb1 : (baselineRoad I o ω).1.2 ((D.pair j).1 : ℝ) ≤
        (j : ℝ) + 8 * (Recipes.Primary.slope I / 1000) := (D.baseline_cut_bounds j).2
    exact primary_cut_mem_slotVertexRegion (Recipes.Primary.geometry I o) (baselineRoad I o ω)
      (I.n : ℝ) (Recipes.Primary.slope I / 1000) j (D.pair j).1 (hR _)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
  · have hEb := PilotPrimary.baseline_slot_edges I o ω j D hR
    have hEc : ∀ d ∈ (Closure.Output.crossingPiece hPF hp hMoment hμ I o j ω).darts,
        (⟨d.edge, d.edge_mem⟩ : Edge) ∈ Recipes.Output.slotEdges I o j := by
      unfold Closure.Output.crossingPiece
      rcases hroute : Closure.Output.primaryRoute hPF hp hMoment hμ I o j ω with _ | ⟨⟨a, b⟩, q⟩
      · exact fun d hd => (hEb d hd).1
      · unfold Closure.Output.primaryRoute Closure.Output.selectedLink at hroute
        obtain ⟨κ, -, hκ⟩ := Option.bind_eq_some_iff.mp hroute
        split_ifs at hκ with hel
        obtain ⟨hab, rfl⟩ := Prod.mk.inj (Option.some.inj hκ)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
        obtain ⟨c, -, hca, hcb, hseg⟩ := hel.choose_spec
        exact PilotSplits.crossing_slotEdges_of I o ω hW hcut j _ _ hel.choose c hca hcb hseg
    exact selectPrimary_edges _ _ _ _ _ (fun d hd => (hEb d hd).1) hEc

/-- **The primary pieces stay in their slots**, on the cut and tracking events. -/
theorem ae_slotsGood_of (I : Run P p S) (hI : Closure.Improvement.Side I) (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ j : ℤ,
      Closure.Output.cutVertex I o j ω ∈ Recipes.Output.slotRegion I o j ∧
        ∀ d ∈ (Closure.Output.selectedPrimary hPF hp hMoment hμ I o j ω).darts,
          (⟨d.edge, d.edge_mem⟩ : Edge) ∈ Recipes.Output.slotEdges I o j := by
  filter_upwards [PilotPrimary.ae_cutHit I hPF hI o, PilotPrimary.ae_baseline_tracking I hPF o,
    PilotPrimary.ae_primaryWall_tracking I hPF hI o] with ω hcut hR hW j
  exact slotsGood_of hPF hp hMoment hμ I o ω hR hW hcut j

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSlots
