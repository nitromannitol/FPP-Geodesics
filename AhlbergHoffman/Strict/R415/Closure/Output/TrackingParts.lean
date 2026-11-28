/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Output.PieceIdentities
public import AhlbergHoffman.Strict.R415.Closure.Output.PiecesOffset
public import AhlbergHoffman.Strict.R415.Closure.Output.LocalCarrier
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Replacement
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Recipes.Output.CarrierTracking
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSplits.ChainStart
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSplits.ChainVertical
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSplits.ChainDrawdown

/-! # A split of `ae_tracking`

`tracking_of_blockClocks` (`CarrierTracking.lean`) takes the geometry of the chain of the `carrier`
as a hypothesis. For the aligned `carrier` this geometry is the whole content of `ae_tracking`:

* block starts (`ae_chain_start`): every block starts at a bounded primary vertex. On the baseline
  tracking event this is the cut vertex, at horizontal coordinate `boundary ± 9r`.
* vertical (`ae_chain_vertical`): every chain vertex lies at network height `|B| ≤ 13s + O(r)`.
  This covers the primary walks (`≤ 3s`, as in `ae_primaryCost`), the transition routes
  (`[−3s, 13s]`: baseline and spare portions, 62 links in their bands, wall arms between the rows)
  and the spare portions (`10s ± r`).
* drawdown (`ae_chain_drawdown`): inside every block, the running maximum of the horizontal
  coordinate exceeds the current value by at most `s/20 + O(r)` per link, and by `O(r)` on the road
  portions and wall arms. This is an all-pairs bound across the concatenated pieces of `blockPath` /
  `replacementVertex`, so the pieces must be ordered by their column ranges.

`ae_tracking` follows from these with `CTr = 15`: `max (E + d) (V + s (E + d)) ≤ 15 s` for
`E = s/100`, `d = s/4`, `V = 14 s`. This is proved below (`ae_tracking_of_parts`). The vertical and
drawdown parts reuse the box lemmas of `ae_primaryCost` (`PrimaryCost.lean`), the route structure
of `ae_routes` (`TransitionRoutes.lean`) and the tracking of every world's walls (`Tracking.lean`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Output.TrackingParts

open Integrator Recipes Closure.Output

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **Tracking from the chain geometry** (deterministic, `alignedOutput_tracking_of_geometry`): the
aligned output tracks its line within `max (E + d) (V + s (E + d))` once its chain has block starts
within `E` of their levels, drawdown at most `d` in every block, and every vertex within `V` of the
line of slope `s` (a version of `tracking_of_blockClocks`). -/
theorem alignedOutput_tracking_of_geometry (S : Schedule μ) (I : Run P p S) (R : ℕ)
    (hR : 64 ≤ R) (M : ℝ) (o : Fin 2) (ω : I.Ω) {E d V : ℝ} (hE1 : 2 * E < 1) (hd : 0 ≤ d)
    (hstart : ∀ k, |Recipes.Output.horizontal I o (chain hPF hp hMoment hμ R hR I M o ω)
        ((chain hPF hp hMoment hμ R hR I M o ω).starts k) -
      ((partition hPF hp hMoment hμ R I M o ω).boundary k : ℝ)| ≤ E)
    (hdraw : ∀ k, ∀ v ∈ Icc ((chain hPF hp hMoment hμ R hR I M o ω).starts k)
        ((chain hPF hp hMoment hμ R hR I M o ω).starts (k + 1)),
      Deterministic.Replacement.pieceMaximum
          (Recipes.Output.horizontal I o (chain hPF hp hMoment hμ R hR I M o ω))
          ((chain hPF hp hMoment hμ R hR I M o ω).starts k) v -
        Recipes.Output.horizontal I o (chain hPF hp hMoment hμ R hR I M o ω) v ≤ d)
    (hvert : ∀ j, |(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
          toPlane ((chain hPF hp hMoment hμ R hR I M o ω).vertex j)) 1 -
        Recipes.Primary.slope I * (Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
          toPlane ((chain hPF hp hMoment hμ R hR I M o ω).vertex j)) 0| ≤ V)
    (u : ℝ) :
    ‖I.plan.g.frame ((1 / (I.n : ℝ)) • walkPoint (alignedOutput hPF hp hMoment hμ R hR I M o ω) u -
        (alignedOutput hPF hp hMoment hμ R hR I M o ω).1.2 u • Recipes.Output.outputDirection I.plan.g o)‖ ≤
      max (E + d) (V + Recipes.Primary.slope I * (E + d)) := by
  have hV := hvert
  rw [← Recipes.Primary.geometry_s_real I o] at hV ⊢
  rw [← Recipes.Primary.norm_geometry_frame I o, Recipes.Output.outputDirection_eq I o]
  exact Recipes.Output.tracking_of_blockClocks (Recipes.Primary.geometry I o)
    (chain hPF hp hMoment hμ R hR I M o ω) (partition hPF hp hMoment hμ R I M o ω)
    (Recipes.Output.horizontal I o (chain hPF hp hMoment hμ R hR I M o ω)) (fun v => rfl)
    _ _ _ _ _ hE1 hd hstart hdraw hV u

/-- **Block starts** (`ae_chain_start`). Almost surely every block of the aligned chain starts at
horizontal coordinate within `s/100` of its level: the block start is a bounded primary vertex,
which on the baseline tracking event is the cut vertex (clock `boundary ± 8r`, tracking error
`r`). -/
theorem ae_chain_start_obligation
    (h0 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_cutHit) (S : Schedule μ) (I : Run P p S) (hI : Closure.Improvement.Side I)
    (R : ℕ) (hR : 64 ≤ R) (M : ℝ) (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ k, |Recipes.Output.horizontal I o (chain hPF hp hMoment hμ R hR I M o ω)
        ((chain hPF hp hMoment hμ R hR I M o ω).starts k) -
      ((partition hPF hp hMoment hμ R I M o ω).boundary k : ℝ)| ≤ (I.plan.g.s : ℝ) / 100 := by
  filter_upwards [h0 hPF S I hI o, Proofs.PilotPrimary.ae_baseline_tracking I hPF o]
    with ω hcut hT k
  exact Proofs.PilotSplits.chain_start_le hPF hp hMoment hμ I R hR M o ω hT hcut k

/-- Proof of `ae_chain_start`. -/
theorem ae_chain_start (S : Schedule μ) (I : Run P p S) (hI : Closure.Improvement.Side I)
    (R : ℕ) (hR : 64 ≤ R) (M : ℝ) (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ k, |Recipes.Output.horizontal I o (chain hPF hp hMoment hμ R hR I M o ω)
        ((chain hPF hp hMoment hμ R hR I M o ω).starts k) -
      ((partition hPF hp hMoment hμ R I M o ω).boundary k : ℝ)| ≤ (I.plan.g.s : ℝ) / 100 := by
  exact ae_chain_start_obligation hPF hp hMoment hμ @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_cutHit S I hI R hR M o

/-- **Vertical deviation** (`ae_chain_vertical`). Almost surely every vertex of the aligned chain
lies within `14 s` of the line of slope `s`: primary walks within `3s`, transition routes between
the two baseline offsets (`[−3s, 13s]`), spare portions at `10 s ± r`. -/
theorem ae_chain_vertical_obligation
    (h0 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_cutHit)
    (h1 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_transitionHit)
    (_h2 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.ae_vertexLinks)
    (_h3 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.ae_primaryCost)
    (_h4 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.ae_routes) (S : Schedule μ) (I : Run P p S) (hI : Closure.Improvement.Side I)
    (R : ℕ) (hR : 64 ≤ R) (M : ℝ) (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ j, |(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
          toPlane ((chain hPF hp hMoment hμ R hR I M o ω).vertex j)) 1 -
        Recipes.Primary.slope I * (Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
          toPlane ((chain hPF hp hMoment hμ R hR I M o ω).vertex j)) 0| ≤
      14 * (I.plan.g.s : ℝ) := by
  exact Proofs.PilotSplits.ae_chain_vertical_of hPF hp hMoment hμ I hI R hR M o (h0 hPF S I hI o)
    (by
      filter_upwards [h1 hPF S I hI o] with ω hT k
      exact ⟨(hT 0 k).1, (hT 0 k).2, (hT 1 k).1, (hT 1 k).2⟩)

/-- Proof of `ae_chain_vertical`. -/
theorem ae_chain_vertical (S : Schedule μ) (I : Run P p S) (hI : Closure.Improvement.Side I)
    (R : ℕ) (hR : 64 ≤ R) (M : ℝ) (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ j, |(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
          toPlane ((chain hPF hp hMoment hμ R hR I M o ω).vertex j)) 1 -
        Recipes.Primary.slope I * (Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
          toPlane ((chain hPF hp hMoment hμ R hR I M o ω).vertex j)) 0| ≤
      14 * (I.plan.g.s : ℝ) := by
  exact ae_chain_vertical_obligation hPF hp hMoment hμ @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_cutHit @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_transitionHit @AhlbergHoffman.Strict.R415.Closure.Output.ae_vertexLinks @AhlbergHoffman.Strict.R415.Closure.Output.ae_primaryCost @AhlbergHoffman.Strict.R415.Closure.Output.ae_routes S I hI R hR M o

/-- **Drawdown** (`ae_chain_drawdown`). Almost surely the horizontal coordinate has drawdown at
most `s/4` inside every block of the aligned chain: `s/20 + O(r)` inside each link (its all-pairs
drawdown in link coordinates), `O(r)` on road portions and wall arms, and consecutive pieces ordered
by their column ranges. -/
theorem ae_chain_drawdown_obligation
    (h0 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_cutHit)
    (_h1 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_transitionHit)
    (_h2 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.ae_vertexLinks)
    (_h3 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.ae_primaryCost)
    (_h4 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.Output.ae_routes) (S : Schedule μ) (I : Run P p S) (hI : Closure.Improvement.Side I)
    (R : ℕ) (hR : 64 ≤ R) (M : ℝ) (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ k, ∀ v ∈ Icc ((chain hPF hp hMoment hμ R hR I M o ω).starts k)
        ((chain hPF hp hMoment hμ R hR I M o ω).starts (k + 1)),
      Deterministic.Replacement.pieceMaximum
          (Recipes.Output.horizontal I o (chain hPF hp hMoment hμ R hR I M o ω))
          ((chain hPF hp hMoment hμ R hR I M o ω).starts k) v -
        Recipes.Output.horizontal I o (chain hPF hp hMoment hμ R hR I M o ω) v ≤
      (I.plan.g.s : ℝ) / 4 := by
  exact Proofs.PilotSplits.ae_chain_drawdown_of hPF hp hMoment hμ I hI R hR M o (h0 hPF S I hI o)

/-- Proof of `ae_chain_drawdown`. -/
theorem ae_chain_drawdown (S : Schedule μ) (I : Run P p S) (hI : Closure.Improvement.Side I)
    (R : ℕ) (hR : 64 ≤ R) (M : ℝ) (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ k, ∀ v ∈ Icc ((chain hPF hp hMoment hμ R hR I M o ω).starts k)
        ((chain hPF hp hMoment hμ R hR I M o ω).starts (k + 1)),
      Deterministic.Replacement.pieceMaximum
          (Recipes.Output.horizontal I o (chain hPF hp hMoment hμ R hR I M o ω))
          ((chain hPF hp hMoment hμ R hR I M o ω).starts k) v -
        Recipes.Output.horizontal I o (chain hPF hp hMoment hμ R hR I M o ω) v ≤
      (I.plan.g.s : ℝ) / 4 := by
  exact ae_chain_drawdown_obligation hPF hp hMoment hμ @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_cutHit @AhlbergHoffman.Strict.R415.Closure.Improvement.ae_transitionHit @AhlbergHoffman.Strict.R415.Closure.Output.ae_vertexLinks @AhlbergHoffman.Strict.R415.Closure.Output.ae_primaryCost @AhlbergHoffman.Strict.R415.Closure.Output.ae_routes S I hI R hR M o

/-- **`ae_tracking` from its parts**: the statement of `Closure.Output.ae_tracking`, with
`CTr = 15`. -/
theorem ae_tracking_of_parts : ∃ CTr : Closure.Improvement.StructuralConstant μ,
    ∀ (S : Schedule μ) (I : Run P p S), Closure.Improvement.Side I →
      ∀ (R : ℕ) (hR : 64 ≤ R) (M : ℝ) (o : Fin 2),
      ∀ᵐ ω ∂I.Q F, ∀ u : ℝ,
        ‖I.plan.g.frame ((1 / (I.n : ℝ)) •
            walkPoint (alignedOutput hPF hp hMoment hμ R hR I M o ω) u -
          (alignedOutput hPF hp hMoment hμ R hR I M o ω).1.2 u •
            Recipes.Output.outputDirection I.plan.g o)‖ ≤
            CTr.at I * (I.plan.g.s : ℝ) := by
  refine ⟨fun _ _ _ => 15, fun S I hI R hR M o => ?_⟩
  have hs : (0 : ℝ) < (I.plan.g.s : ℝ) := by exact_mod_cast I.plan.g.s_pos
  have hs1 : (I.plan.g.s : ℝ) < 1 / 4 := Deterministic.Slots.geometry_s_lt_real I.plan.g
  filter_upwards [ae_chain_start hPF hp hMoment hμ S I hI R hR M o,
    ae_chain_vertical hPF hp hMoment hμ S I hI R hR M o,
    ae_chain_drawdown hPF hp hMoment hμ S I hI R hR M o] with ω hstart hvert hdraw u
  refine (alignedOutput_tracking_of_geometry hPF hp hMoment hμ S I R hR M o ω
    (E := (I.plan.g.s : ℝ) / 100) (d := (I.plan.g.s : ℝ) / 4) (V := 14 * (I.plan.g.s : ℝ))
    (by linarith) (by positivity) hstart hdraw hvert u).trans ?_
  show max _ _ ≤ (15 : ℝ) * (I.plan.g.s : ℝ)
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  rw [hsl]
  apply max_le <;> nlinarith

end AhlbergHoffman.Strict.R415.Closure.Output.TrackingParts
