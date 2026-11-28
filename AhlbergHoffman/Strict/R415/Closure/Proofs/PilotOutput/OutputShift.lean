/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Output.Carrier
public import AhlbergHoffman.Strict.R415.Recipes.Output.ChainCovariance
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Side

/-! # Covariance of the aligned output from shifted pieces

The aligned output record is the output record of `Recipes.Output` with the aligned pieces, so the
covariance proof for `Recipes.Output.outputOnWorld` applies unchanged: the output chains are
shifted (`outputChain_walkShift`), the partitions re-indexed
(`replacementPartition_boundary_shift`), and the block clocks of the horizontal coordinate
translate (`covariance_of_blockClocks`). The improved road is built from the pieces by the
replacement partition and the block clocks, so translating all inputs translates it.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput

open Integrator Recipes Recipes.Output Deterministic.Replacement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **Covariance of the aligned output from the covariance of its pieces**: if at `ω'` the flags
are those of `ω` shifted by `i` slots and the aligned pieces are those of `ω` re-indexed and
translated by `-z`, with `z` of horizontal coordinate `i`, the two aligned outputs have the exact
covariance shape of H7. -/
theorem alignedOutput_covariance_of_pieces (I : Run P p S) (R : ℕ) (hR : 64 ≤ R) (M : ℝ)
    (o : Fin 2) (ω ω' : I.Ω) {i : ℤ} {z : ℤ × ℤ} {m : ℤ}
    (hF : ∀ j, carrierFlag I (Closure.Output.alignedZ hPF hp hMoment hμ I) M o ω' j ↔
      carrierFlag I (Closure.Output.alignedZ hPF hp hMoment hμ I) M o ω (j + i))
    (hS : PiecesShift (Closure.Output.pieces hPF hp hMoment hμ I o ω)
      (Closure.Output.pieces hPF hp hMoment hμ I o ω') i z m)
    (hz : (Primary.geometry I o).frame ((1 / (I.n : ℝ)) • toPlane z) 0 = i) :
    ∃ l : ℤ, (∀ j, (Closure.Output.alignedOutput hPF hp hMoment hμ R hR I M o ω).1.1 (j + l) =
        (Closure.Output.alignedOutput hPF hp hMoment hμ R hR I M o ω').1.1 j + z) ∧
      ∀ u : ℝ, (Closure.Output.alignedOutput hPF hp hMoment hμ R hR I M o ω).1.2 (u + l) =
        (Closure.Output.alignedOutput hPF hp hMoment hμ R hR I M o ω').1.2 u + i := by
  have hpath := outputChain_walkShift (L := clusterLength R)
    (Closure.Output.pieces hPF hp hMoment hμ I o ω) (Closure.Output.pieces hPF hp hMoment hμ I o ω')
    hS hF (clusterGap_ge R) one_le_transitionLength (transitionLength_lt_clusterMargin hR)
    (clusterMargin_pos R).le (clusterLength_nonneg R) (Closure.Output.primaryVertex_injective I o ω)
    (Closure.Output.primaryVertex_injective I o ω')
  exact covariance_of_blockClocks (Primary.geometry I o)
    (Closure.Output.chain hPF hp hMoment hμ R hR I M o ω)
    (Closure.Output.chain hPF hp hMoment hμ R hR I M o ω')
    (Closure.Output.partition hPF hp hMoment hμ R I M o ω)
    (Closure.Output.partition hPF hp hMoment hμ R I M o ω')
    (horizontal I o (Closure.Output.chain hPF hp hMoment hμ R hR I M o ω))
    (horizontal I o (Closure.Output.chain hPF hp hMoment hμ R hR I M o ω'))
    (fun v => rfl) (fun v => rfl)
    _ _ _ _ _ _ _ _ _ _ ((Closure.Output.partition hPF hp hMoment hμ R I M o ω).index i) z i
    (fun j => PNat.eq (hpath j).1) (fun j mm => (hpath j).2 mm)
    (fun j => replacementPartition_boundary_shift hF hS.Um_iff hS.Up_iff _ _ _ j) hz

/-- The exact statement of `Closure.Output.ae_piecesShift`. -/
abbrev U12Statement : Prop :=
  ∀ (S : Schedule μ) (I : Run P p S), Closure.Improvement.Side I → ∀ (M : ℝ) (o : Fin 2),
    ∀ᵐ ω ∂I.Q F, ∀ (i : ℤ) (z : ℤ × ℤ),
      toPlane z = (I.n : ℝ) • ((i : ℝ) • outputDirection I.plan.g o) →
        (∀ j, carrierFlag I (Closure.Output.alignedZ hPF hp hMoment hμ I) M o
            (worldShift I.U I.periods I.plan.phaseSize transitionKeyShift z ω) j ↔
          carrierFlag I (Closure.Output.alignedZ hPF hp hMoment hμ I) M o ω (j + i)) ∧
        ∃ m : ℤ, PiecesShift (Closure.Output.pieces hPF hp hMoment hμ I o ω)
          (Closure.Output.pieces hPF hp hMoment hμ I o
            (worldShift I.U I.periods I.plan.phaseSize transitionKeyShift z ω)) i z m

/-- **The aligned output is almost surely covariant under every lattice period
shift of the world**, from the shifted pieces. -/
theorem alignedOutput_covariant_of (hU12 : U12Statement hPF hp hMoment hμ) (S : Schedule μ)
    (I : Run P p S) (hI : Closure.Improvement.Side I) (R : ℕ) (hR : 64 ≤ R) (M : ℝ)
    (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ (i : ℤ) (z : ℤ × ℤ),
      toPlane z = (I.n : ℝ) • ((i : ℝ) • outputDirection I.plan.g o) →
        ∃ k : ℤ, (∀ j : ℤ, (Closure.Output.alignedOutput hPF hp hMoment hμ R hR I M o ω).1.1
              (j + k) =
            (Closure.Output.alignedOutput hPF hp hMoment hμ R hR I M o
              (worldShift I.U I.periods I.plan.phaseSize transitionKeyShift z ω)).1.1 j + z) ∧
          ∀ t : ℝ, (Closure.Output.alignedOutput hPF hp hMoment hμ R hR I M o ω).1.2 (t + k) =
            (Closure.Output.alignedOutput hPF hp hMoment hμ R hR I M o
              (worldShift I.U I.periods I.plan.phaseSize transitionKeyShift z ω)).1.2 t + i := by
  filter_upwards [hU12 S I hI M o] with ω hω i z hz
  obtain ⟨hF, m, hS⟩ := hω i z hz
  exact alignedOutput_covariance_of_pieces hPF hp hMoment hμ I R hR M o ω _ hF hS
    (frame_period_coordinate I o i z hz)

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput
