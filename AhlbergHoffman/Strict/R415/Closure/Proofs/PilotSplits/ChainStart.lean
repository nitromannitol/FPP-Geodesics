/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.TransitionRoutes
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Tracking
public import AhlbergHoffman.Strict.R415.Recipes.Output.CarrierTracking
public import AhlbergHoffman.Strict.R415.Geometry.WalkPieces
import Mathlib.Tactic

/-! # Block starts of the aligned chain

Block `k` of the aligned chain starts at the bounded primary vertex of its level
`i = boundary k` (`WalkChain.vertex_start`). On the cut and baseline tracking events this vertex
is the cut vertex of slot `i` (`PilotPrimary.primaryVertex_val`). Its baseline clock is within
`8r` of `i` and the baseline tracks within `r`, where `r = s/1000`. The first frame coordinate
of `directionA` is `1`, so the horizontal coordinate of the block start is within `9r ≤ s/100` of
`i` (`chain_start_le`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSplits

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- On the cut and baseline tracking events, the bounded primary vertex of slot `j` has first
frame coordinate within `9r` of `j`. -/
theorem primaryVertex_horizontal_le (I : Run P p S) (o : Fin 2) (ω : I.Ω)
    (hT : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
        walkPoint (baselineRoad I o ω) u - (baselineRoad I o ω).1.2 u •
          Roads.directionA (Recipes.Primary.geometry I o))‖ ≤ Recipes.Primary.slope I / 1000)
    (hcut : ∀ i, CutHit I o i ω) (j : ℤ) :
    |(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
        toPlane (Closure.Output.primaryVertex I o j ω).val) 0 - j| ≤
      9 * (Recipes.Primary.slope I / 1000) := by
  rw [PilotPrimary.primaryVertex_val I o ω hT hcut j]
  have hb := PilotPrimary.totalCut_clock I o ω hcut j
  have hb0 : (j : ℝ) - 8 * (Recipes.Primary.slope I / 1000) ≤
      (baselineRoad I o ω).1.2 (Closure.Output.totalCut I o j ω) := hb.1
  have hb1 : (baselineRoad I o ω).1.2 (Closure.Output.totalCut I o j ω) ≤
      (j : ℝ) + 8 * (Recipes.Primary.slope I / 1000) := hb.2
  have h := (norm_le_pi_norm ((Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
    walkPoint (baselineRoad I o ω) (Closure.Output.totalCut I o j ω) -
      (baselineRoad I o ω).1.2 (Closure.Output.totalCut I o j ω) •
        Roads.directionA (Recipes.Primary.geometry I o))) 0).trans (hT _)
  simp only [map_sub, map_smul, Roads.frame_directionA, Pi.sub_apply, Pi.smul_apply,
    Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    smul_eq_mul, mul_one, mul_zero, add_zero, Real.norm_eq_abs, P1.walkPoint_int] at h
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- **Block starts of the aligned chain.** On the cut and baseline tracking events, every block
of the aligned chain starts at horizontal coordinate within `s/100` of its level. -/
theorem chain_start_le (I : Run P p S) (R : ℕ) (hR : 64 ≤ R) (M : ℝ) (o : Fin 2) (ω : I.Ω)
    (hT : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
        walkPoint (baselineRoad I o ω) u - (baselineRoad I o ω).1.2 u •
          Roads.directionA (Recipes.Primary.geometry I o))‖ ≤ Recipes.Primary.slope I / 1000)
    (hcut : ∀ i, CutHit I o i ω) (k : ℤ) :
    |Recipes.Output.horizontal I o (Closure.Output.chain hPF hp hMoment hμ R hR I M o ω)
        ((Closure.Output.chain hPF hp hMoment hμ R hR I M o ω).starts k) -
      ((Closure.Output.partition hPF hp hMoment hμ R I M o ω).boundary k : ℝ)| ≤
        (I.plan.g.s : ℝ) / 100 := by
  have hv : (Closure.Output.chain hPF hp hMoment hμ R hR I M o ω).vertex
      (Roads.blockStart (Closure.Output.chain hPF hp hMoment hμ R hR I M o ω).lengths k) =
      (Closure.Output.primaryVertex I o
        ((Closure.Output.partition hPF hp hMoment hμ R I M o ω).boundary k) ω).val :=
    Deterministic.Replacement.WalkChain.vertex_start _ k
  have hh : Recipes.Output.horizontal I o (Closure.Output.chain hPF hp hMoment hμ R hR I M o ω)
      ((Closure.Output.chain hPF hp hMoment hμ R hR I M o ω).starts k) =
      (Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • toPlane
        (Closure.Output.primaryVertex I o
          ((Closure.Output.partition hPF hp hMoment hμ R I M o ω).boundary k) ω).val) 0 := by
    simp only [Recipes.Output.horizontal, ContinuousMap.coe_mk,
      Deterministic.Replacement.WalkChain.starts]
    rw [Geometry.interpolateSequence_intCast, hv]
  rw [hh]
  have h := primaryVertex_horizontal_le I o ω hT hcut
    ((Closure.Output.partition hPF hp hMoment hμ R I M o ω).boundary k)
  have hs : 0 ≤ Recipes.Primary.slope I := Recipes.Primary.slope_nonneg I
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  rw [← hsl]
  linarith

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSplits
