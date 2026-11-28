/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.R413.Chunk.Path
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.SingleEdgeCalculation
public import AhlbergHoffman.Ordinary.Obligations.Inputs.UniqueGeodesics
public import AhlbergHoffman.Ordinary.Obligations.Differences.RaysLinear
public import AhlbergHoffman.Ordinary.Obligations.BothArms.WitnessInductionAuxMeasurable
public import AhlbergHoffman.Ordinary.Obligations.BothArms.WitnessInductionAuxLowering
public import AhlbergHoffman.Ordinary.Main.Differentiability
public import AhlbergHoffman.R418.Metric.Moving
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Data.Set.Card

/-!
# The induction step of Section 12

Source: Part I, Section 12 (almost surely, whenever the assertion holds for m, it holds for m+1: A = existence at m and failure at m+1; (9.1) with k = 2 gives P(A) = 0).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The induction step of Section 12** (Part I, Section 12). Under A1, for a closed set `J` of supporting forms with
contacts in the open upper half-plane, a site `o`, `n₀`, a set `I` of row indices, thresholds `l < h` with
`F[0, l] > 0`, `F[0, h] < 1/64`, and `0 < δ ≤ h - l`: almost surely, whenever there is an injective bigeodesic through `o`
with (12.1) for `J` and `n₀`, the excess bound `δ` at the row sites `o + (i, 0)`, `i ∈ I`, and excess at least `m δ` at
the row sites eventually, there is one with `(m + 1) δ` in place of `m δ`. -/
theorem measure_isWitness_succ_eq_zero (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (l h : ℝ≥0) (hl : 0 < F (Set.Iic l)) (hh : F (Set.Iic h) < 1 / 64)
    (J : Set (Plane →L[ℝ] ℝ)) (hJ : IsClosed J)
    (hJs : ∀ f ∈ J, IsSupporting μ f ∧ ∀ u ∈ contactArc μ f, 0 < u 1)
    (o : ℤ × ℤ) (n₀ : ℕ) (I : Set ℤ) (δ : ℝ) (hδ : 0 < δ) (hδh : δ ≤ (h : ℝ) - l) (m : ℕ) :
    P {ω : Config | (∃ q : ℤ → ℤ × ℤ, Function.Injective q ∧ IsBigeodesic ω q ∧ q 0 = o ∧
        (∀ j : ℕ, n₀ ≤ j → fderiv ℝ (⇑μ.1) (toPlane (q j - o)) ∈ J ∧
          fderiv ℝ (⇑μ.1) (-toPlane (q (-(j : ℤ)) - o)) ∈ J) ∧
        (∀ i ∈ I, ∀ N : ℕ, δ ≤ passExcess ω (o + (i, 0)) (q (-(N : ℤ))) (q N)) ∧
        (∃ i₁ : ℤ, ∀ i : ℤ, i₁ ≤ i → ∀ N : ℕ,
          (m : ℝ) * δ ≤ passExcess ω (o + (i, 0)) (q (-(N : ℤ))) (q N))) ∧
      ¬ ∃ q : ℤ → ℤ × ℤ, Function.Injective q ∧ IsBigeodesic ω q ∧ q 0 = o ∧
        (∀ j : ℕ, n₀ ≤ j → fderiv ℝ (⇑μ.1) (toPlane (q j - o)) ∈ J ∧
          fderiv ℝ (⇑μ.1) (-toPlane (q (-(j : ℤ)) - o)) ∈ J) ∧
        (∀ i ∈ I, ∀ N : ℕ, δ ≤ passExcess ω (o + (i, 0)) (q (-(N : ℤ))) (q N)) ∧
        (∃ i₁ : ℤ, ∀ i : ℤ, i₁ ≤ i → ∀ N : ℕ,
          ((m + 1 : ℕ) : ℝ) * δ ≤ passExcess ω (o + (i, 0)) (q (-(N : ℤ))) (q N))} = 0 := by
  have hres := WitnessInductionAux.ae_forall_ae_update_mem hPF (G := {ω | WitnessInductionAux.Good ω})
    (ae_forall_pos_and_existsUnique_isGeodesic P hP)
  refine measure_eq_zero_of_lowering P F hPF l h hl hh o _
    ((WitnessInductionAux.measurableSet_exists_witness μ J o n₀ I δ ((m : ℝ) * δ)).inter
      (WitnessInductionAux.measurableSet_exists_witness μ J o n₀ I δ (((m + 1 : ℕ) : ℝ) * δ)).compl) 2
    (fun n ω => WitnessInductionAux.bonds μ J o n₀ I δ (((m + 1 : ℕ) : ℝ) * δ) n ω)
    (fun n e => WitnessInductionAux.measurableSet_mem_bonds μ J o n₀ I δ _ n e)
    (fun n ω => by simpa using WitnessInductionAux.encard_bonds_le μ J o n₀ I δ _ n ω)
    (fun n ω hω => Set.eq_empty_of_forall_notMem fun e he => hω.2 he.1) ?_
  filter_upwards [ae_busemannLinearTo_of_injective_ray P hP.broaderLaw μ hμ,
    R418.ae_forall_root_tendsto hPF hμ, hres] with ω hlin hshape hres' hωA
  exact WitnessInductionAux.exists_ray_lowering μ (Main.differentiableAt_of_broaderLaw P hP.broaderLaw μ hμ)
    F l h J hJ hJs o n₀ I δ hδ hδh m ω hlin hshape hres' hωA.1 hωA.2

end AhlbergHoffman.Ordinary
