/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAssembly.Replacement
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry.LocalizedTransfer
public import AhlbergHoffman.Strict.R415.Closure.Defs.Fields
import Mathlib.Tactic

/-! # The primary estimates for the source record

The structural constants that `OrderedNumeric` bounds by `C₁, C₀` and inside `Kδ` are the chosen
constants of the theorem `Improvement.primaryEstimates_aligned` (`primaryBudgets`). Its
specification gives `PrimaryEstimates` for the localized record `{fieldsAt I with X := localX}`
from: `Side`, the budget clause of `OrderedNumeric` (`C₁, C₀`, `δ > 0`, `ζ + CN ≤ CN + 1`, the two
`Kδ` bounds, `248 (CN + 1)/δ ≤ M₀`), the negative link part (`CN = phasedNegativeConstant 66`,
for `phasedX`) and the matched cap (`M ≥ M₀ ≥ linkCap`), each transferred
from `phasedX` to `localX` by `ae_localX_eq`. The record `fieldsAt I` differs from the localized one
only in `X`, almost surely equal, so its slot minima agree almost surely and the estimates transfer
(`primaryEstimates_congr`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAssembly

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The primary estimates of the source record** (for `fieldsAt`), from `Side`,
the negative link part of `phasedX` (at `H = 66`) and the matched cap. -/
theorem primaryEstimates_fieldsAt
    (hnumeric : OrderedNumeric hPF hp hMoment hμ (orderedData hPF hp hMoment hμ))
    {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (hside : Closure.Improvement.Side I)
    (hint : ∀ a, Integrable (fun ω =>
      max (-(Closure.Improvement.phasedX hPF hp hMoment hμ I a 0 ω / I.β)) 0) (I.Q F))
    (hneg : ∀ a, (∫ ω, max (-(Closure.Improvement.phasedX hPF hp hMoment hμ I a 0 ω / I.β)) 0
      ∂I.Q F) ≤ phasedNegativeConstant 66)
    (hcap : P7.MatchedCap (I.Q F) (fun a => Closure.Improvement.phasedX hPF hp hMoment hμ I a 0)
      (fieldsAt hPF hp hMoment hμ I).positivePrimary I.β I.plan.ζ
      (P7.dyadicMenu I.plan.M₀ I.plan.J)) :
    PrimaryEstimates (F := F) (fieldsAt hPF hp hMoment hμ I) := by
  obtain ⟨hH66', hC100', -⟩ := hnumeric.2.2.1 I.f I.request
  have hH66 : I.plan.H = 66 := hH66'
  have hC100 : I.plan.Cnet = 100 := hC100'
  obtain ⟨-, hb1, hb2, -, -, -, -, hδ, hζ, hKL, hKR, hM₀, -⟩ :=
    hnumeric.2.2.2.2.2.2.2.2.2.2.2.2.2.2 I.f I.request
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec
      (Closure.Improvement.primaryEstimates_aligned hPF hp hMoment hμ (F := F)))))
  have hae := PilotGeometry.ae_localX_eq hPF hp hMoment hμ I hside
  obtain ⟨M, hM, hclip, -⟩ := hcap
  have hPNC : 0 < phasedNegativeConstant 66 := by
    unfold phasedNegativeConstant
    have := Recipes.Integrator.LinkCoding.MomentEstimates.negativeMeanConstant_pos (66 + 3)
    positivity
  have hM₀0 : 0 ≤ I.plan.M₀ := (div_pos (by linarith) hδ).le.trans hM₀
  let v' : Fields I :=
    { fieldsAt hPF hp hMoment hμ I with X := Closure.Improvement.localX hPF hp hMoment hμ I }
  have hintL : ∀ a, Integrable (fun ω =>
      max (-(Closure.Improvement.localX hPF hp hMoment hμ I a 0 ω / I.β)) 0) (I.Q F) := fun a =>
    (hint a).congr (hae.mono fun ω h => by simp only [h])
  have hnegL : ∀ a, (∫ ω, max (-(Closure.Improvement.localX hPF hp hMoment hμ I a 0 ω / I.β)) 0
      ∂I.Q F) ≤ phasedNegativeConstant 66 := fun a => by
    refine (integral_congr_ae ?_).trans_le (hneg a)
    exact hae.mono fun ω h => by simp only [h]
  have hclipL : ∀ o, (∫ ω, max (-M) (min (Closure.Improvement.localX hPF hp hMoment hμ I
      (Links.primaryLink I o) 0 ω / I.β) M) ∂I.Q F) ≤ I.plan.ζ := fun o => by
    refine (integral_congr_ae ?_).trans_le (hclip (Links.primaryLink I o))
    exact hae.mono fun ω h => by simp only [h]
  have hcapM : Closure.Improvement.linkCap I (phasedNegativeConstant 66 + 1) ≤ M :=
    hM₀.trans (P7.lower_bound_dyadicMenu hM₀0 hM)
  have hPE : PrimaryEstimates (F := F) v' := by
    refine hspec _ I hside v' rfl rfl rfl rfl rfl ?_ ?_ (CN := phasedNegativeConstant 66)
      (CX := phasedNegativeConstant 66 + 1) (M := M) (by linarith) hδ hintL hnegL hcapM hclipL
      hζ ?_ ?_
    · unfold Closure.Improvement.StructuralConstant.at
      rw [hH66, hC100]
      exact hb1
    · unfold Closure.Improvement.StructuralConstant.at
      rw [hH66, hC100]
      exact hb2
    · unfold Closure.Improvement.StructuralConstant.at
      rw [hH66, hC100]
      exact hKL
    · unfold Closure.Improvement.StructuralConstant.at
      rw [hH66, hC100]
      exact hKR
  have hZ : ∀ o i, (fieldsAt hPF hp hMoment hμ I).Z o i =ᵐ[I.Q F] v'.Z o i := fun o i =>
    hae.mono fun ω hω => by
      change min _ (Closure.Improvement.phasedX hPF hp hMoment hμ I (Links.primaryLink I o) i ω /
          I.β + _) =
        min _ (Closure.Improvement.localX hPF hp hMoment hμ I (Links.primaryLink I o) i ω / I.β + _)
      rw [hω]
  exact PilotGeometry.primaryEstimates_congr (v := v') rfl rfl rfl hZ hPE

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAssembly
