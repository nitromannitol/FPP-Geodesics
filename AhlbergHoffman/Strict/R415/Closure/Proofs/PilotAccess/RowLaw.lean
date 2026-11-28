/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts.LinkMeasurability
public import AhlbergHoffman.Strict.R415.Integrator.NumericChoices
import Mathlib.Tactic

/-! # The phased row law

A phased row at column `j` and row `k/m` has, by the column law, the law of the column-0
infimum at row `k/m − j s`. The slot row `s/2` differs from that row by `q/m` with
`q = m s/2 + j m s − k ∈ ℤ` (the phase mesh resolves `s/2` and `s`), and the completed row coupling
transports the column-0 infimum by `q/m` along a measure-preserving map. So every row has the
law of the slot-0 link (`phasedRowLaw_of`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure AhlbergHoffman.Strict.R415.Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **Every phased row has the law of the phased slot-0 link**, from the column law and the
completed row coupling. -/
theorem phasedRowLaw_of (I : Run P p S)
    (hmesh : PhaseMeshCompatible I.plan.g.s ∅ I.plan.phaseSize) (a : Fin (I.plan.links : ℕ))
    (j : ℕ) (k : ℤ)
    (hcol : ∀ (jj : ℤ) (row : ℝ),
      (I.Q F).map (fun ω => (phasedInfimum hPF hp hMoment hμ I
        (Gauges.worldKey WorldKind.primary (Links.templateOrientation I a) 0) jj row ω).toReal / I.β) =
      (I.Q F).map (fun ω => (phasedInfimum hPF hp hMoment hμ I
        (Gauges.worldKey WorldKind.primary (Links.templateOrientation I a) 0) 0
          (row - (jj : ℝ) * (I.plan.g.s : ℝ)) ω).toReal / I.β))
    (hrow : ∀ q : ℤ, ∃ T : I.Ω → I.Ω, MeasurePreserving T (I.Q F) (I.Q F) ∧ ∀ (jj : ℤ) (row : ℝ),
      (fun ω => phasedInfimum hPF hp hMoment hμ I
        (Gauges.worldKey WorldKind.primary (Links.templateOrientation I a) 0) jj
          (row + (q : ℝ) / (I.plan.phaseSize : ℝ)) ω) =ᵐ[I.Q F]
      (fun ω => phasedInfimum hPF hp hMoment hμ I
        (Gauges.worldKey WorldKind.primary (Links.templateOrientation I a) 0) jj row (T ω))) :
    PhasedRowLaw hPF hp hMoment hμ I a j k := by
  set w := Gauges.worldKey WorldKind.primary (Links.templateOrientation I a) 0 with hw
  set m : ℝ := ((I.plan.phaseSize : ℕ) : ℝ) with hm
  set s : ℝ := (I.plan.g.s : ℝ) with hs
  have hm0 : m ≠ 0 := by rw [hm]; positivity
  obtain ⟨z₁, hz₁⟩ := hmesh.2 (I.plan.g.s / 2) (Finset.mem_insert_self _ _)
  obtain ⟨z₂, hz₂⟩ := hmesh.2 I.plan.g.s (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hz₁' : m * (s / 2) = z₁ := by
    rw [hm, hs]
    exact_mod_cast hz₁
  have hz₂' : m * s = z₂ := by
    rw [hm, hs]
    exact_mod_cast hz₂
  -- the row shift from `k/m − j s` to the slot row `s/2`
  set q : ℤ := z₁ + (j : ℤ) * z₂ - k with hq
  have hrowq : ((k : ℝ) / m - (j : ℝ) * s) + (q : ℝ) / m = (((0 : ℤ) : ℝ) + 1 / 2) * s := by
    rw [hq]
    push_cast
    rw [← hz₁', ← hz₂']
    field_simp
    ring
  obtain ⟨T, hT, hTinf⟩ := hrow q
  have he := hTinf 0 ((k : ℝ) / m - (j : ℝ) * s)
  rw [hrowq] at he
  have hg : Measurable (fun ω => (phasedInfimum hPF hp hMoment hμ I w 0
      ((k : ℝ) / m - (j : ℝ) * s) ω).toReal / I.β) :=
    (PilotPorts.measurable_toReal_phasedInfimum hPF hp hMoment hμ I w 0 _).div_const _
  unfold PhasedRowLaw phasedRecipeRows phasedRowValue phasedX
  rw [← hw, hcol (j : ℤ) ((k : ℝ) / (I.plan.phaseSize : ℝ))]
  have hcast : ((j : ℤ) : ℝ) = (j : ℝ) := Int.cast_natCast j
  rw [hcast]
  calc (I.Q F).map (fun ω => (phasedInfimum hPF hp hMoment hμ I w 0
        ((k : ℝ) / m - (j : ℝ) * s) ω).toReal / I.β)
      = ((I.Q F).map T).map (fun ω => (phasedInfimum hPF hp hMoment hμ I w 0
          ((k : ℝ) / m - (j : ℝ) * s) ω).toReal / I.β) := by rw [hT.map_eq]
    _ = (I.Q F).map (fun ω => (phasedInfimum hPF hp hMoment hμ I w 0
          ((k : ℝ) / m - (j : ℝ) * s) (T ω)).toReal / I.β) :=
        Measure.map_map hg hT.measurable
    _ = (I.Q F).map (fun ω => (phasedInfimum hPF hp hMoment hμ I w 0
          ((((0 : ℤ) : ℝ) + 1 / 2) * s) ω).toReal / I.β) :=
        Measure.map_congr (he.fun_comp (fun x => x.toReal / I.β)).symm

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
