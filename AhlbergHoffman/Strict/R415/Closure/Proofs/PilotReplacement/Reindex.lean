/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.RoadShiftCov
import Mathlib.Tactic

/-! # Costs of reindexed and translated roads

A road `R` that is `S` reindexed by `m`, translated by `z` and with clock raised by `c` has the same raw
costs, corrected periods and interpolated gauges in the environment shifted by `z`, with cut levels
moved by `c` (`rawOccurrenceCost_reindex`, `correctedPeriod_reindex`, `interpolatedGauge_reindex`).
`spare_slotShift_eq` is the slot shift of the spare road.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Output AhlbergHoffman.Strict.R415.Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem rawOccurrenceCost_reindex (h : Plane →L[ℝ] ℝ) (env : Config) {R S : ParametrizedWalk}
    (m : ℤ) (z : ℤ × ℤ) (hv : ∀ j, R.1.1 (j + m) = S.1.1 j + z) {a b : ℝ} (hab : a ≤ b) :
    P2.rawOccurrenceCost h env R (a + m) (b + m) =
      P2.rawOccurrenceCost h (Shape.shift z env) S a b := by
  rw [P2.rawOccurrenceCost_eq h env R (by linarith), P2.rawOccurrenceCost_eq h _ S hab,
    Roads.fractionalOccurrenceCost_reindex env m z hv hab, Roads.walkPoint_reindex m z hv a,
    Roads.walkPoint_reindex m z hv b]
  congr 2
  abel

/-- The raw cost of a reindexed road between any two coordinates (either order). -/
theorem rawOccurrenceCost_reindex' (h : Plane →L[ℝ] ℝ) (env : Config) {R S : ParametrizedWalk}
    (m : ℤ) (z : ℤ × ℤ) (hv : ∀ j, R.1.1 (j + m) = S.1.1 j + z) (a b : ℝ) :
    P2.rawOccurrenceCost h env R (a + m) (b + m) =
      P2.rawOccurrenceCost h (Shape.shift z env) S a b := by
  rcases le_total a b with hab | hba
  · exact rawOccurrenceCost_reindex h env m z hv hab
  · have h1 := rawOccurrenceCost_reindex h env m z hv hba
    have e1 := P2.rawOccurrenceCost_add h env R (a + m) (b + m) (a + m)
    have e2 := P2.rawOccurrenceCost_add h (Shape.shift z env) S a b a
    simp only [P2.rawOccurrenceCost, sub_self] at e1 e2 h1 ⊢
    linarith

theorem cutParameter_reindex {R S : ParametrizedWalk} (m : ℤ) (c : ℤ)
    (hc : ∀ t : ℝ, R.1.2 (t + m) = S.1.2 t + c) (a : ℝ) :
    cutParameter R (a + c) = cutParameter S a + m :=
  P1.cutParameter_rebase R S m c hc a

theorem correctedPeriod_reindex (h : Plane →L[ℝ] ℝ) (env : Config) {R S : ParametrizedWalk}
    (m : ℤ) (z : ℤ × ℤ) (c : ℤ) (hv : ∀ j, R.1.1 (j + m) = S.1.1 j + z)
    (hc : ∀ t : ℝ, R.1.2 (t + m) = S.1.2 t + c) (g g' : ℤ → ℝ) (hg : ∀ K, g' K = g (K + c))
    (i : ℤ) :
    P2.correctedPeriod h env R g (i + c) = P2.correctedPeriod h (Shape.shift z env) S g' i := by
  have h0 : cutParameter R ((i + c : ℤ) : ℝ) = cutParameter S (i : ℝ) + m := by
    rw [← cutParameter_reindex m c hc]; push_cast; ring_nf
  have h1 : cutParameter R ((i + c : ℤ) + 1 : ℝ) = cutParameter S ((i : ℝ) + 1) + m := by
    rw [← cutParameter_reindex m c hc]; push_cast; ring_nf
  simp only [P2.correctedPeriod]
  push_cast at h0 h1 ⊢
  rw [h0, h1, rawOccurrenceCost_reindex' h env m z hv, hg, hg]
  congr 2
  ring_nf

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem spareEnvironment_slotShift (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω) :
    spareEnvironment I o (slotShift I o k ω) =
      Shape.shift (k • I.periods o) (spareEnvironment I o ω) := by
  have h := environment_slotShift I WorldKind.spare o 0 k ω
  rw [keyShift_fixed _ (by decide)] at h
  exact h

/-- **The spare road under the slot shift.** -/
theorem spare_slotShift_eq (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω)
    (hs : RoadShiftRel (spareRoad I o ω) (spareRoad I o (slotShift I o k ω)) (k • I.periods o) k)
    (hsg : ∀ K : ℤ, spareGauge hPF hp hMoment hμ I o K (slotShift I o k ω) =
      spareGauge hPF hp hMoment hμ I o (K + k) ω)
    (j : ℤ) :
    spare hPF hp hMoment hμ I o (j + k) ω = spare hPF hp hMoment hμ I o j (slotShift I o k ω) := by
  obtain ⟨m, hv, hc⟩ := hs
  unfold spare
  rw [correctedPeriod_reindex I.f.h (spareEnvironment I o ω) m (k • I.periods o) k hv hc _
    (fun K => spareGauge hPF hp hMoment hμ I o K (slotShift I o k ω)) hsg j,
    ← spareEnvironment_slotShift]

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement
