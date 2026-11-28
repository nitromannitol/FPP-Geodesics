/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon.CommonKernels
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon.RouteTrips
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Periods
import Mathlib.Tactic

/-! # The increment to the far reference along the common route

Fix the preserved copy `c`, a world `w`, an offset mesh `a` and a marked cut `m`. Let `x` be the
cut's registration, `y` the cut `m − L₀` (`L₀ = 4R′`), and `ref` the phased reference at
`x + (4R′, 4R′)`. Then, at every sample,
`V_x − V_ref = Q_{y,x} − ∑ₙ Dₙ − ∑ⱼ Dʳⱼ`:
* `Q_{y,x}` is the raw cost of the copy's road between the two cuts;
* `Dₙ` are the period defects at the actual phase (`period_rawOcc`, `span_rawOcc`);
* `Dʳⱼ` are the five route-trip increments of `commonRouteLabel` (`route_telescope`)
(`delta_decomp`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The period defect of the label road of copy `c` in world `w`, at its actual phase. -/
abbrev pdef (I : Run P p S) (w : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize) (n : ℤ)
    (ω : I.Ω) : ℝ :=
  Recipes.Integrator.LocalComparison.phasePeriodDefect hPF hp hMoment hμ I w c
    (Gauges.phase I c ω) n ω

/-- The raw cost of one period is its defect plus the potential increment. -/
theorem period_rawOcc (I : Run P p S) (w : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize)
    (k : ℤ) (ω : I.Ω) :
    P2.rawOccurrenceCost I.f.h (Gauges.environment I w ω) (Gauges.road I w c ω)
        (cutParameter (Gauges.road I w c ω) (k : ℝ))
        (cutParameter (Gauges.road I w c ω) ((k + 1 : ℤ) : ℝ)) =
      pdef hPF hp hMoment hμ I w c k ω +
        (Gauges.potential hPF hp hMoment hμ I (w, c, k + 1, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, c, k, 0) ω) := by
  have h := PilotPrimary.correctedPeriod_eq_defect hPF hp hMoment hμ I w c k ω
  unfold P2.correctedPeriod at h
  push_cast at h ⊢
  linarith

/-- **The raw cost of `n` periods** is the sum of their defects plus the potential increment. -/
theorem span_rawOcc (I : Run P p S) (w : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize)
    (a : ℤ) (n : ℕ) (ω : I.Ω) :
    P2.rawOccurrenceCost I.f.h (Gauges.environment I w ω) (Gauges.road I w c ω)
        (cutParameter (Gauges.road I w c ω) (a : ℝ))
        (cutParameter (Gauges.road I w c ω) ((a + n : ℤ) : ℝ)) =
      ∑ i ∈ Finset.range n, pdef hPF hp hMoment hμ I w c (a + i) ω +
        (Gauges.potential hPF hp hMoment hμ I (w, c, a + n, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, c, a, 0) ω) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Finset.range_zero, Finset.sum_empty, sub_self]
    simp [P2.rawOccurrenceCost]
  | succ n ih =>
    rw [← P2.rawOccurrenceCost_add _ _ _ _ (cutParameter (Gauges.road I w c ω)
      ((a + n : ℤ) : ℝ)), ih]
    have h := period_rawOcc hPF hp hMoment hμ I w c (a + n) ω
    rw [show a + ((n + 1 : ℕ) : ℤ) = (a + n) + 1 by push_cast; ring, h,
      Finset.sum_range_succ]
    ring

/-- The five route increments telescope. -/
theorem route_telescope (I : Run P p S) (w : WorldKey) (o b : Fin 2)
    (a : Fin (I.plan.phaseSize : ℕ)) (k : ℤ) (ω : I.Ω) :
    ∑ j : Fin 5, (Gauges.potential hPF hp hMoment hμ I
        (commonRouteLabel I w o b a k ⟨j.val + 1, by omega⟩ ω) ω -
      Gauges.potential hPF hp hMoment hμ I (commonRouteLabel I w o b a k ⟨j.val, by omega⟩ ω) ω) =
      Gauges.potential hPF hp hMoment hμ I (commonRouteLabel I w o b a k 5 ω) ω -
        Gauges.potential hPF hp hMoment hμ I (commonRouteLabel I w o b a k 0 ω) ω := by
  let f : ℕ → ℝ := fun n => if h : n < 6 then
    Gauges.potential hPF hp hMoment hμ I (commonRouteLabel I w o b a k ⟨n, h⟩ ω) ω else 0
  have hf : ∀ j : Fin 5, Gauges.potential hPF hp hMoment hμ I
        (commonRouteLabel I w o b a k ⟨j.val + 1, by omega⟩ ω) ω -
      Gauges.potential hPF hp hMoment hμ I (commonRouteLabel I w o b a k ⟨j.val, by omega⟩ ω) ω =
      f ((j : ℕ) + 1) - f j := by
    intro j
    have h1 : (j : ℕ) + 1 < 6 := by omega
    have h2 : (j : ℕ) < 6 := by omega
    simp only [f, h1, h2, ↓reduceDIte]
  rw [Finset.sum_congr rfl (fun j _ => hf j), fin_sum_telescope 5 f]
  simp only [f, show (5 : ℕ) < 6 by norm_num, show (0 : ℕ) < 6 by norm_num, ↓reduceDIte]
  rfl

/-- **The increment to the far reference.** -/
theorem delta_decomp (I : Run P p S) (w : WorldKey) (o b : Fin 2)
    (a : Fin (I.plan.phaseSize : ℕ)) (m : ℤ) (ω : I.Ω) :
    Gauges.potential hPF hp hMoment hμ I (w, preservedCopy I o b, m, 0) ω -
      Gauges.potential hPF hp hMoment hμ I (phasedReference I w a
        (Gauges.registration I a (w, preservedCopy I o b, m, 0) +
          (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ))) ω) ω =
      P2.rawOccurrenceCost I.f.h (Gauges.environment I w ω)
          (Gauges.road I w (preservedCopy I o b) ω)
          (cutParameter (Gauges.road I w (preservedCopy I o b) ω) ((m - commonLag I : ℤ) : ℝ))
          (cutParameter (Gauges.road I w (preservedCopy I o b) ω) (m : ℝ)) -
        ∑ i ∈ Finset.range (commonLag I),
          pdef hPF hp hMoment hμ I w (preservedCopy I o b) (m - commonLag I + i) ω -
        ∑ j : Fin 5, (Gauges.potential hPF hp hMoment hμ I
            (commonRouteLabel I w o b a m ⟨j.val + 1, by omega⟩ ω) ω -
          Gauges.potential hPF hp hMoment hμ I
            (commonRouteLabel I w o b a m ⟨j.val, by omega⟩ ω) ω) := by
  have hs := span_rawOcc hPF hp hMoment hμ I w (preservedCopy I o b) (m - commonLag I)
    (commonLag I) ω
  rw [show m - (commonLag I : ℤ) + (commonLag I : ℤ) = m by ring] at hs
  rw [route_telescope, hs]
  have h0 : commonRouteLabel I w o b a m 0 ω = (w, preservedCopy I o b, m - commonLag I, 0) := rfl
  have h5 : commonRouteLabel I w o b a m 5 ω = phasedReference I w a
      (Gauges.registration I a (w, preservedCopy I o b, m, 0) +
        (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ))) ω := rfl
  rw [h0, h5]
  ring

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon
