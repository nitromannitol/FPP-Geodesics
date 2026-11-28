/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.Codes

/-! # Physical realization of feasible compact route data

The reconstructed
crossing has exactly the stored traversal order and physical cost.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}

open AhlbergHoffman.Strict.R415.Integrator

theorem compatible_of_admissible (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (q : Code) (t : Fractions q)
    (h : AdmissibleState I w j row (state I w j row ω q t)) :
    Compatible (Roads.walkPointGraph (Links.wall I w j ω) (leftOccurrence q t))
      (Roads.walkPointGraph (Links.wall I w (j + 1) ω) (rightOccurrence q t)) (steps q t) := by
  apply (joined_iff_compatible _).mp
  rw [← stateSegments_state I w j row ω q t]
  exact h.2.2.1

def crossing (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (q : Code) (t : Fractions q)
    (h : AdmissibleState I w j row (state I w j row ω q t)) : Links.Crossing I w j row ω := by
  let r := realize (steps q t) (compatible_of_admissible I w j row ω q t h)
  have he : Links.segments r = List.ofFn (state I w j row ω q t).2.2 := by
    rw [segments_realize, ← stateSegments_state I w j row ω q t]
    rfl
  refine {
    leftOccurrence := leftOccurrence q t
    rightOccurrence := rightOccurrence q t
    left_window := h.1
    right_window := h.2.1
    path := r
    endpoint_band := h.2.2.2.1
    endpoint_strip := h.2.2.2.2.1
    endpoint_drawdown := h.2.2.2.2.2.1
    band := ?_
    strip := ?_
    drawdown := ?_
  }
  · intro i θ
    have hi : (Links.segments r).length = q.2.2.1 := by rw [he, List.length_ofFn]
    have hb := h.2.2.2.2.2.2.1 (Fin.cast hi i) θ
    rw [get_eq_ofFn he i]
    exact hb
  · intro i θ
    have hi : (Links.segments r).length = q.2.2.1 := by rw [he, List.length_ofFn]
    have hs := h.2.2.2.2.2.2.2.1 (Fin.cast hi i) θ
    rw [get_eq_ofFn he i]
    exact hs
  · intro i k θ φ hik
    have hi : (Links.segments r).length = q.2.2.1 := by rw [he, List.length_ofFn]
    have ho : ((Fin.cast hi i).val < (Fin.cast hi k).val ∨
        (Fin.cast hi i = Fin.cast hi k ∧ θ ≤ φ)) :=
      hik.imp id (fun h => ⟨congrArg (Fin.cast hi) h.1, h.2⟩)
    have hd := h.2.2.2.2.2.2.2.2 (Fin.cast hi i) (Fin.cast hi k) θ φ ho
    rw [get_eq_ofFn he i, get_eq_ofFn he k]
    exact hd

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The original physical objective evaluated on the compact route fractions. -/
def objective (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (q : Code)
    (ω : I.Ω) (t : Fractions q) : ℝ :=
  P2.rawOccurrenceCost I.f.h (Gauges.environment I w ω) (Links.wall I w j ω)
      (Links.center I w j row ω) (leftOccurrence q t) +
    ((((steps q t).map (fun s => s.cost (Gauges.environment I w ω))).sum : ℝ≥0) -
      I.f.h (walkPoint (Links.wall I w (j + 1) ω) (rightOccurrence q t) -
        walkPoint (Links.wall I w j ω) (leftOccurrence q t))) +
    P2.rawOccurrenceCost I.f.h (Gauges.environment I w ω) (Links.wall I w (j + 1) ω)
      (rightOccurrence q t) (Links.center I w (j + 1) row ω) +
    Links.interpolatedGauge hPF hp hMoment hμ I w j ω (Links.center I w j row ω) -
    Links.interpolatedGauge hPF hp hMoment hμ I w (j + 1) ω (Links.center I w (j + 1) row ω)

theorem objective_eq_cost (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (q : Code) (t : Fractions q) (h : AdmissibleState I w j row (state I w j row ω q t)) :
    objective hPF hp hMoment hμ I w j row q ω t =
      Links.cost hPF hp hMoment hμ I w j row ω (crossing I w j row ω q t h) := by
  unfold objective Links.cost crossing
  rw [cost_realize]

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding
