/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.Objective

/-! # Coverage of every fractional physical crossing

Encoding keeps the
original occurrence indices, every edge traversal and every fraction.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}

open AhlbergHoffman.Strict.R415.Integrator

def codeOfCrossing {I : Run P p S} {w : WorldKey} {j : ℤ} {row : ℝ} {ω : I.Ω}
    (c : Links.Crossing I w j row ω) : Code :=
  (⌊c.leftOccurrence⌋, ⌊c.rightOccurrence⌋,
    ⟨(describe c.path).length, fun i => ((describe c.path).get i).1⟩)

def fractionsOfCrossing {I : Run P p S} {w : WorldKey} {j : ℤ} {row : ℝ} {ω : I.Ω}
    (c : Links.Crossing I w j row ω) : Fractions (codeOfCrossing c) :=
  (⟨c.leftOccurrence - (⌊c.leftOccurrence⌋ : ℤ), Roads.occurrenceFraction_nonneg _,
      Roads.occurrenceFraction_le_one _⟩,
    ⟨c.rightOccurrence - (⌊c.rightOccurrence⌋ : ℤ), Roads.occurrenceFraction_nonneg _,
      Roads.occurrenceFraction_le_one _⟩,
    fun i => ((describe c.path).get i).2)

theorem leftOccurrence_codeOfCrossing {I : Run P p S} {w : WorldKey} {j : ℤ} {row : ℝ} {ω : I.Ω}
    (c : Links.Crossing I w j row ω) :
    leftOccurrence (codeOfCrossing c) (fractionsOfCrossing c) = c.leftOccurrence := by
  dsimp only [leftOccurrence, codeOfCrossing, fractionsOfCrossing]
  ring

theorem rightOccurrence_codeOfCrossing {I : Run P p S} {w : WorldKey} {j : ℤ} {row : ℝ} {ω : I.Ω}
    (c : Links.Crossing I w j row ω) :
    rightOccurrence (codeOfCrossing c) (fractionsOfCrossing c) = c.rightOccurrence := by
  dsimp only [rightOccurrence, codeOfCrossing, fractionsOfCrossing]
  ring

theorem steps_codeOfCrossing {I : Run P p S} {w : WorldKey} {j : ℤ} {row : ℝ} {ω : I.Ω}
    (c : Links.Crossing I w j row ω) :
    steps (codeOfCrossing c) (fractionsOfCrossing c) = describe c.path := by
  exact List.ofFn_get (describe c.path)

theorem admissibleState_of_crossing {I : Run P p S} {w : WorldKey} {j : ℤ} {row : ℝ} {ω : I.Ω}
    (c : Links.Crossing I w j row ω) {n : ℕ} (v : Fin n → Plane × Plane)
    (he : List.ofFn v = Links.segments c.path) :
    AdmissibleState I w j row
      (((Links.wall I w j ω).1.2 c.leftOccurrence - (Links.wall I w j ω).1.2 (Links.center I w j row ω),
        (Links.wall I w (j + 1) ω).1.2 c.rightOccurrence - (Links.wall I w (j + 1) ω).1.2 (Links.center I w (j + 1) row ω)),
        (walkPoint (Links.wall I w j ω) c.leftOccurrence,
          walkPoint (Links.wall I w (j + 1) ω) c.rightOccurrence), v) := by
  have hn : n = (Links.segments c.path).length := by
    simpa only [List.length_ofFn] using congrArg List.length he
  have hv (i : Fin n) : v i = (Links.segments c.path).get (Fin.cast hn i) :=
    (get_eq_ofFn he.symm (Fin.cast hn i)).symm
  have hj : Joined (walkPoint (Links.wall I w j ω) c.leftOccurrence)
      (walkPoint (Links.wall I w (j + 1) ω) c.rightOccurrence) (List.ofFn v) := by
    rw [he, ← segments_describe c.path]
    exact (joined_iff_compatible _).mpr (compatible_describe c.path)
  refine ⟨c.left_window, c.right_window, hj, c.endpoint_band, c.endpoint_strip,
    c.endpoint_drawdown, ?_, ?_, ?_⟩
  · intro i θ
    change |(Links.coordinates I w (Links.segmentPoint (v i) θ)).2 - row| ≤ _
    rw [hv]
    exact c.band (Fin.cast hn i) θ
  · intro i θ
    change (Links.columnCoordinate I w j) * (1 - (I.plan.g.s : ℝ)^2) - (I.plan.g.s : ℝ) / 20 ≤
      (Links.coordinates I w (Links.segmentPoint (v i) θ)).1 ∧
      (Links.coordinates I w (Links.segmentPoint (v i) θ)).1 ≤
        ((Links.columnCoordinate I w j) + 1) * (1 - (I.plan.g.s : ℝ)^2) + (I.plan.g.s : ℝ) / 20
    rw [hv]
    exact c.strip (Fin.cast hn i) θ
  · intro i k θ φ hik
    change (Links.coordinates I w (Links.segmentPoint (v i) θ)).1 - _ ≤
      (Links.coordinates I w (Links.segmentPoint (v k) φ)).1
    rw [hv, hv]
    exact c.drawdown (Fin.cast hn i) (Fin.cast hn k) θ φ
      (hik.imp id (fun h => ⟨congrArg (Fin.cast hn) h.1, h.2⟩))

theorem constraint_codeOfCrossing {I : Run P p S} {w : WorldKey} {j : ℤ} {row : ℝ} {ω : I.Ω}
    (c : Links.Crossing I w j row ω) :
    constraint I w j row (codeOfCrossing c) ω (fractionsOfCrossing c) = 0 := by
  apply (constraint_eq_zero_iff _ _ _ _ _ _ _).mpr
  have he : List.ofFn (state I w j row ω (codeOfCrossing c) (fractionsOfCrossing c)).2.2 =
      Links.segments c.path := by
    rw [← stateSegments, stateSegments_state, steps_codeOfCrossing, segments_describe]
  have h := admissibleState_of_crossing c _ he
  simpa only [state, leftOccurrence_codeOfCrossing, rightOccurrence_codeOfCrossing] using h

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem objective_codeOfCrossing {I : Run P p S} {w : WorldKey} {j : ℤ} {row : ℝ} {ω : I.Ω}
    (c : Links.Crossing I w j row ω) :
    objective hPF hp hMoment hμ I w j row (codeOfCrossing c) ω (fractionsOfCrossing c) =
      Links.cost hPF hp hMoment hμ I w j row ω c := by
  simp only [objective, Links.cost, leftOccurrence_codeOfCrossing,
    rightOccurrence_codeOfCrossing, steps_codeOfCrossing, cost_describe]

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding
