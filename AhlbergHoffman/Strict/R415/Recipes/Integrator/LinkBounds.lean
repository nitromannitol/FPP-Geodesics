/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Links
public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Selection

/-! # Finite physical link values and the selected-cost junction

These results are
pointwise for the ACTUAL fractional physical crossing class. Bounded
nominal windows bound the occurrence intervals, including pauses. Forward
wall costs and the physical crossing cost are nonnegative before the
linear correction. This gives a finite lower bound, with no calibration
estimate, tracking event or moment assumption. Consequently the infimum
is never bottom; it is finite precisely when a crossing exists.

Selection is connected to this same infimum, retaining the fractional
class. A first minimum of route codes may be used only after proving its
physical realization and coverage, which is done in the other modules of
this folder.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Links

open Integrator

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- First cut at the lower edge of the nominal endpoint window. -/
def lowerOccurrence (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) : ℝ :=
  cutParameter (wall I w j ω) ((wall I w j ω).1.2 (center I w j row ω) - (I.plan.g.s : ℝ) / 25)

/-- Last cut at its upper edge; this includes the whole terminal pause. -/
def upperOccurrence (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) : ℝ :=
  P1.lastParameter (wall I w j ω) ((wall I w j ω).1.2 (center I w j row ω) + (I.plan.g.s : ℝ) / 25)

theorem Crossing.left_occurrence_bounds {I : Run P p S} {w : WorldKey} {j : ℤ} {row : ℝ} {ω : I.Ω}
    (c : Crossing I w j row ω) :
    lowerOccurrence I w j row ω ≤ c.leftOccurrence ∧ c.leftOccurrence ≤ upperOccurrence I w j row ω := by
  have h := abs_le.mp c.left_window
  exact ⟨(P1.cutParameter_le_iff _ _ _).mpr (by linarith only [h.1]),
    (P1.le_lastParameter_iff _ _ _).mpr (by linarith only [h.2])⟩

theorem Crossing.right_occurrence_bounds {I : Run P p S} {w : WorldKey} {j : ℤ} {row : ℝ} {ω : I.Ω}
    (c : Crossing I w j row ω) :
    lowerOccurrence I w (j + 1) row ω ≤ c.rightOccurrence ∧
      c.rightOccurrence ≤ upperOccurrence I w (j + 1) row ω := by
  have h := abs_le.mp c.right_window
  exact ⟨(P1.cutParameter_le_iff _ _ _).mpr (by linarith only [h.1]),
    (P1.le_lastParameter_iff _ _ _).mpr (by linarith only [h.2])⟩

/-- Forward ordinary wall cost is nonnegative; the displayed linear term
only removes the signed bookkeeping correction. -/
theorem rawOccurrenceCost_add_form_nonneg (h : Plane →L[ℝ] ℝ) (env : Config)
    (R : ParametrizedWalk) {u v : ℝ} (huv : u ≤ v) :
    0 ≤ P2.rawOccurrenceCost h env R u v + h (walkPoint R v - walkPoint R u) := by
  rw [P2.rawOccurrenceCost_eq h env R huv, sub_add_cancel]
  apply Finset.sum_nonneg
  intro k _
  exact mul_nonneg (le_max_left _ _) (NNReal.coe_nonneg _)

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- A finite samplewise lower bound for ALL physical crossings. It need not
be a uniform L1 bound; negative first moments remain a separate source task. -/
def lowerCost (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) : ℝ :=
  P2.rawOccurrenceCost I.f.h (Gauges.environment I w ω) (wall I w j ω)
      (center I w j row ω) (lowerOccurrence I w j row ω) +
    P2.rawOccurrenceCost I.f.h (Gauges.environment I w ω) (wall I w (j + 1) ω)
      (upperOccurrence I w (j + 1) row ω) (center I w (j + 1) row ω) -
    I.f.h (walkPoint (wall I w (j + 1) ω) (upperOccurrence I w (j + 1) row ω) -
      walkPoint (wall I w j ω) (lowerOccurrence I w j row ω)) +
    interpolatedGauge hPF hp hMoment hμ I w j ω (center I w j row ω) -
    interpolatedGauge hPF hp hMoment hμ I w (j + 1) ω (center I w (j + 1) row ω)

theorem lowerCost_le_cost (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (c : Crossing I w j row ω) :
    lowerCost hPF hp hMoment hμ I w j row ω ≤ cost hPF hp hMoment hμ I w j row ω c := by
  let env := Gauges.environment I w ω
  let L := wall I w j ω
  let R := wall I w (j + 1) ω
  let lo := lowerOccurrence I w j row ω
  let hi := upperOccurrence I w (j + 1) row ω
  let cl := center I w j row ω
  let cr := center I w (j + 1) row ω
  have hl := rawOccurrenceCost_add_form_nonneg I.f.h env L c.left_occurrence_bounds.1
  have hr := rawOccurrenceCost_add_form_nonneg I.f.h env R c.right_occurrence_bounds.2
  have hm : 0 ≤ (metricGraphWalkCost env c.path : ℝ) := NNReal.coe_nonneg _
  have hal := P2.rawOccurrenceCost_add I.f.h env L cl lo c.leftOccurrence
  have har := P2.rawOccurrenceCost_add I.f.h env R c.rightOccurrence hi cr
  have hh : I.f.h (walkPoint L c.leftOccurrence - walkPoint L lo) +
      I.f.h (walkPoint R c.rightOccurrence - walkPoint L c.leftOccurrence) +
      I.f.h (walkPoint R hi - walkPoint R c.rightOccurrence) =
        I.f.h (walkPoint R hi - walkPoint L lo) := by
    rw [← map_add, ← map_add]
    congr 1
    abel
  change P2.rawOccurrenceCost I.f.h env L cl lo + P2.rawOccurrenceCost I.f.h env R hi cr -
      I.f.h (walkPoint R hi - walkPoint L lo) +
      interpolatedGauge hPF hp hMoment hμ I w j ω cl -
      interpolatedGauge hPF hp hMoment hμ I w (j + 1) ω cr ≤
    P2.rawOccurrenceCost I.f.h env L cl c.leftOccurrence +
      ((metricGraphWalkCost env c.path : ℝ) -
        I.f.h (walkPoint R c.rightOccurrence - walkPoint L c.leftOccurrence)) +
      P2.rawOccurrenceCost I.f.h env R c.rightOccurrence cr +
      interpolatedGauge hPF hp hMoment hμ I w j ω cl -
      interpolatedGauge hPF hp hMoment hμ I w (j + 1) ω cr
  linarith only [hl, hr, hm, hal, har, hh]

theorem infimum_eq_cost_of_minimum (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (c : Crossing I w j row ω)
    (hc : ∀ d : Crossing I w j row ω, cost hPF hp hMoment hμ I w j row ω c ≤
      cost hPF hp hMoment hμ I w j row ω d) :
    infimum hPF hp hMoment hμ I w j row ω = (cost hPF hp hMoment hμ I w j row ω c : EReal) :=
  le_antisymm (iInf_le _ c) (le_iInf fun d => EReal.coe_le_coe_iff.mpr (hc d))

/-- Exact junction to det8's first-minimum selector. Physical realization
and cost-covering of the FULL fractional class must both be supplied. No
vertex-only or equality-in-law identification is used. -/
theorem toReal_infimum_eq_codeMinimum (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    {T : Type*} [Encodable T] (eligible : T → Prop) (value : T → ℝ)
    (realize : {q // eligible q} → Crossing I w j row ω)
    (hvalue : ∀ q, value q.val = cost hPF hp hMoment hμ I w j row ω (realize q))
    (hcover : ∀ c : Crossing I w j row ω, ∃ q : {q // eligible q},
      value q.val ≤ cost hPF hp hMoment hμ I w j row ω c)
    (q : T) (hq : eligible q)
    (hfirst : Deterministic.Slots.IsFirstMinimum eligible value (some q)) :
    (infimum hPF hp hMoment hμ I w j row ω).toReal = value q := by
  have hmin := (hfirst.2 q rfl).2.1
  have hc (c : Crossing I w j row ω) :
      cost hPF hp hMoment hμ I w j row ω (realize ⟨q, hq⟩) ≤ cost hPF hp hMoment hμ I w j row ω c := by
    obtain ⟨r, hr⟩ := hcover c
    rw [← hvalue]
    exact (hmin r.val r.property).trans hr
  rw [infimum_eq_cost_of_minimum hPF hp hMoment hμ I w j row ω _ hc, EReal.toReal_coe, ← hvalue]

/-- Finitely many eligible canonical route codes give an attained first
minimum. Finiteness is required of the reduced code family, not of all
physical walks, which may contain arbitrarily many zero-cost loops. -/
theorem exists_firstMinimum_of_finite_codes (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    {T : Type*} [Encodable T] (eligible : T → Prop) (value : T → ℝ)
    (realize : {q // eligible q} → Crossing I w j row ω)
    (hvalue : ∀ q, value q.val = cost hPF hp hMoment hμ I w j row ω (realize q))
    (hcover : ∀ c : Crossing I w j row ω, ∃ q : {q // eligible q},
      value q.val ≤ cost hPF hp hMoment hμ I w j row ω c)
    (hfinite : {q | eligible q}.Finite) (hne : Nonempty (Crossing I w j row ω)) :
    ∃ q : {q // eligible q}, Deterministic.Slots.IsFirstMinimum eligible value (some q.val) ∧
      cost hPF hp hMoment hμ I w j row ω (realize q) = (infimum hPF hp hMoment hμ I w j row ω).toReal := by
  obtain ⟨q, hq⟩ := Deterministic.Slots.exists_isFirstMinimum eligible value
    (fun _ _ => hfinite.subset fun _ h => h.1)
  cases q with
  | none =>
    obtain ⟨c⟩ := hne
    obtain ⟨r, _⟩ := hcover c
    exact False.elim ((hq.1.mp rfl) ⟨r.val, r.property⟩)
  | some q =>
    have he := (hq.2 q rfl).1
    refine ⟨⟨q, he⟩, hq, ?_⟩
    have hi := toReal_infimum_eq_codeMinimum hPF hp hMoment hμ I w j row ω eligible value
      realize hvalue hcover q he hq
    exact (hvalue ⟨q, he⟩).symm.trans hi.symm

end Gauged
end AhlbergHoffman.Strict.R415.Recipes.Links
