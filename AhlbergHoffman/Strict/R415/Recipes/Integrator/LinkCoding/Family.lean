/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.Cover

/-! # Measurable countable physical coding of the fractional infimum

Each eligible
finite edge list supplies an actual crossing minimizing its compact
fraction variables. Every physical crossing is dominated by one such
crossing. The entire code family need not be finite.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding

theorem constrainedMinimum_ne_top_iff {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f c : C(K, ℝ)) : constrainedMinimum f c ≠ ⊤ ↔ ∃ t, f t = 0 := by
  constructor
  · intro h
    by_contra hn
    exact h (constrainedMinimum_empty f c hn)
  · intro ht
    obtain ⟨t, _, h, _⟩ := constrainedMinimum_attained f c ht
    rw [h]
    exact EReal.coe_ne_top _

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}

open AhlbergHoffman.Strict.R415.Integrator

/-- A finite edge list is eligible exactly when some fractions form a crossing. -/
def eligible (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) (q : Code) : Prop :=
  ∃ t : Fractions q, constraint I w j row q ω t = 0

theorem measurableSet_eligible (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (q : Code) :
    MeasurableSet {ω | eligible I w j row ω q} := by
  have hm : Measurable (fun ω => constrainedMinimum (constraint I w j row q ω)
      (0 : C(Fractions q, ℝ))) :=
    measurable_constrainedMinimum_family _ _ (measurable_constraint I w j row q) (fun _ => measurable_const)
  have he : {ω | eligible I w j row ω q} =
      {ω | constrainedMinimum (constraint I w j row q ω) (0 : C(Fractions q, ℝ)) ≠ ⊤} := by
    ext ω
    exact (constrainedMinimum_ne_top_iff _ _).symm
  rw [he]
  exact (measurableSet_eq_fun hm measurable_const).compl

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- Exact minimum of the fraction variables for one finite edge list. -/
def value (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (q : Code) (ω : I.Ω) : ℝ :=
  (constrainedMinimum (constraint I w j row q ω) (costMap hPF hp hMoment hμ I w j row q ω)).toReal

theorem measurable_value (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (q : Code) :
    Measurable (value hPF hp hMoment hμ I w j row q) :=
  measurable_ereal_toReal.comp (measurable_codeMinimum hPF hp hMoment hμ I w j row q)

/-- Fraction minimizer for an eligible code. Only its cost is used below. -/
def optimizer (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (q : {q // eligible I w j row ω q}) : Fractions q.val :=
  Classical.choose (constrainedMinimum_attained (constraint I w j row q.val ω)
    (costMap hPF hp hMoment hμ I w j row q.val ω) q.property)

theorem optimizer_spec (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (q : {q // eligible I w j row ω q}) :
    constraint I w j row q.val ω (optimizer hPF hp hMoment hμ I w j row ω q) = 0 ∧
      value hPF hp hMoment hμ I w j row q.val ω =
        objective hPF hp hMoment hμ I w j row q.val ω (optimizer hPF hp hMoment hμ I w j row ω q) ∧
      ∀ t, constraint I w j row q.val ω t = 0 →
        value hPF hp hMoment hμ I w j row q.val ω ≤ objective hPF hp hMoment hμ I w j row q.val ω t := by
  have h := Classical.choose_spec (constrainedMinimum_attained (constraint I w j row q.val ω)
    (costMap hPF hp hMoment hμ I w j row q.val ω) q.property)
  have he : value hPF hp hMoment hμ I w j row q.val ω =
      objective hPF hp hMoment hμ I w j row q.val ω (optimizer hPF hp hMoment hμ I w j row ω q) := by
    unfold value
    rw [h.2.1, EReal.toReal_coe]
    rfl
  exact ⟨h.1, he, fun t ht => he.trans_le (h.2.2 t ht)⟩

/-- Every eligible code is realized by an actual fractional crossing. -/
def realizeCode (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (q : {q // eligible I w j row ω q}) : Links.Crossing I w j row ω :=
  crossing I w j row ω q.val (optimizer hPF hp hMoment hμ I w j row ω q)
    ((constraint_eq_zero_iff _ _ _ _ _ _ _).mp (optimizer_spec hPF hp hMoment hμ I w j row ω q).1)

theorem value_eq_cost_realizeCode (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (q : {q // eligible I w j row ω q}) :
    value hPF hp hMoment hμ I w j row q.val ω =
      Links.cost hPF hp hMoment hμ I w j row ω (realizeCode hPF hp hMoment hμ I w j row ω q) :=
  (optimizer_spec hPF hp hMoment hμ I w j row ω q).2.1.trans
    (objective_eq_cost hPF hp hMoment hμ I w j row ω q.val _ _)

theorem cover (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (c : Links.Crossing I w j row ω) :
    ∃ q : {q // eligible I w j row ω q}, value hPF hp hMoment hμ I w j row q.val ω ≤
      Links.cost hPF hp hMoment hμ I w j row ω c := by
  let q : {q // eligible I w j row ω q} :=
    ⟨codeOfCrossing c, fractionsOfCrossing c, constraint_codeOfCrossing c⟩
  refine ⟨q, ?_⟩
  exact ((optimizer_spec hPF hp hMoment hμ I w j row ω q).2.2 _ (constraint_codeOfCrossing c)).trans_eq
    (objective_codeOfCrossing hPF hp hMoment hμ c)

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding
