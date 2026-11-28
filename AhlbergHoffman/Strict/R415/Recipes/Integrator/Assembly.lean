/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Integrability

/-! # Recipe identifications and the H2 moment inputs

`templateOrientation_primaryLink` identifies the orientation of the primary link templates.
`linkMoments_of_bounds` is conditional: its negative-link moment and baseline-positive inputs
are hypotheses.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator

open AhlbergHoffman.Strict.R415.Integrator

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

omit hPF hp hMoment hμ in
/-- The chosen finite index selects the requested orientation once both
primary representatives are present. No equality of random laws is used. -/
theorem templateOrientation_primaryLink (I : Run P p S) (h : 2 ≤ (I.plan.links : ℕ)) (o : Fin 2) :
    Links.templateOrientation I (Links.primaryLink I o) = o := by
  apply Fin.ext
  change (o.val % (I.plan.links : ℕ)) % 2 = o.val
  rw [Nat.mod_eq_of_lt (o.isLt.trans_le h), Nat.mod_eq_of_lt o.isLt]

omit hPF hp hMoment hμ in
/-- CONDITIONAL moment accounting for H2. The negative moments and primary
baseline-positive estimates must be supplied by their source proofs; only
the final inequality on A is numeric. The full H5 theorem is not assumed.
This lemma does not discharge either source input. -/
theorem linkMoments_of_bounds (I : Run P p S) (v : Fields I) (CN : ℝ)
    (hX : ∀ a, Measurable (v.X a 0))
    (hneg : ∀ a, Integrable (fun ω => max (-(v.X a 0 ω / I.β)) 0) (I.Q F))
    (hneg_mean : ∀ a, (∫ ω, max (-(v.X a 0 ω / I.β)) 0 ∂I.Q F) ≤ CN)
    (hb : ∀ o, Measurable (v.baseline o 0)) (he : ∀ o, Measurable (v.error o 0))
    (hbase : ∀ o, Integrable (v.baseline o 0) (I.Q F))
    (hbase_mean : ∀ o, (∫ ω, max (v.baseline o 0 ω) 0 ∂I.Q F) ≤ I.constants.C₀)
    (hA : (I.plan.links : ℝ) * CN + 2 * I.constants.C₀ ≤ I.plan.A) :
    LinkMoments (F := F) v := by
  have hmeas (o : Fin 2) : Measurable (v.positivePrimary o) := by
    unfold Fields.positivePrimary Fields.Z
    exact ((hb o).min (((hX (v.primaryLink o)).div_const I.β).add (he o))).max measurable_const
  have hdom (o : Fin 2) (ω : I.Ω) : v.positivePrimary o ω ≤ max (v.baseline o 0 ω) 0 :=
    max_le_max (min_le_left _ _) le_rfl
  have hint (o : Fin 2) : Integrable (v.positivePrimary o) (I.Q F) := by
    apply ((hbase o).sup (integrable_const 0)).mono' (hmeas o).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact hdom o ω)
  have hmean (o : Fin 2) : (∫ ω, v.positivePrimary o ω ∂I.Q F) ≤ I.constants.C₀ :=
    (integral_mono (hint o) ((hbase o).sup (integrable_const 0)) (hdom o)).trans (hbase_mean o)
  refine ⟨hX, hneg, hmeas, hint, ?_⟩
  have hn := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hneg_mean a)
  have hz := Finset.sum_le_sum (fun o (_ : o ∈ Finset.univ) => hmean o)
  have hsum : (∑ a, ∫ ω, max (-(v.X a 0 ω / I.β)) 0 ∂I.Q F) +
        (∑ o, ∫ ω, v.positivePrimary o ω ∂I.Q F) ≤
        (I.plan.links : ℝ) * CN + 2 * I.constants.C₀ := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] using add_le_add hn hz
  exact hsum.trans hA

end AhlbergHoffman.Strict.R415.Recipes.Integrator
