/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.ModificationAuxPath
public import AhlbergHoffman.A2.PartA.References.ModificationAuxMeasure

/-! # Joint finite-target laws at a common level -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA.Modification

open R418.Exist

local notation "X" => Xsp

/-- Recompute the two finite-target states at exactly the same level. -/
noncomputable def pairState (r : Plane →L[ℝ] ℝ) (q : ℝ × (Config × Config)) : X × X :=
  (Ξ r q.1 q.2.1, Ξ r q.1 q.2.2)

theorem measurable_pairState (r : Plane →L[ℝ] ℝ) : Measurable (pairState r) :=
  (measurable_Ξ.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    (measurable_Ξ.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

/-- The coupled averaged finite-target law. -/
noncomputable def pairLaw (r : Plane →L[ℝ] ℝ) (A : Measure (Config × Config))
    [IsProbabilityMeasure A] (n : ℕ) : ProbabilityMeasure (X × X) :=
  ⟨((unif (n + 1)).prod A).map (pairState r),
    (Measure.isProbabilityMeasure_map_iff (measurable_pairState r).aemeasurable).2 inferInstance⟩

theorem pairLaw_fst (r : Plane →L[ℝ] ℝ) (A : Measure (Config × Config))
    [IsProbabilityMeasure A] (n : ℕ) :
    (pairLaw r A n : Measure (X × X)).map Prod.fst = lawN r (A.map Prod.fst) n := by
  change (((unif (n + 1)).prod A).map (pairState r)).map Prod.fst = _
  rw [Measure.map_map measurable_fst (measurable_pairState r), lawN]
  conv_rhs =>
    rw [← Measure.map_id (μ := unif (n + 1)),
      Measure.map_prod_map _ _ measurable_id measurable_fst,
      Measure.map_map measurable_Ξ (measurable_id.prodMap measurable_fst)]
  rfl

theorem pairLaw_snd (r : Plane →L[ℝ] ℝ) (A : Measure (Config × Config))
    [IsProbabilityMeasure A] (n : ℕ) :
    (pairLaw r A n : Measure (X × X)).map Prod.snd = lawN r (A.map Prod.snd) n := by
  change (((unif (n + 1)).prod A).map (pairState r)).map Prod.snd = _
  rw [Measure.map_map measurable_snd (measurable_pairState r), lawN]
  conv_rhs =>
    rw [← Measure.map_id (μ := unif (n + 1)),
      Measure.map_prod_map _ _ measurable_id measurable_snd,
      Measure.map_map measurable_Ξ (measurable_id.prodMap measurable_snd)]
  rfl

theorem lawN_mono_smul (r : Plane →L[ℝ] ℝ) {P Q : Measure Config}
    [SFinite P] [SFinite Q] (c : ℝ≥0) (h : Q ≤ c • P) (n : ℕ) : lawN r Q n ≤ c • lawN r P n := by
  unfold lawN
  have hprod := Measure.prod_mono (le_refl (unif (n + 1))) h
  have hmap := Measure.map_mono hprod (measurable_Ξ (ρ := r))
  refine hmap.trans_eq ?_
  rw [Measure.prod_smul_right c]
  exact Measure.map_smul c (μ := (unif (n + 1)).prod P)
    (f := fun p => Ξ r p.1 p.2) (measurable_Ξ (ρ := r)).aemeasurable

theorem isTightMeasureSet_lawPM (r : Plane →L[ℝ] ℝ) (hr : r ≠ 0)
    (P : Measure Config) [IsProbabilityMeasure P] (φ : ℕ → ℕ) :
    IsTightMeasureSet (range fun n => (lawPM r P (φ n) : Measure X)) := by
  apply WeakLimit.isTightMeasureSet_pi
  intro i ε hε
  obtain ⟨K, hK, hKN⟩ := lawN_tight (P := P) hr i ε hε
  refine ⟨K, hK, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact hKN (φ n)

/-- Marginal domination at the environment level holds with the same constant
for the full recomputed finite-target state. -/
theorem pairLaw_marginal_bounds (r : Plane →L[ℝ] ℝ)
    (A : Measure (Config × Config)) [IsProbabilityMeasure A]
    (P : Measure Config) [IsProbabilityMeasure P] (a b : ℝ≥0)
    (hfst : A.map Prod.fst ≤ a • P) (hsnd : A.map Prod.snd ≤ b • P) (n : ℕ) :
    (pairLaw r A n : Measure (X × X)).map Prod.fst ≤ a • lawN r P n ∧
      (pairLaw r A n : Measure (X × X)).map Prod.snd ≤ b • lawN r P n := by
  rw [pairLaw_fst, pairLaw_snd]
  exact ⟨lawN_mono_smul r a hfst n, lawN_mono_smul r b hsnd n⟩

end AhlbergHoffman.A2.PartA.Modification
