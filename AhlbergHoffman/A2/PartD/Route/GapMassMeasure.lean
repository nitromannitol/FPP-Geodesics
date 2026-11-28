/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.GapMassSets
public import AhlbergHoffman.A2.PartD.Route.EndOrderMeasurable
public import AhlbergHoffman.A2.PartD.Route.RayMeasurability

/-!
# Cut masses as differences of masses

For a split measure at `u` and rays `E, L, U` with `C(E, L, U)`,
`M[Γ⋆, end U) = M[Γ⋆, end L] + M(L, ·, U)`, and for `E ≠ U` the half-open mass is
`M[Γ⋆, end U) = 1 - M_U[end E] + M[end E]`, where `M_U` is the cut mass for the cut at `U`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

theorem gapMassM_apply (m : ProbabilityMeasure (ℕ → ℤ × ℤ)) (S : Set (ℕ → ℤ × ℤ)) :
    ((m S : ℝ≥0) : ℝ) = ((m : Measure (ℕ → ℤ × ℤ)) S).toReal := by
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact (ENNReal.coe_toReal _).symm

theorem gapMassM_measurableSet_rays (ω : Config) (u : ℤ × ℤ) : MeasurableSet (rays ω u) :=
  (measurableSet_setOf_mem_rays u).preimage (measurable_prodMk_left (x := ω))

theorem gapMassM_measurableSet_ccw (E U : ℕ → ℤ × ℤ) :
    MeasurableSet {g : ℕ → ℤ × ℤ | EndsCCW E g U} := by
  have hf : Measurable fun g : ℕ → ℤ × ℤ => (E, g, U) :=
    measurable_const.prodMk (measurable_id.prodMk measurable_const)
  have := measurableSet_endsCCW.preimage hf
  exact this

theorem gapMassM_measurableSet_coalesce (E : ℕ → ℤ × ℤ) :
    MeasurableSet {g : ℕ → ℤ × ℤ | Coalesce g E} := by
  have hf : Measurable fun g : ℕ → ℤ × ℤ => (g, E) :=
    measurable_id.prodMk measurable_const
  have := measurableSet_coalesce.preimage hf
  exact this

theorem gapMassM_measurableSet_endsLE (E L : ℕ → ℤ × ℤ) :
    MeasurableSet {g : ℕ → ℤ × ℤ | EndsLE E g L} := by
  have h1 : MeasurableSet {g : ℕ → ℤ × ℤ | Coalesce g L} := gapMassM_measurableSet_coalesce L
  have h2 : MeasurableSet {g : ℕ → ℤ × ℤ | Coalesce g E} := gapMassM_measurableSet_coalesce E
  have h3 : MeasurableSet {g : ℕ → ℤ × ℤ | EndsCCW E g L} := gapMassM_measurableSet_ccw E L
  exact h1.union (h2.union h3)

/-- `M[Γ⋆, end U) = M[Γ⋆, end L] + M(L, ·, U)`. -/
theorem gapMassM_cutMassLT_eq_add {ω : Config} (hω : IsMetricConfig ω) {u : ℤ × ℤ}
    (m : ProbabilityMeasure (ℕ → ℤ × ℤ)) {E L U : ℕ → ℤ × ℤ} (hE : E ∈ rays ω u)
    (hL : L ∈ rays ω u) (hU : U ∈ rays ω u) (hELU : EndsCCW E L U) :
    cutMassLT m ω u E U =
      cutMass m ω u E L + ((m {g | g ∈ rays ω u ∧ EndsCCW L g U} : ℝ≥0) : ℝ) := by
  unfold cutMassLT cutMass
  rw [gapMassM_apply, gapMassM_apply, gapMassM_apply]
  have hS : {g | g ∈ rays ω u ∧ EndsLT E g U} =
      {g | g ∈ rays ω u ∧ EndsLE E g L} ∪ {g | g ∈ rays ω u ∧ EndsCCW L g U} := by
    ext g
    simp only [mem_ofPred_eq, mem_union]
    constructor
    · rintro ⟨hg, h⟩
      rcases (gapMassSets_lt_iff hω hE hL hU hg hELU).1 h with h | h
      · exact Or.inl ⟨hg, h⟩
      · exact Or.inr ⟨hg, h⟩
    · rintro (⟨hg, h⟩ | ⟨hg, h⟩)
      · exact ⟨hg, (gapMassSets_lt_iff hω hE hL hU hg hELU).2 (Or.inl h)⟩
      · exact ⟨hg, (gapMassSets_lt_iff hω hE hL hU hg hELU).2 (Or.inr h)⟩
  have hdisj : Disjoint {g | g ∈ rays ω u ∧ EndsLE E g L} {g | g ∈ rays ω u ∧ EndsCCW L g U} := by
    rw [Set.disjoint_left]
    rintro g ⟨hg, h1⟩ ⟨-, h2⟩
    exact gapMassSets_le_ccw_false hω hE hL hg hELU h1 h2
  have hmeas : MeasurableSet {g | g ∈ rays ω u ∧ EndsCCW L g U} :=
    (gapMassM_measurableSet_rays ω u).inter (gapMassM_measurableSet_ccw L U)
  rw [hS, measure_union hdisj hmeas, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

/-- `M[Γ⋆, end U) = 1 - M_U[end E] + M[end E]` for `U ≠ E`, with `M_U` the cut mass for the cut at `U`. -/
theorem gapMassM_cutMassLT_eq_sub {ω : Config} (hω : IsMetricConfig ω) {u : ℤ × ℤ}
    {m : ProbabilityMeasure (ℕ → ℤ × ℤ)} (hm : IsSplitMeasure ω u m) {E U : ℕ → ℤ × ℤ}
    (hE : E ∈ rays ω u) (hU : U ∈ rays ω u) (hUE : U ≠ E) :
    cutMassLT m ω u E U = 1 - cutMass m ω u U E + cutMass m ω u E E := by
  unfold cutMassLT cutMass
  rw [gapMassM_apply, gapMassM_apply, gapMassM_apply]
  set μ : Measure (ℕ → ℤ × ℤ) := (m : Measure (ℕ → ℤ × ℤ)) with hμ
  have hR := gapMassM_measurableSet_rays ω u
  have hμR : μ (rays ω u) = 1 := (prob_compl_eq_zero_iff hR).1 hm.2.1
  have hB : MeasurableSet {g | g ∈ rays ω u ∧ EndsLE U g E} :=
    hR.inter (gapMassM_measurableSet_endsLE U E)
  have hC : MeasurableSet {g | g ∈ rays ω u ∧ EndsLE E g E} :=
    hR.inter (gapMassM_measurableSet_endsLE E E)
  have hCB : {g | g ∈ rays ω u ∧ EndsLE E g E} ⊆ {g | g ∈ rays ω u ∧ EndsLE U g E} := by
    rintro g ⟨hg, h⟩
    refine ⟨hg, Or.inl ?_⟩
    rcases h with h | h | h
    · exact h
    · exact h
    · exact absurd h (gapMassEnds_not_left_right _ _)
  set T : Set (ℕ → ℤ × ℤ) := {g | g ∈ rays ω u ∧ EndsLE U g E} \ {g | g ∈ rays ω u ∧ EndsLE E g E}
    with hT
  have hTm : MeasurableSet T := hB.diff hC
  have hTR : T ⊆ rays ω u := fun g hg => hg.1.1
  have hA : {g | g ∈ rays ω u ∧ EndsLT E g U} = rays ω u \ T := by
    ext g
    constructor
    · rintro ⟨hg, h⟩
      refine ⟨hg, fun hh => ?_⟩
      have := (gapMassSets_lt_iff_compl hω hE hU hg hUE).1 h
      exact this ⟨hh.1.2, fun h' => hh.2 ⟨hg, h'⟩⟩
    · rintro ⟨hg, h⟩
      refine ⟨hg, (gapMassSets_lt_iff_compl hω hE hU hg hUE).2 ?_⟩
      rintro ⟨h1, h2⟩
      exact h ⟨⟨hg, h1⟩, fun hh => h2 hh.2⟩
  have hAr : μ.real {g | g ∈ rays ω u ∧ EndsLT E g U} = 1 - μ.real T := by
    rw [hA, measureReal_sdiff hTR hTm, show μ.real (rays ω u) = 1 by simp [Measure.real, hμR]]
  have hTr : μ.real T = μ.real {g | g ∈ rays ω u ∧ EndsLE U g E} -
      μ.real {g | g ∈ rays ω u ∧ EndsLE E g E} := measureReal_sdiff hCB hC
  simp only [Measure.real] at hAr hTr
  rw [hAr, hTr]
  ring

end AhlbergHoffman.A2.PartD
