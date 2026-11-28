/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.ExcA.Selection
public import AhlbergHoffman.Bigeo.Part1.Obligations.Charts
public import AhlbergHoffman.Bigeo.Part1.Meas.Busemann

/-!
# Borel relations for pairs of rays with the same label

Restrict labels to rational intervals of the chart coordinate. Unique projected values
have measurable versions; clipping those versions to the chart gives total chart-valued maps.
-/

@[expose] public section

namespace AhlbergHoffman.Bigeo.Part1
open MeasureTheory Set

abbrev BranchWitness := (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ)
abbrev BranchSpace := Config × ((Plane →L[ℝ] ℝ) × BranchWitness)

def branchRelation {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀)
    (w a b : ℤ × ℤ) (l u : ℚ) : Set BranchSpace :=
  {p | p.2.1 ∈ J.arc ∧ (l : ℝ) < J.r p.2.1 ∧ J.r p.2.1 < u ∧
    p.2.2.1 ∈ rays p.1 w ∧ p.2.2.2 ∈ rays p.1 w ∧
    p.2.2.1 1 = a ∧ p.2.2.2 1 = b ∧
    BusemannLinearTo p.1 p.2.2.1 p.2.1 ∧ BusemannLinearTo p.1 p.2.2.2 p.2.1}

theorem measurableSet_branch_rays (w a b : ℤ × ℤ) :
    MeasurableSet {p : BranchSpace | p.2.2.1 ∈ rays p.1 w ∧ p.2.2.2 ∈ rays p.1 w ∧
      p.2.2.1 1 = a ∧ p.2.2.2 1 = b} := by
  have hg : Measurable (fun p : BranchSpace => p.2.2.1) := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hh : Measurable (fun p : BranchSpace => p.2.2.2) := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hrg : MeasurableSet {p : BranchSpace | p.2.2.1 ∈ rays p.1 w} :=
    (measurableSet_eq_fun ((measurable_pi_apply 0).comp hg) measurable_const).inter
      (measurableSet_isRay.preimage (measurable_fst.prodMk hg))
  have hrh : MeasurableSet {p : BranchSpace | p.2.2.2 ∈ rays p.1 w} :=
    (measurableSet_eq_fun ((measurable_pi_apply 0).comp hh) measurable_const).inter
      (measurableSet_isRay.preimage (measurable_fst.prodMk hh))
  have h6 : MeasurableSet {p : BranchSpace | p.2.2.1 1 = a} :=
    measurableSet_eq_fun ((measurable_pi_apply 1).comp hg) measurable_const
  have h7 : MeasurableSet {p : BranchSpace | p.2.2.2 1 = b} :=
    measurableSet_eq_fun ((measurable_pi_apply 1).comp hh) measurable_const
  exact hrg.inter (hrh.inter (h6.inter h7))

theorem measurableSet_branch_linear :
    MeasurableSet {p : BranchSpace | BusemannLinearTo p.1 p.2.2.1 p.2.1 ∧
      BusemannLinearTo p.1 p.2.2.2 p.2.1} := by
  have hρ : Measurable (fun p : BranchSpace => p.2.1) := measurable_fst.comp measurable_snd
  have hg : Measurable (fun p : BranchSpace => p.2.2.1) := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hh : Measurable (fun p : BranchSpace => p.2.2.2) := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have h8 : MeasurableSet {p : BranchSpace | BusemannLinearTo p.1 p.2.2.1 p.2.1} :=
    measurableSet_busemannLinearTo.preimage
      (f := fun p : BranchSpace => (p.1, p.2.2.1, p.2.1))
      (measurable_fst.prodMk (hg.prodMk hρ))
  have h9 : MeasurableSet {p : BranchSpace | BusemannLinearTo p.1 p.2.2.2 p.2.1} :=
    measurableSet_busemannLinearTo.preimage
      (f := fun p : BranchSpace => (p.1, p.2.2.2, p.2.1))
      (measurable_fst.prodMk (hh.prodMk hρ))
  exact h8.inter h9

theorem measurableSet_branch_interval {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
    (J : Chart μ D₀) (l u : ℚ) :
    MeasurableSet {p : BranchSpace | p.2.1 ∈ J.arc ∧ (l : ℝ) < J.r p.2.1 ∧ J.r p.2.1 < u} := by
  have hρ : Measurable (fun p : BranchSpace => p.2.1) := measurable_fst.comp measurable_snd
  have hr : Measurable (fun p : BranchSpace => J.r p.2.1) :=
    (ContinuousLinearMap.measurable_apply J.F.e₁).comp hρ
  exact ((isClosed_chart_arc J).measurableSet.preimage hρ).inter
    ((measurableSet_lt measurable_const hr).inter (measurableSet_lt hr measurable_const))

theorem measurableSet_branchRelation {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
    (J : Chart μ D₀) (w a b : ℤ × ℤ) (l u : ℚ) :
    MeasurableSet (branchRelation J w a b l u) := by
  convert (measurableSet_branch_interval J l u).inter
    ((measurableSet_branch_rays w a b).inter measurableSet_branch_linear) using 1
  ext p
  simp only [branchRelation, mem_ofPred_eq, mem_inter_iff, and_assoc]

theorem exists_branch_interval_map (P : Measure Config) [IsProbabilityMeasure P]
    {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀)
    (w a b : ℤ × ℤ) (l u : ℚ) :
    ∃ f : Config → Plane →L[ℝ] ℝ, Measurable f ∧ (∀ ω, f ω ∈ J.arc) ∧
      ∀ᵐ ω ∂P, ∀ ρ, (∃ z, (ω, ρ, z) ∈ branchRelation J w a b l u) →
        (∀ ρ', (∃ z, (ω, ρ', z) ∈ branchRelation J w a b l u) → ρ' = ρ) → f ω = ρ := by
  classical
  obtain ⟨f, hf, hcov⟩ := exists_measurable_unique_projection P (branchRelation J w a b l u)
    (measurableSet_branchRelation J w a b l u) J.ρl
  let s := {ω | f ω ∈ J.arc}
  have hs : MeasurableSet s := (isClosed_chart_arc J).measurableSet.preimage hf
  refine ⟨s.piecewise f (fun _ => J.ρl), hf.piecewise hs measurable_const, ?_, ?_⟩
  · intro ω
    by_cases h : ω ∈ s
    · rw [piecewise_eq_of_mem _ _ _ h]
      exact h
    · simpa only [piecewise_eq_of_notMem _ _ _ h] using J.ρl_mem_arc
  · filter_upwards [hcov] with ω hω ρ hρ hu
    have heq := hω ρ hρ hu
    have hm : f ω ∈ J.arc := by
      rw [heq]
      obtain ⟨z, hz⟩ := hρ
      exact hz.1
    exact (piecewise_eq_of_mem s f (fun _ => J.ρl) hm).trans heq

end AhlbergHoffman.Bigeo.Part1
