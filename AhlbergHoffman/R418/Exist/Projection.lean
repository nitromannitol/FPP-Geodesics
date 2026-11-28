/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Exist.Main
public import AhlbergHoffman.Infra.Analytic

/-!
# The existence proposition: directed rays in the original environment

The existence of a directed ray with a specified root is the
projection of a Borel set in environment times path space: finite geodesicity and eventual
containment in every neighborhood of `S_ρ` are countable tests. Its projection is universally
measurable, and the extension just constructed gives this event marginal probability one.

* `measurableSet_directedRays`: the set of pairs `(ω, g)` with `g ∈ 𝒯_x(S_ρ)` is measurable in
  `Config × (ℕ → ℤ²)` (`isRay_iff` reduces geodesicity to countably many equations);
* `ae_directedRays_nonempty`: almost surely, from every vertex, the original environment has a
  geodesic ray directed in `S_ρ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.R418.Exist

variable {ρ : Plane →L[ℝ] ℝ} {P : Measure Config} {μ : PlaneNorm}

open Classical in
/-- The weight between two vertices, `0` if they are not adjacent. -/
noncomputable def wt (ω : Config) (a b : ℤ × ℤ) : ℝ :=
  if h : grid.Adj a b then (ω ⟨s(a, b), h⟩ : ℝ) else 0

/-- Geodesic rays by countably many tests. -/
theorem isRay_iff (ω : Config) (g : ℕ → ℤ × ℤ) :
    IsRay ω g ↔ (∀ k, grid.Adj (g k) (g (k + 1))) ∧ ∀ i n, (passageTime ω (g i) (g (i + n)) : ℝ) =
      ∑ k ∈ Finset.range n, wt ω (g (i + k)) (g (i + k + 1)) := by
  have hsum : ∀ (hg : ∀ k, grid.Adj (g k) (g (k + 1))) (i n : ℕ),
      (walkCost ω (raySegment g hg i n) : ℝ) =
        ∑ k ∈ Finset.range n, wt ω (g (i + k)) (g (i + k + 1)) := by
    intro hg i n
    rw [walkCost_raySegment]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [wt, hg (i + k)]
  constructor
  · rintro ⟨hg, hgeo⟩
    refine ⟨hg, fun i n => ?_⟩
    rw [← hsum hg, show walkCost ω (raySegment g hg i n) = passageTime ω (g i) (g (i + n)) from
      hgeo i n]
  · rintro ⟨hg, h⟩
    refine ⟨hg, fun i n => ?_⟩
    have := (hsum hg i n).trans (h i n).symm
    exact_mod_cast this

theorem tendsto_cofinite_iff (g : ℕ → ℤ × ℤ) :
    Tendsto g atTop cofinite ↔ ∀ m : ℕ, ∀ᶠ n in atTop, m < Shape.supNorm (g n) := by
  constructor
  · intro h m
    have hfin : {z : ℤ × ℤ | Shape.supNorm z ≤ m}.Finite :=
      (Shape.box m).finite_toSet.subset fun z hz => Shape.mem_box hz
    filter_upwards [h.eventually hfin.compl_mem_cofinite] with n hn
    simpa using hn
  · intro h
    rw [tendsto_def]
    intro s hs
    have hfin : sᶜ.Finite := hs
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ z ∈ sᶜ, Shape.supNorm z ≤ m :=
      ⟨hfin.toFinset.sup Shape.supNorm, fun z hz =>
        Finset.le_sup (f := Shape.supNorm) (hfin.mem_toFinset.2 hz)⟩
    filter_upwards [h m] with n hn
    by_contra hns
    exact absurd (hm _ hns) (not_le.2 hn)

theorem measurable_coord (n : ℕ) :
    Measurable fun p : Config × (ℕ → ℤ × ℤ) => p.2 n :=
  (measurable_pi_apply n).comp measurable_snd

theorem measurableSet_coord_preimage (n : ℕ) (A : Set (ℤ × ℤ)) :
    MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 n ∈ A} :=
  measurable_coord n (MeasurableSet.of_discrete)

/-- The set of pairs `(ω, g)` with `g` a geodesic ray of `ω` from `x` directed in `S_ρ` is
measurable. -/
theorem measurableSet_directedRays (hρ : IsSupporting μ ρ) (x : ℤ × ℤ) :
    MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ directedRays p.1 (contactArc μ ρ) x} := by
  have hT : ∀ i j : ℕ, Measurable fun p : Config × (ℕ → ℤ × ℤ) =>
      (passageTime p.1 (p.2 i) (p.2 j) : ℝ) := by
    intro i j
    have hU : Measurable fun q : Config × ((ℤ × ℤ) × (ℤ × ℤ)) =>
        (passageTime q.1 q.2.1 q.2.2 : ℝ) :=
      measurable_from_prod_countable_left fun v => Shape.measurable_passageTime_real v.1 v.2
    exact hU.comp (measurable_fst.prodMk ((measurable_coord i).prodMk (measurable_coord j)))
  have hwt : ∀ i j : ℕ, Measurable fun p : Config × (ℕ → ℤ × ℤ) => wt p.1 (p.2 i) (p.2 j) := by
    intro i j
    have hU : Measurable fun q : Config × ((ℤ × ℤ) × (ℤ × ℤ)) => wt q.1 q.2.1 q.2.2 := by
      refine measurable_from_prod_countable_left fun v => ?_
      show Measurable fun ω : Config => wt ω v.1 v.2
      by_cases h : grid.Adj v.1 v.2
      · simp only [wt, h, dite_true]
        exact (measurable_pi_apply (⟨s(v.1, v.2), h⟩ : Edge)).coe_nnreal_real
      · simp only [wt, h, dite_false]
        exact measurable_const
    exact hU.comp (measurable_fst.prodMk ((measurable_coord i).prodMk (measurable_coord j)))
  have hset : {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ directedRays p.1 (contactArc μ ρ) x} =
      {p | p.2 0 = x} ∩ ((⋂ k : ℕ, {p | grid.Adj (p.2 k) (p.2 (k + 1))}) ∩
        (⋂ i : ℕ, ⋂ n : ℕ, {p | (passageTime p.1 (p.2 i) (p.2 (i + n)) : ℝ) =
          ∑ k ∈ Finset.range n, wt p.1 (p.2 (i + k)) (p.2 (i + k + 1))}) ∩
        ((⋂ m : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), {p | m < Shape.supNorm (p.2 n)}) ∩
          ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n),
            {p | infDist (unitDir (p.2 n)) (contactArc μ ρ) < 1 / ((k : ℝ) + 1)})) := by
    ext p
    simp only [mem_ofPred_eq, directedRays, rays, mem_inter_iff, mem_iInter, mem_iUnion,
      isDirectedIn_contactArc_iff hρ, isRay_iff, tendsto_cofinite_iff, eventually_atTop]
    constructor
    · rintro ⟨⟨h0, hg, hsum⟩, hcof, hdist⟩
      refine ⟨h0, ⟨hg, hsum⟩, hcof, fun k => ?_⟩
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hdist) (1 / ((k : ℝ) + 1)) (by positivity)
      refine ⟨N, fun n hn => ?_⟩
      have := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg] at this
    · rintro ⟨h0, ⟨hg, hsum⟩, hcof, hdist⟩
      refine ⟨⟨h0, hg, hsum⟩, hcof, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := hdist k
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]
      exact (hN n hn).trans hk
  rw [hset]
  refine (measurableSet_coord_preimage 0 {x}).inter (MeasurableSet.inter (MeasurableSet.inter
    (MeasurableSet.iInter fun k => ?_) (MeasurableSet.iInter fun i => MeasurableSet.iInter
      fun n => measurableSet_eq_fun (hT _ _) (Finset.measurable_sum _ fun k _ => hwt _ _)))
    (MeasurableSet.inter (MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
        measurableSet_coord_preimage n {z | m < Shape.supNorm z})
      (MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
        MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
          measurableSet_coord_preimage n
            {z | infDist (unitDir z) (contactArc μ ρ) < 1 / ((k : ℝ) + 1)})))
  exact ((measurable_coord k).prodMk (measurable_coord (k + 1)))
    (MeasurableSet.of_discrete (s := {q : (ℤ × ℤ) × (ℤ × ℤ) | grid.Adj q.1 q.2}))

/-- **The existence proposition, environment form.** Almost surely the original environment has,
from every vertex, a geodesic ray directed in `S_ρ`. -/
theorem ae_directedRays_nonempty [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (hμ : IsShapeNorm P μ) (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x)
    (hρ : IsSupporting μ ρ) :
    ∀ᵐ ω ∂P, ∀ x, (directedRays ω (contactArc μ ρ) x).Nonempty := by
  obtain ⟨ν, hE, -, hrays, -, hdir⟩ := exist_extension hP hμ hsmooth hρ
  refine ae_all_iff.2 fun x => ?_
  set D := {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ directedRays p.1 (contactArc μ ρ) x} with hD
  set E : Set Config := Prod.fst '' D with hEdef
  have hEnull : NullMeasurableSet E P :=
    nullMeasurableSet_image_fst (measurableSet_directedRays hρ x) P
  have hmem : ∀ᵐ ξ ∂ν, envOf ξ ∈ E := by
    filter_upwards [hrays, hdir] with ξ h1 h2
    exact ⟨(envOf ξ, forwardPath (succX ξ) x), ⟨(h1 x).1, h2 x⟩, rfl⟩
  have hmap : P = ν.map envOf := hE.measurePreserving_factor.map_eq.symm
  have hcompl : P Eᶜ = 0 := by
    rw [hmap, Measure.map_apply₀ hE.measurable_factor.aemeasurable
      (by rw [← hmap]; exact hEnull.compl)]
    exact measure_eq_zero_iff_ae_notMem.2 (by filter_upwards [hmem] with ξ h using fun h' => h' h)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hcompl] with ω hω
  simp only [mem_compl_iff, not_not] at hω
  obtain ⟨⟨ω', g⟩, hg, rfl⟩ := hω
  exact ⟨g, hg⟩

end AhlbergHoffman.R418.Exist
