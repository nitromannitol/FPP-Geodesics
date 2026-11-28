/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Access.Collection.Template
public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Fractional
public import AhlbergHoffman.Strict.MI.AllPairs.Expectation
import Mathlib.Tactic

/-! # The metric lower deficit bounds every forward raw road cost

Every forward road subinterval in the box has `Q_n ≥ −K_n`. If
`q = q₁ + q₂ + q₃` is split at two occurrences, then `−K_n ≤ q₂ ≤ q + 2K_n`, which bounds raw
subinterval costs.

Here `K` is the all-pairs metric lower deficit `allPairsLowerDeficit μ ω n b C₀` of the MI
interface (`MIAllPairsLower`, proved as `miAllPairsLower`); since it is taken over
metric-graph pairs, no edge-weight maximum enters. Proved:
* a road portion between two fractional occurrences is a metric-graph walk with the
  fractional cost (`exists_roadPortionWalk`);
* pathwise, every forward road portion in the box has raw signed cost `≥ −K`
  (`neg_deficit_le_rawOccurrenceCost`), every subinterval of a forward portion in the box has
  `−K ≤ q₂ ≤ q + 2K` and `|q₂| ≤ |q| + 2K` (`rawOccurrenceCost_subinterval`), and `|q| ≤ q + 2K`.
The upper half (period means `E q ≤ β` and the gauge formula) is not an MI
statement and is not treated here.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Access

open _root_.AhlbergHoffman.Strict.R415.Integrator

/-! ### Road portions as metric-graph walks -/

/-- A forward road portion between two fractional occurrences is a metric-graph walk whose
cost is the literal fractional occurrence cost, in every environment. -/
theorem exists_roadPortionWalk (R : ParametrizedWalk) {u t : ℝ} (hut : u ≤ t) :
    ∃ q : MetricGraphWalk (Roads.walkPointGraph R u) (Roads.walkPointGraph R t),
      ∀ env : Config, (metricGraphWalkCost env q : ℝ) =
        Roads.fractionalOccurrenceCost env R u t := by
  by_cases hj : ∃ j : ℤ, u ≤ (j : ℝ) ∧ (j : ℝ) ≤ t
  · obtain ⟨j, hj1, hj2⟩ := hj
    refine ⟨MetricGraph.append (Deterministic.Slots.occurrenceToVertex R u j hj1)
      (Deterministic.Slots.vertexToOccurrence R j t hj2), fun env => ?_⟩
    rw [MetricGraph.walkCost_append, NNReal.coe_add,
      Deterministic.Slots.cost_occurrenceToVertex, Deterministic.Slots.cost_vertexToOccurrence,
      Roads.fractionalOccurrenceCost_eq_primitive env R hj1,
      Roads.fractionalOccurrenceCost_eq_primitive env R hj2,
      Roads.fractionalOccurrenceCost_eq_primitive env R hut]
    ring
  · push Not at hj
    have hk : ⌊t⌋ = ⌊u⌋ := by
      apply le_antisymm
      · refine Int.le_floor.2 ?_
        by_contra h
        push Not at h
        exact absurd (Int.floor_le t) (not_le.2 (hj _ h.le))
      · exact Int.floor_mono hut
    have hu0 : 0 ≤ u - (⌊u⌋ : ℝ) := Roads.occurrenceFraction_nonneg u
    have hu1 : u - (⌊u⌋ : ℝ) ≤ 1 := Roads.occurrenceFraction_le_one u
    have ht0 : 0 ≤ t - (⌊u⌋ : ℝ) := by rw [← hk]; exact Roads.occurrenceFraction_nonneg t
    have ht1 : t - (⌊u⌋ : ℝ) ≤ 1 := by rw [← hk]; exact Roads.occurrenceFraction_le_one t
    let step : MetricGraphStep (Roads.walkPointGraph R u) (Roads.walkPointGraph R t) :=
      ⟨R.1.1 ⌊u⌋, R.1.1 (⌊u⌋ + 1), R.2.1 _, ⟨u - (⌊u⌋ : ℝ), hu0, hu1⟩,
        ⟨t - (⌊u⌋ : ℝ), ht0, ht1⟩, rfl, by
          simp only [Roads.walkPointGraph, walkPoint, hk]⟩
    refine ⟨.cons step (.nil _), fun env => ?_⟩
    simp only [metricGraphWalkCost, add_zero, metricGraphStepCost, step, NNReal.coe_mul,
      coe_nnnorm, Real.norm_eq_abs]
    rw [Roads.fractionalOccurrenceCost_eq_primitive env R hut]
    simp only [Roads.interpolateSequence, Roads.costPrimitive, Roads.integerPrimitive_add_one, hk]
    rw [abs_of_nonneg (by linarith)]
    ring

/-- The metric passage time between the ends of a forward road portion is at most its cost. -/
theorem passageTime_le_fractionalOccurrenceCost (env : Config) (R : ParametrizedWalk) {u t : ℝ}
    (hut : u ≤ t) :
    (metricGraphPassageTime env (Roads.walkPointGraph R u) (Roads.walkPointGraph R t) : ℝ) ≤
      Roads.fractionalOccurrenceCost env R u t := by
  obtain ⟨q, hq⟩ := exists_roadPortionWalk R hut
  rw [← hq env]
  exact_mod_cast MetricGraph.passageTime_le_walkCost env q

/-! ### The lower deficit bounds raw signed costs -/

variable {μ : PlaneNorm}

/-- **Forward raw costs in the box**: a forward road portion whose ends
lie in the box `[-n^b, n^b]²` at `ℓ¹` distance at most `C₀ n` has raw signed cost at least
`−K`, the all-pairs metric lower deficit. -/
theorem neg_deficit_le_rawOccurrenceCost (f : FlatFace μ) (env : Config) (R : ParametrizedWalk)
    {u t : ℝ} (hut : u ≤ t) {n : ℕ} {b C₀ : ℝ}
    (hu : InMetricGraphBox ((n : ℝ) ^ b) (Roads.walkPointGraph R u))
    (ht : InMetricGraphBox ((n : ℝ) ^ b) (Roads.walkPointGraph R t))
    (hd : planeL1 (walkPoint R t - walkPoint R u) ≤ C₀ * n) :
    -allPairsLowerDeficit μ env n b C₀ ≤ P2.rawOccurrenceCost f.h env R u t := by
  let xy : MetricGraphPairs n b C₀ := ⟨(Roads.walkPointGraph R u, Roads.walkPointGraph R t),
    hu, ht, hd⟩
  have h1 : max (μ.1 (walkPoint R t - walkPoint R u) -
      (metricGraphPassageTime env (Roads.walkPointGraph R u) (Roads.walkPointGraph R t) : ℝ)) 0 ≤
      allPairsLowerDeficit μ env n b C₀ :=
    le_ciSup (MetricGraph.bddAbove_pairDeficits μ env n b C₀) xy
  have h2 := passageTime_le_fractionalOccurrenceCost env R hut
  have h3 := f.dominated (walkPoint R t - walkPoint R u)
  have h4 := le_max_left (μ.1 (walkPoint R t - walkPoint R u) -
    (metricGraphPassageTime env (Roads.walkPointGraph R u) (Roads.walkPointGraph R t) : ℝ)) 0
  rw [P2.rawOccurrenceCost_eq f.h env R hut]
  linarith

/-- A forward road portion lies in the box with all its points at mutual `ℓ¹` distance at most
`C₀ n`. -/
def InRoadBox (R : ParametrizedWalk) (u t : ℝ) (n : ℕ) (b C₀ : ℝ) : Prop :=
  (∀ r ∈ Icc u t, InMetricGraphBox ((n : ℝ) ^ b) (Roads.walkPointGraph R r)) ∧
    ∀ r ∈ Icc u t, ∀ r' ∈ Icc u t, planeL1 (walkPoint R r' - walkPoint R r) ≤ C₀ * n

/-- **Subintervals**: splitting a forward portion `q = q₁ + q₂ + q₃` at two
occurrences, `−K ≤ q₂ ≤ q + 2K`, hence `|q₂| ≤ |q| + 2K`. -/
theorem rawOccurrenceCost_subinterval (f : FlatFace μ) (env : Config) (R : ParametrizedWalk)
    {u t : ℝ} {n : ℕ} {b C₀ : ℝ} (hbox : InRoadBox R u t n b C₀) {s s' : ℝ} (hus : u ≤ s)
    (hss : s ≤ s') (hst : s' ≤ t) :
    -allPairsLowerDeficit μ env n b C₀ ≤ P2.rawOccurrenceCost f.h env R s s' ∧
      P2.rawOccurrenceCost f.h env R s s' ≤
        P2.rawOccurrenceCost f.h env R u t + 2 * allPairsLowerDeficit μ env n b C₀ ∧
      |P2.rawOccurrenceCost f.h env R s s'| ≤
        |P2.rawOccurrenceCost f.h env R u t| + 2 * allPairsLowerDeficit μ env n b C₀ := by
  have mem : ∀ r, u ≤ r → r ≤ t → r ∈ Icc u t := fun r h1 h2 => ⟨h1, h2⟩
  have hlow : ∀ a c, u ≤ a → a ≤ c → c ≤ t →
      -allPairsLowerDeficit μ env n b C₀ ≤ P2.rawOccurrenceCost f.h env R a c :=
    fun a c ha hac hc => neg_deficit_le_rawOccurrenceCost f env R hac
      (hbox.1 a (mem a ha (hac.trans hc))) (hbox.1 c (mem c (ha.trans hac) hc))
      (hbox.2 a (mem a ha (hac.trans hc)) c (mem c (ha.trans hac) hc))
  have h1 := hlow s s' hus hss hst
  have h2 := hlow u s le_rfl hus (hss.trans hst)
  have h3 := hlow s' t (hus.trans hss) hst le_rfl
  have hadd1 := P2.rawOccurrenceCost_add f.h env R u s s'
  have hadd2 := P2.rawOccurrenceCost_add f.h env R u s' t
  have hK : 0 ≤ allPairsLowerDeficit μ env n b C₀ := by
    have := hlow u u le_rfl le_rfl (hus.trans (hss.trans hst))
    simp only [P2.rawOccurrenceCost, sub_self] at this
    linarith
  refine ⟨h1, by linarith, ?_⟩
  rw [abs_le]
  constructor
  · have := abs_nonneg (P2.rawOccurrenceCost f.h env R u t)
    linarith
  · have := le_abs_self (P2.rawOccurrenceCost f.h env R u t)
    linarith

/-- If `x ≥ −K` with `K ≥ 0`, then `|x| ≤ x + 2K`. -/
theorem abs_le_add_two_mul_of_neg_le {x K : ℝ} (hK : 0 ≤ K) (h : -K ≤ x) : |x| ≤ x + 2 * K := by
  rw [abs_le]
  constructor <;> linarith

/-! ### The mean of the lower deficit at fixed phases -/

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {S : Schedule μ}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]

end AhlbergHoffman.Strict.R415.Recipes.Access
