/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.NonAffine.MixtureLimit.ShiftBound

/-!
# Mixture limits are stationary with marginal `P`

The probability of the mixtures and the convergence of their `Ω`-marginals are taken as
the hypotheses `h117`, `h118` of the `_of` form.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

/-- The mixtures are probability measures, as a hypothesis. -/
def MixtureProbStmt : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (N : ℕ) {S : Set (Config × (ℤ × ℤ))} (hS : MeasurableSet S)
    (hq : 0 < (P.prod (uniformBox N)) S), IsProbabilityMeasure (empMixture P H hHm B hBm S hS N hq)

/-- The `Ω`-marginals of the mixtures converge setwise to `P`, as a hypothesis. -/
def MixtureMarginalStmt : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (L : ℕ → ℕ) (_ : Tendsto L atTop atTop) (S : ℕ → Set (Config × (ℤ × ℤ)))
    (hS : ∀ m, MeasurableSet (S m)) {qs : ℝ} (hqs : 0 < qs)
    (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)),
    ∀ B' : Set Config, MeasurableSet B' → Tendsto (fun m =>
      (empMixture P H hHm B hBm (S m) (hS m) (L m) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq m))) (Prod.fst ⁻¹' B')) atTop (𝓝 (P B'))

theorem tendsto_boundary_fraction_boxFinset (z : ℤ × ℤ) :
    Tendsto (fun N : ℕ => ((((boxFinset N).image (· + z)) \ boxFinset N).card : ℝ≥0∞) /
      ((boxFinset N).card : ℝ≥0∞)) atTop (𝓝 0) := by
  have h := PartB.Ideal.tendsto_translatedWeakSquare_boundary_fraction z
  refine h.congr fun N => ?_
  have e1 : PartB.Ideal.translatedWeakSquare z N = (boxFinset N).image (· + z) := by
    ext x
    simp only [PartB.Ideal.translatedWeakSquare, Finset.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
  have e2 : PartB.Ideal.weakSquare N = boxFinset N := rfl
  rw [e1, e2]

/-- **Stationarity of the limit**, with the probability of the mixtures and the marginal convergence as
hypotheses. -/
theorem isStationaryLaw_of_mixtureLimit_of (h117 : MixtureProbStmt) (h118 : MixtureMarginalStmt)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (S : ℕ → Set (Config × (ℤ × ℤ))) (hS : ∀ m, MeasurableSet (S m))
    {qs : ℝ} (hqs : 0 < qs)
    (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)) (φ : ℕ → ℕ)
    (hφ : StrictMono φ) (Q : Measure (Config × CocycleSpace))
    (hmix : IsMixtureLimit P H hHm B hBm S hS L (fun m => (ENNReal.ofReal_pos.2 hqs).trans_le (hq m)) φ Q) :
    IsStationaryLaw P Q := by
  classical
  set Qm : ℕ → Measure (Config × CocycleSpace) :=
    fun m => empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m))) with hQm
  have hLφ : Tendsto (L ∘ φ) atTop atTop := hL.comp hφ.tendsto_atTop
  have hpos : ∀ m, 0 < (P.prod (uniformBox (L (φ m)))) (S (φ m)) := fun m =>
    lt_of_lt_of_le (by simpa using hqs) (hq _)
  have hprob : ∀ m, IsProbabilityMeasure (Qm m) := fun m =>
    h117 P H hHm B hBm _ (hS _) (hpos m)
  -- `Q` is a probability measure
  have hQ : IsProbabilityMeasure Q := by
    have h1 := hmix (BoundedContinuousFunction.const _ (1 : ℝ))
    have h2 : ∀ m, ∫ x, (BoundedContinuousFunction.const (Config × CocycleSpace) (1 : ℝ)) x ∂(Qm m) = 1 := by
      intro m
      have := hprob m
      simp
    have h3 := tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun m => (h2 m).symm)
    simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one] at h3
    refine ⟨?_⟩
    have h4 : (Q univ).toReal = 1 := by rw [← measureReal_def]; exact h3.symm.symm
    exact (ENNReal.toReal_eq_one_iff _).1 h4
  let νm : ℕ → ProbabilityMeasure (Config × CocycleSpace) := fun m => ⟨Qm m, hprob m⟩
  let ν : ProbabilityMeasure (Config × CocycleSpace) := ⟨Q, hQ⟩
  have hν : Tendsto νm atTop (𝓝 ν) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 hmix
  have _ := ProbabilityMeasure.t2Space (Config × CocycleSpace)
  refine ⟨?_, fun z => ?_⟩
  · -- marginal
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous νm ν hν
      (continuous_fst : Continuous (Prod.fst : Config × CocycleSpace → Config))
    let μP : ProbabilityMeasure Config := ⟨P, inferInstance⟩
    have h2 : Tendsto (fun m => (νm m).map (Prod.fst : Config × CocycleSpace → Config)) atTop
        (𝓝 μP) := by
      refine tendsto_of_forall_isOpen_le_liminf' fun G hG => ?_
      have hm := h118 P hP H hHm B hBm (L ∘ φ) hLφ (S ∘ φ) (fun m => hS _) hqs (fun m => hq _)
        G hG.measurableSet
      have : ∀ m, ((νm m).map (Prod.fst : Config × CocycleSpace → Config) : Measure Config) G =
          (Qm m) (Prod.fst ⁻¹' G) := fun m => by
        rw [ProbabilityMeasure.toMeasure_map]
        exact Measure.map_apply measurable_fst hG.measurableSet
      simp only [this]
      exact (hm.liminf_eq).symm.le
    have h3 := tendsto_nhds_unique h1 h2
    have h4 := congrArg (fun q : ProbabilityMeasure Config => (q : Measure Config)) h3
    exact h4
  · -- invariance
    have hcont := continuous_jointShift_cocycle z
    have h1 : (ν.map (jointShift z) : ProbabilityMeasure (Config × CocycleSpace)) = ν := by
      refine WeakLimit.map_eq_self_of_tendsto hν hcont
        (ε := fun m => ((((boxFinset (L (φ m))).image (· + z)) \ boxFinset (L (φ m))).card : ℝ≥0∞) /
          ((boxFinset (L (φ m))).card : ℝ≥0∞)) ?_ ?_
      · exact (tendsto_boundary_fraction_boxFinset z).comp hLφ
      · intro m A hA
        exact empMixture_shift_le hHm hBm (hS (φ m)) (L (φ m)) (hpos m).ne' z hA
    have h2 := congrArg (fun q : ProbabilityMeasure (Config × CocycleSpace) =>
      (q : Measure (Config × CocycleSpace))) h1
    exact h2

end AhlbergHoffman.A2.PartD
