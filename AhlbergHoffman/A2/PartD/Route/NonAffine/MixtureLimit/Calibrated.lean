/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.NonAffine.MixtureLimit.Stationary
public import AhlbergHoffman.A2.PartD.Route.CodedRays
public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.RayCalibration
public import AhlbergHoffman.R418.Exist.Hitting

/-!
# Closed constraints for the mixture limits (the part of the calibrated-cocycle statement before the limit)

The cocycle identity, domination on every walk and the calibrated unit arrows are closed conditions on
`Ω × 𝒞`; they hold at every empirical point of a good configuration.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

instance mixtureLimit_countable_walk (u v : ℤ × ℤ) : Countable (grid.Walk u v) :=
  SimpleGraph.Walk.support_injective.countable

/-- The cocycle identity at a triple. -/
def mixCocycleCon (x y z : ℤ × ℤ) : Set (Config × CocycleSpace) :=
  {p | p.2.1 x z = p.2.1 x y + p.2.1 y z}

/-- Domination by the cost of a fixed walk. -/
def mixWalkCon (x y : ℤ × ℤ) (w : grid.Walk x y) : Set (Config × CocycleSpace) :=
  {p | |p.2.1 x y| ≤ (walkCost p.1 w : ℝ)}

/-- The calibrated unit arrow at `x` in direction `k`. -/
def mixArrowDir (x : ℤ × ℤ) (k : Fin 4) : Set (Config × CocycleSpace) :=
  {p | p.2.2 x = Planar.unitVec k ∧ p.2.1 x (x + Planar.unitVec k) = (p.1 (R418.Exist.nbrEdge x k) : ℝ)}

/-- The calibrated arrow at `x`. -/
def mixArrowCon (x : ℤ × ℤ) : Set (Config × CocycleSpace) := ⋃ k : Fin 4, mixArrowDir x k

theorem continuous_mix_cocycle (x y : ℤ × ℤ) :
    Continuous fun p : Config × CocycleSpace => p.2.1 x y :=
  (continuous_apply y).comp ((continuous_apply x).comp (continuous_fst.comp continuous_snd))

theorem continuous_mix_arrow (x : ℤ × ℤ) :
    Continuous fun p : Config × CocycleSpace => p.2.2 x :=
  (continuous_apply x).comp (continuous_snd.comp continuous_snd)

theorem continuous_mix_walkCost {x y : ℤ × ℤ} (w : grid.Walk x y) :
    Continuous fun p : Config × CocycleSpace => (walkCost p.1 w : ℝ) := by
  induction w with
  | nil =>
      simp only [Shape.walkCost_nil, NNReal.coe_zero]
      exact continuous_const
  | @cons u v w hadj q ih =>
      simp only [Shape.walkCost_cons, NNReal.coe_add]
      let e : Edge := ⟨s(u, v), hadj⟩
      have hweight : Continuous fun p : Config × CocycleSpace => (p.1 e : ℝ) :=
        NNReal.continuous_coe.comp ((continuous_apply e).comp continuous_fst)
      convert hweight.add ih using 1

theorem isClosed_mixCocycleCon (x y z : ℤ × ℤ) : IsClosed (mixCocycleCon x y z) :=
  isClosed_eq (continuous_mix_cocycle x z)
    ((continuous_mix_cocycle x y).add (continuous_mix_cocycle y z))

theorem isClosed_mixWalkCon (x y : ℤ × ℤ) (w : grid.Walk x y) : IsClosed (mixWalkCon x y w) :=
  isClosed_le (continuous_mix_cocycle x y).abs (continuous_mix_walkCost w)

theorem isClosed_mixArrowCon (x : ℤ × ℤ) : IsClosed (mixArrowCon x) := by
  refine isClosed_iUnion_of_finite fun k => ?_
  have h1 : IsClosed {p : Config × CocycleSpace | p.2.2 x = Planar.unitVec k} :=
    isClosed_eq (continuous_mix_arrow x) continuous_const
  have h2 : IsClosed {p : Config × CocycleSpace |
      p.2.1 x (x + Planar.unitVec k) = (p.1 (R418.Exist.nbrEdge x k) : ℝ)} :=
    isClosed_eq (continuous_mix_cocycle x _)
      (NNReal.continuous_coe.comp ((continuous_apply _).comp continuous_fst))
  simpa only [mixArrowDir, Set.ofPred_and] using h1.inter h2

/-- Every empirical point of a good configuration satisfies the constraints. -/
theorem empPoint_mem_constraints {ω : Config} (hω : IsMetricConfig ω)
    {H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hH : IsAllRootFamily ω (H ω))
    {B : Config → ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω (H ω 0) (B ω)) (u : ℤ × ℤ) :
    (∀ x y z, empPoint H B ω u ∈ mixCocycleCon x y z) ∧
      (∀ x y (w : grid.Walk x y), empPoint H B ω u ∈ mixWalkCon x y w) ∧
      ∀ x, empPoint H B ω u ∈ mixArrowCon x := by
  obtain ⟨hc, hd, -, htight, -, -⟩ := isRecovering_of_isAllRootFamily_proof hω hH hB
  refine ⟨fun x y z => hc (u + x) (u + y) (u + z), fun x y w => ?_, fun x => ?_⟩
  · change |B ω (u + x) (u + y)| ≤ (walkCost (latticeShift u ω) w : ℝ)
    calc |B ω (u + x) (u + y)| ≤ (passageTime ω (u + x) (u + y) : ℝ) := hd _ _
      _ = (passageTime (latticeShift u ω) x y : ℝ) := by
          rw [passageTime_latticeShift, add_comm x u, add_comm y u]
      _ ≤ (walkCost (latticeShift u ω) w : ℝ) := by
          exact_mod_cast Shape.passageTime_le_walkCost _ w
  · obtain ⟨hadj, hb⟩ := htight (u + x)
    obtain ⟨k, hk⟩ := R418.Exist.exists_unitVec_of_adj hadj
    refine Set.mem_iUnion.2 ⟨k, ?_, ?_⟩
    · change H ω (u + x) 1 - (u + x) = _
      rw [hk]; abel
    · change B ω (u + x) (u + (x + Planar.unitVec k)) =
        (latticeShift u ω (R418.Exist.nbrEdge x k) : ℝ)
      have he : (⟨s(u + x, H ω (u + x) 1), hadj⟩ : Edge) = R418.Exist.nbrEdge (u + x) k := by
        apply Subtype.ext
        simp [R418.Exist.nbrEdge, hk]
      have hw : latticeShift u ω (R418.Exist.nbrEdge x k) = ω (R418.Exist.nbrEdge (u + x) k) := by
        rw [latticeShift_eq_shift]
        exact (R418.Exist.nbrEdge_envAct u ω x k).trans (by rw [add_comm x u])
      rw [hw, ← add_assoc, ← he, ← hb]
      rw [hk]

theorem empMixture_compl_eq_zero {P : Measure Config} [IsProbabilityMeasure P]
    {H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hHm : ∀ x k, Measurable fun ω => H ω x k)
    {B : Config → ℤ × ℤ → ℤ × ℤ → ℝ} (hBm : ∀ x y, Measurable fun ω => B ω x y)
    {S : Set (Config × (ℤ × ℤ))} (hS : MeasurableSet S) (N : ℕ) (hqpos : 0 < (P.prod (uniformBox N)) S) {F : Set (Config × CocycleSpace)} (hF : MeasurableSet F)
    (hgood : ∀ᵐ ω ∂P, ∀ u, empPoint H B ω u ∈ F) : empMixture P H hHm B hBm S hS N hqpos Fᶜ = 0 := by
  rw [empMixture_apply P hHm hBm hS hqpos hF.compl]
  have h0 : ∀ k : ℤ × ℤ, (P.prod (uniformBox N))
      ((fun p : Config × (ℤ × ℤ) => empPoint H B p.1 (p.2 + k)) ⁻¹' Fᶜ ∩ S) = 0 := by
    intro k
    refine measure_mono_null (fun p hp => ?_)
      (Measure.quasiMeasurePreserving_fst.preimage_null
        (s := {ω | ¬ ∀ u, empPoint H B ω u ∈ F}) (ae_iff.1 hgood))
    exact fun hall => hp.1 (hall _)
  rw [Finset.sum_eq_zero fun k _ => h0 k]
  simp

/-- **The limit carries a calibrated cocycle**, with the probability of the mixtures as a hypothesis. -/
theorem isCalibratedGraphLaw_of_mixtureLimit_of (h117 : MixtureProbStmt)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0))
    (L : ℕ → ℕ) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω))
    (S : ℕ → Set (Config × (ℤ × ℤ))) (hS : ∀ m, MeasurableSet (S m))
    {qs : ℝ} (hqs : 0 < qs)
    (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)) (φ : ℕ → ℕ)
    (Q : Measure (Config × CocycleSpace))
    (hmix : IsMixtureLimit P H hHm B hBm S hS L (fun m => (ENNReal.ofReal_pos.2 hqs).trans_le (hq m)) φ Q) :
    IsCalibratedGraphLaw Q := by
  classical
  set Qm : ℕ → Measure (Config × CocycleSpace) :=
    fun m => empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m))) with hQm
  have hpos : ∀ m, 0 < (P.prod (uniformBox (L (φ m)))) (S (φ m)) := fun m =>
    lt_of_lt_of_le (by simpa using hqs) (hq _)
  have hprob : ∀ m, IsProbabilityMeasure (Qm m) := fun m =>
    h117 P H hHm B hBm _ (hS _) (hpos m)
  have hQ : IsProbabilityMeasure Q := by
    have h1 := hmix (BoundedContinuousFunction.const _ (1 : ℝ))
    have h2 : ∀ m, ∫ x, (BoundedContinuousFunction.const (Config × CocycleSpace) (1 : ℝ)) x ∂(Qm m) = 1 := by
      intro m
      have := hprob m
      simp
    have h3 := tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun m => (h2 m).symm)
    simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one] at h3
    refine ⟨?_⟩
    have h4 : (Q univ).toReal = 1 := by rw [← measureReal_def]; exact h3
    exact (ENNReal.toReal_eq_one_iff _).1 h4
  let νm : ℕ → ProbabilityMeasure (Config × CocycleSpace) := fun m => ⟨Qm m, hprob m⟩
  let ν : ProbabilityMeasure (Config × CocycleSpace) := ⟨Q, hQ⟩
  have hν : Tendsto νm atTop (𝓝 ν) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 hmix
  have hgood : ∀ᵐ ω ∂P, IsMetricConfig ω ∧ IsAllRootFamily ω (H ω) ∧ IsBusemann ω (H ω 0) (B ω) := by
    filter_upwards [ae_isMetricConfig P hP, hH, hBH] with ω h1 h2 h3
    exact ⟨h1, h2.1, h3⟩
  have hone : ∀ {F : Set (Config × CocycleSpace)}, MeasurableSet F →
      (∀ ω, IsMetricConfig ω → IsAllRootFamily ω (H ω) → IsBusemann ω (H ω 0) (B ω) →
        ∀ u, empPoint H B ω u ∈ F) → ∀ m, (νm m : Measure (Config × CocycleSpace)) F = 1 := by
    intro F hF hall m
    have := hprob m
    have h0 : Qm m Fᶜ = 0 := by
      refine empMixture_compl_eq_zero hHm hBm (hS (φ m)) _ ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m))) hF ?_
      filter_upwards [hgood] with ω hω using hall ω hω.1 hω.2.1 hω.2.2
    exact (prob_compl_eq_zero_iff hF).1 h0
  have hcae : ∀ᵐ p ∂Q, ∀ i : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ), p ∈ mixCocycleCon i.1 i.2.1 i.2.2 :=
    WeakLimit.ae_forall_mem_of_tendsto hν (fun i => isClosed_mixCocycleCon i.1 i.2.1 i.2.2)
      (fun i => Eventually.of_forall fun m =>
        hone (isClosed_mixCocycleCon _ _ _).measurableSet
          (fun ω h1 h2 h3 u => (empPoint_mem_constraints h1 h2 h3 u).1 _ _ _) m)
  have hdae : ∀ᵐ p ∂Q, ∀ i : Σ x : ℤ × ℤ, Σ y : ℤ × ℤ, grid.Walk x y,
      p ∈ mixWalkCon i.1 i.2.1 i.2.2 :=
    WeakLimit.ae_forall_mem_of_tendsto hν (fun i => isClosed_mixWalkCon i.1 i.2.1 i.2.2)
      (fun i => Eventually.of_forall fun m =>
        hone (isClosed_mixWalkCon _ _ _).measurableSet
          (fun ω h1 h2 h3 u => (empPoint_mem_constraints h1 h2 h3 u).2.1 _ _ _) m)
  have haae : ∀ᵐ p ∂Q, ∀ x, p ∈ mixArrowCon x :=
    WeakLimit.ae_forall_mem_of_tendsto hν (fun x => isClosed_mixArrowCon x)
      (fun x => Eventually.of_forall fun m =>
        hone (isClosed_mixArrowCon _).measurableSet
          (fun ω h1 h2 h3 u => (empPoint_mem_constraints h1 h2 h3 u).2.2 _) m)
  filter_upwards [hcae, hdae, haae] with p hc hd ha
  have hcoc : IsCocycle p.2.1 := fun x y z => hc (x, y, z)
  have hdom : IsDominated p.1 p.2.1 := by
    intro x y
    have : Nonempty (grid.Walk x y) := R418.Exist.nonempty_walk x y
    have : (passageTime p.1 x y : ℝ) = ⨅ w : grid.Walk x y, (walkCost p.1 w : ℝ) := by
      unfold passageTime
      exact NNReal.coe_iInf _
    rw [this]
    exact le_ciInf fun w => hd ⟨x, y, w⟩
  have htight : ∀ x, IsTightSuccessor p.1 p.2.1 x (x + p.2.2 x) := by
    intro x
    rcases Set.mem_iUnion.1 (ha x) with ⟨k, hk1, hk2⟩
    rw [hk1]
    exact ⟨R418.Exist.grid_adj_add_unitVec x k, hk2⟩
  have hrec : IsRecovering p.1 p.2.1 := by
    intro x
    refine ⟨fun y hxy => ?_, ⟨x + p.2.2 x, htight x⟩⟩
    obtain ⟨k, hk⟩ := R418.Exist.exists_unitVec_of_adj hxy
    subst y
    have he : (⟨s(x, x + Planar.unitVec k), hxy⟩ : Edge) = R418.Exist.nbrEdge x k :=
      Subtype.ext rfl
    calc p.2.1 x (x + Planar.unitVec k) ≤ |p.2.1 x (x + Planar.unitVec k)| := le_abs_self _
      _ ≤ (passageTime p.1 x (x + Planar.unitVec k) : ℝ) := hdom x _
      _ ≤ (p.1 (R418.Exist.nbrEdge x k) : ℝ) := by
          exact_mod_cast R418.Exist.passageTime_le_nbrEdge p.1 x k
      _ = (p.1 ⟨s(x, x + Planar.unitVec k), hxy⟩ : ℝ) := by rw [he]
  refine ⟨hcoc, hdom, hrec, htight, fun x => ?_⟩
  have hstep : ∀ k, IsTightSuccessor p.1 p.2.1 (arrowPath p.2.2 x k) (arrowPath p.2.2 x (k + 1)) := by
    intro k
    rw [arrowPath_succ]
    exact htight _
  exact (PartB.Ideal.ray_and_calibration_of_tightSteps hcoc hdom hstep).1

end AhlbergHoffman.A2.PartD
