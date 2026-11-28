/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.NonAffine.SlopeLaw.MixtureFlow
public import AhlbergHoffman.A2.PartD.Route.Psi.CellAveragesMeasAux
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# The test functions `Φ_k` as bounded continuous functions

The function `phiK` factors through a Borel map
`ξ̃(ω) = (G_a(0), G_b(0), u_a, u_b)` of the configuration and a bounded continuous function `Φ_k` of
`ξ̃(ω)` and the cocycle/arrow pair, on the metric event.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace AhlbergHoffman.A2.PartD

instance slopeLaw_borelCocycleSpace : BorelSpace CocycleSpace := by
  have h1 : BorelSpace (ℤ × ℤ → ℤ × ℤ → ℝ) := inferInstance
  have h2 : BorelSpace (ℤ × ℤ → ℤ × ℤ) := inferInstance
  have h3 : SecondCountableTopology (ℤ × ℤ → ℤ × ℤ → ℝ) := inferInstance
  exact Prod.borelSpace

instance slopeLaw_polishCocycleSpace : PolishSpace CocycleSpace := by
  have h1 : PolishSpace (ℤ × ℤ → ℤ × ℤ → ℝ) := inferInstance
  have h2 : PolishSpace (ℤ × ℤ → ℤ × ℤ) := inferInstance
  have h3 : TopologicalSpace.IsCompletelyMetrizableSpace (ℤ × ℤ → ℤ × ℤ → ℝ) := inferInstance
  have h4 : TopologicalSpace.IsCompletelyMetrizableSpace (ℤ × ℤ → ℤ × ℤ) := inferInstance
  have h5 : TopologicalSpace.SeparableSpace ((ℤ × ℤ → ℤ × ℤ → ℝ) × (ℤ × ℤ → ℤ × ℤ)) := inferInstance
  exact inferInstance

/-- The values of the Borel map `ξ̃`: two rays and two numbers. -/
abbrev PhiKSpace : Type := (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) × ℝ × ℝ

instance slopeLaw_borelPhiKSpace : BorelSpace PhiKSpace := by
  have h1 : BorelSpace (ℕ → ℤ × ℤ) := inferInstance
  have h2 : BorelSpace (ℝ × ℝ) := inferInstance
  have h3 : SecondCountableTopology (ℕ → ℤ × ℤ) := inferInstance
  have h4 : BorelSpace ((ℕ → ℤ × ℤ) × ℝ × ℝ) := inferInstance
  exact inferInstance

theorem phiK_pathPrefix_eq_iff (g h : ℕ → ℤ × ℤ) (k : ℕ) :
    pathPrefix g k = pathPrefix h k ↔ ∀ i < k, g (i + 1) = h (i + 1) := by
  unfold pathPrefix
  constructor
  · intro hgh i hi
    have := congrArg (fun l => l[i]?) hgh
    simpa [List.getElem?_map, hi] using this
  · intro h'
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact h' i (by simpa using h1)

theorem phiK_continuous_arrowPath (j : ℕ) :
    Continuous fun d : ℤ × ℤ → ℤ × ℤ => arrowPath d 0 j := by
  induction j with
  | zero => exact continuous_const
  | succ j ih =>
    have h : (fun d : ℤ × ℤ → ℤ × ℤ => arrowPath d 0 (j + 1)) =
        fun d => arrowPath d 0 j + d (arrowPath d 0 j) := by
      funext d
      simp only [arrowPath, Function.iterate_succ_apply']
    rw [h]
    refine ih.add ?_
    have hev : Continuous fun q : (ℤ × ℤ → ℤ × ℤ) × (ℤ × ℤ) => q.1 q.2 :=
      continuous_prod_of_discrete_right.2 fun y => continuous_apply y
    exact hev.comp (continuous_id.prodMk ih)

theorem phiK_isClopen_prefix_eq {X : Type*} [TopologicalSpace X] {f g : X → ℕ → ℤ × ℤ}
    (hf : ∀ i, Continuous fun x => f x i) (hg : ∀ i, Continuous fun x => g x i) (k : ℕ) :
    IsClopen {x | pathPrefix (f x) k = pathPrefix (g x) k} := by
  have : {x | pathPrefix (f x) k = pathPrefix (g x) k} =
      ⋂ i ∈ Finset.range k, {x | f x (i + 1) = g x (i + 1)} := by
    ext x
    simp [phiK_pathPrefix_eq_iff]
  rw [this]
  refine isClopen_biInter_finset fun i _ => ?_
  exact (isClopen_discrete {q : (ℤ × ℤ) × (ℤ × ℤ) | q.1 = q.2}).preimage
    ((hf (i + 1)).prodMk (hg (i + 1)))

/-- The test function `Φ_k` of the squeeze on `PhiKSpace × 𝒞`. -/
noncomputable def phiKFun (k : ℕ) (q : PhiKSpace × CocycleSpace) : ℝ :=
  open Classical in
  if pathPrefix (arrowPath q.2.2 0) k = pathPrefix q.1.1 k then max 0 (min 1 q.1.2.2.1)
  else if pathPrefix (arrowPath q.2.2 0) k = pathPrefix q.1.2.1 k then max 0 (min 1 q.1.2.2.2)
  else 0

theorem phiKFun_continuous (k : ℕ) : Continuous (phiKFun k) := by
  classical
  have hA : IsClopen {q : PhiKSpace × CocycleSpace |
      pathPrefix (arrowPath q.2.2 0) k = pathPrefix q.1.1 k} :=
    phiK_isClopen_prefix_eq (f := fun q : PhiKSpace × CocycleSpace => arrowPath q.2.2 0)
      (g := fun q => q.1.1)
      (fun i => (phiK_continuous_arrowPath i).comp (continuous_snd.snd))
      (fun i => (continuous_apply i).comp (continuous_fst.fst)) k
  have hB : IsClopen {q : PhiKSpace × CocycleSpace |
      pathPrefix (arrowPath q.2.2 0) k = pathPrefix q.1.2.1 k} :=
    phiK_isClopen_prefix_eq (f := fun q : PhiKSpace × CocycleSpace => arrowPath q.2.2 0)
      (g := fun q => q.1.2.1)
      (fun i => (phiK_continuous_arrowPath i).comp (continuous_snd.snd))
      (fun i => (continuous_apply i).comp (continuous_fst.snd.fst)) k
  unfold phiKFun
  refine Continuous.if (by simp [hA.frontier_eq]) ?_ ?_
  · exact continuous_const.max (continuous_const.min continuous_fst.snd.snd.fst)
  · refine Continuous.if (by simp [hB.frontier_eq]) ?_ continuous_const
    exact continuous_const.max (continuous_const.min continuous_fst.snd.snd.snd)

theorem phiKFun_abs_le (k : ℕ) (q : PhiKSpace × CocycleSpace) : ‖phiKFun k q‖ ≤ 1 := by
  have h : ∀ s : ℝ, ‖max 0 (min 1 s)‖ ≤ 1 := fun s => by
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [le_max_left 0 (min 1 s)]
    · exact max_le (by norm_num) (min_le_left _ _)
  unfold phiKFun
  split_ifs
  · exact h _
  · exact h _
  · simp

/-- `Φ_k` as a bounded continuous function. -/
noncomputable def phiKBcf (k : ℕ) : PhiKSpace × CocycleSpace →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (phiKFun k) (phiKFun_continuous k) 1
    (phiKFun_abs_le k)

/-- The Borel map `ξ̃`, with the cut masses set to zero off the metric event. -/
noncomputable def phiKXi (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (Gm Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (ω : Config) : PhiKSpace :=
  (Ga ω 0, Gb ω 0,
    ({p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1}.indicator
      fun p => cutMass (M p.1 0) p.1 0 (Gm p.1 0) p.2) (ω, Ga ω 0),
    ({p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1}.indicator
      fun p => cutMassLT (M p.1 0) p.1 0 (Gm p.1 0) p.2) (ω, Gb ω 0))

theorem measurable_phiKXi (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Gm Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : ∀ x k, Measurable fun ω => Gm ω x k)
    (hGa : ∀ x k, Measurable fun ω => Ga ω x k) (hGb : ∀ x k, Measurable fun ω => Gb ω x k) :
    Measurable (phiKXi M Gm Ga Gb) := by
  have hGa0 : Measurable fun ω => Ga ω 0 := measurable_pi_iff.2 (hGa 0)
  have hGb0 : Measurable fun ω => Gb ω 0 := measurable_pi_iff.2 (hGb 0)
  exact hGa0.prodMk (hGb0.prodMk
    (((measurable_cutMass_indicator_metric M hM hGm 0).comp (measurable_id.prodMk hGa0)).prodMk
      ((cellAvg_measurable_cutMassLT_indicator M hM hGm 0).comp (measurable_id.prodMk hGb0))))

theorem cutMassLT_nonneg (m : ProbabilityMeasure (ℕ → ℤ × ℤ)) (ω : Config) (u : ℤ × ℤ)
    (E g : ℕ → ℤ × ℤ) : 0 ≤ cutMassLT m ω u E g :=
  NNReal.coe_nonneg _

theorem cutMassLT_le_one (m : ProbabilityMeasure (ℕ → ℤ × ℤ)) (ω : Config) (u : ℤ × ℤ)
    (E g : ℕ → ℤ × ℤ) : cutMassLT m ω u E g ≤ 1 := by
  unfold cutMassLT
  exact_mod_cast ProbabilityMeasure.apply_le_one m _

/-- On the metric event, `phiK` is `Φ_k` of `ξ̃`. -/
theorem phiK_eq_phiKFun (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (Gm Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (k : ℕ) (x : Config × CocycleSpace)
    (hx : IsMetricConfig x.1) :
    phiK M Gm Ga Gb k x = phiKBcf k (phiKXi M Gm Ga Gb x.1, x.2) := by
  have hmem : (x.1, Ga x.1 0) ∈ {p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1} := hx
  have hmem' : (x.1, Gb x.1 0) ∈ {p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1} := hx
  have hc1 : max 0 (min 1 (cutMass (M x.1 0) x.1 0 (Gm x.1 0) (Ga x.1 0))) =
      cutMass (M x.1 0) x.1 0 (Gm x.1 0) (Ga x.1 0) := by
    rw [min_eq_right (cutMass_le_one _ _ _ _ _), max_eq_right (cutMass_nonneg _ _ _ _ _)]
  have hc2 : max 0 (min 1 (cutMassLT (M x.1 0) x.1 0 (Gm x.1 0) (Gb x.1 0))) =
      cutMassLT (M x.1 0) x.1 0 (Gm x.1 0) (Gb x.1 0) := by
    rw [min_eq_right (cutMassLT_le_one _ _ _ _ _), max_eq_right (cutMassLT_nonneg _ _ _ _ _)]
  change phiK M Gm Ga Gb k x = phiKFun k (phiKXi M Gm Ga Gb x.1, x.2)
  simp only [phiK, phiKFun, phiKXi, indicator_of_mem hmem, indicator_of_mem hmem', hc1, hc2]

end AhlbergHoffman.A2.PartD
