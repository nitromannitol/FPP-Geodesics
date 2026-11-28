/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.FlowMeasurableOrder
public import AhlbergHoffman.A2.PartD.Route.CutMassMeasurable
public import AhlbergHoffman.A2.PartD.Route.CylinderMax
public import AhlbergHoffman.A2.PartD.Route.MetricEventMeasurable
public import AhlbergHoffman.A2.PartD.Route.RayMeasurability

/-!
# The flow is a countable supremum of Borel functions

For fixed `U, v, e⃗` the flow value `φ_N(ω, U)(v, e⃗)` is, on a full event, the supremum of the countable
family consisting of the cell masses of the cylinder maxima of the finite paths through `e⃗` which are not
prefixes of the cut ray, and the cell mass of the cut ray itself when it traverses `e⃗`.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartD

/-- The `i`-th vertex of the path `v, Q₀, Q₁, …`. -/
def flowB_pt (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (i : ℕ) : ℤ × ℤ :=
  if i = 0 then v else Q.getD (i - 1) v

/-- The finite path `v, Q` traverses the directed edge `e`. -/
def flowB_edge (v : ℤ × ℤ) (e : DirEdge) (Q : List (ℤ × ℤ)) : Prop :=
  ∃ n, n + 1 ≤ Q.length ∧ flowB_pt v Q n = e.1.1 ∧ flowB_pt v Q (n + 1) = e.1.2

theorem flowB_pt_of_cyl {ω : Config} {v : ℤ × ℤ} {Q : List (ℤ × ℤ)} {g : ℕ → ℤ × ℤ}
    (hg : g ∈ cyl ω v Q) {i : ℕ} (hi : i ≤ Q.length) : g i = flowB_pt v Q i := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp [flowB_pt, hg.1.1]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have := hg.2 j (by omega)
    simp [flowB_pt, this, List.getElem?_eq_getElem (show j < Q.length by omega)]

theorem flowB_pt_pathPrefix {g : ℕ → ℤ × ℤ} {v : ℤ × ℤ} (h0 : g 0 = v) {L i : ℕ} (hi : i ≤ L) :
    flowB_pt v (pathPrefix g L) i = g i := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp [flowB_pt, h0]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp [flowB_pt, pathPrefix, List.getD_eq_getElem?_getD, List.getElem?_range (show j < L by omega)]

theorem flowB_mem_raysThrough {ω : Config} {v : ℤ × ℤ} {e : DirEdge} {Q : List (ℤ × ℤ)}
    {g : ℕ → ℤ × ℤ} (hg : g ∈ cyl ω v Q) (hQ : flowB_edge v e Q) : g ∈ raysThrough ω v e := by
  obtain ⟨n, hn, h1, h2⟩ := hQ
  refine ⟨hg.1, n, ?_, ?_⟩
  · rw [flowB_pt_of_cyl hg (by omega), h1]
  · rw [flowB_pt_of_cyl hg hn, h2]

theorem flowB_edge_pathPrefix {ω : Config} {v : ℤ × ℤ} {e : DirEdge} {g : ℕ → ℤ × ℤ}
    (hg : g ∈ raysThrough ω v e) {L : ℕ} (hL : ∃ n, g n = e.1.1 ∧ g (n + 1) = e.1.2 ∧ n + 1 ≤ L) :
    flowB_edge v e (pathPrefix g L) := by
  obtain ⟨n, h1, h2, hn⟩ := hL
  refine ⟨n, by simpa using hn, ?_, ?_⟩
  · rw [flowB_pt_pathPrefix hg.1.1 (by omega), h1]
  · rw [flowB_pt_pathPrefix hg.1.1 hn, h2]

open Classical in
/-- The cell mass along a path depending on `ω`, set to `0` off the metric event. -/
noncomputable def flowB_cm (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (N : ℕ) (U v : ℤ × ℤ) (g : Config → ℕ → ℤ × ℤ)
    (ω : Config) : ℝ :=
  if IsMetricConfig ω then cellMass M (Gm ω 0) N ω U v (g ω) else 0

open Classical in
/-- The countable family of values whose supremum is the flow. -/
noncomputable def flowB_W (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (N : ℕ) (U v : ℤ × ℤ) (e : DirEdge)
    (gmax : List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ) : Option (List (ℤ × ℤ)) → Config → ℝ
  | none, ω => if Gm ω v ∈ raysThrough ω v e then flowB_cm M Gm N U v (fun ω => Gm ω v) ω else 0
  | some Q, ω =>
      if gmax Q ω ∈ cyl ω v Q ∧ Q ≠ pathPrefix (Gm ω v) Q.length ∧ flowB_edge v e Q then
        flowB_cm M Gm N U v (gmax Q) ω else 0

theorem flowB_measurable_cm (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : ∀ x k, Measurable fun ω => Gm ω x k) (N : ℕ)
    (U v : ℤ × ℤ) {g : Config → ℕ → ℤ × ℤ} (hg : Measurable g) :
    Measurable (flowB_cm M Gm N U v g) := by
  classical
  have hk : ∀ k ∈ boxFinset N, Measurable fun ω : Config =>
      ({p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1}.indicator
        fun p => cutMass (M p.1 (blockOrigin N U v + k)) p.1 (blockOrigin N U v + k) (Gm p.1 0) p.2)
        (ω, g ω) := fun k _ =>
    (measurable_cutMass_indicator_metric M hM hGm (blockOrigin N U v + k)).comp (measurable_id.prodMk hg)
  have hs : Measurable fun ω : Config => (∑ k ∈ boxFinset N,
      ({p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1}.indicator
        fun p => cutMass (M p.1 (blockOrigin N U v + k)) p.1 (blockOrigin N U v + k) (Gm p.1 0) p.2)
        (ω, g ω)) / ((boxFinset N).card : ℝ) :=
    (Finset.measurable_fun_sum _ hk).div_const _
  convert hs using 1
  funext ω
  unfold flowB_cm
  by_cases hω : IsMetricConfig ω
  · rw [ite_eq_left hω, cellMass]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Set.indicator_of_mem (show (ω, g ω) ∈ {p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1} from hω)]
  · rw [ite_eq_right hω]
    have : ∀ k ∈ boxFinset N, ({p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1}.indicator
        fun p => cutMass (M p.1 (blockOrigin N U v + k)) p.1 (blockOrigin N U v + k) (Gm p.1 0) p.2)
        (ω, g ω) = 0 := fun k _ =>
      Set.indicator_of_notMem (show (ω, g ω) ∉ {p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1}
        from hω) _
    rw [Finset.sum_congr rfl this]
    simp

theorem flowB_measurableSet_cyl {gp : Config → ℕ → ℤ × ℤ} (hgp : Measurable gp) (v : ℤ × ℤ)
    (Q : List (ℤ × ℤ)) : MeasurableSet {ω : Config | gp ω ∈ cyl ω v Q} := by
  have h1 : MeasurableSet {ω : Config | gp ω ∈ rays ω v} :=
    (measurableSet_setOf_mem_rays v).preimage (measurable_id.prodMk hgp)
  have h2 : MeasurableSet {ω : Config | ∀ i (hi : i < Q.length), gp ω (i + 1) = Q[i]} := by
    have : {ω : Config | ∀ i (hi : i < Q.length), gp ω (i + 1) = Q[i]} =
        ⋂ i : ℕ, ⋂ (hi : i < Q.length), {ω : Config | gp ω (i + 1) = Q[i]} := by
      ext ω; simp
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => ?_
    exact ((measurable_pi_apply (i + 1)).comp hgp) (measurableSet_singleton _)
  exact h1.inter h2

theorem flowB_measurableSet_ne_prefix {gp : Config → ℕ → ℤ × ℤ} (hgp : Measurable gp)
    (Q : List (ℤ × ℤ)) : MeasurableSet {ω : Config | Q ≠ pathPrefix (gp ω) Q.length} := by
  have : {ω : Config | Q ≠ pathPrefix (gp ω) Q.length} =
      (⋂ i : ℕ, ⋂ (hi : i < Q.length), {ω : Config | gp ω (i + 1) = Q[i]})ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, mem_iInter, ne_eq]
    constructor
    · intro h h'
      apply h
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [getElem_pathPrefix]
        exact (h' i (by simpa using h2)).symm
    · intro h h' 
      apply h
      intro i hi
      have := congrArg (fun l => l[i]?) h'
      simp [pathPrefix, List.getElem?_eq_getElem hi, List.getElem?_range hi] at this
      exact this.symm
  rw [this]
  refine MeasurableSet.compl (MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => ?_)
  exact ((measurable_pi_apply (i + 1)).comp hgp) (measurableSet_singleton _)

theorem flowB_measurableSet_raysThrough {gp : Config → ℕ → ℤ × ℤ} (hgp : Measurable gp) (v : ℤ × ℤ)
    (e : DirEdge) : MeasurableSet {ω : Config | gp ω ∈ raysThrough ω v e} := by
  have h1 : MeasurableSet {ω : Config | gp ω ∈ rays ω v} :=
    (measurableSet_setOf_mem_rays v).preimage (measurable_id.prodMk hgp)
  have h2 : MeasurableSet {ω : Config | ∃ n : ℕ, gp ω n = e.1.1 ∧ gp ω (n + 1) = e.1.2} := by
    have : {ω : Config | ∃ n : ℕ, gp ω n = e.1.1 ∧ gp ω (n + 1) = e.1.2} =
        ⋃ n : ℕ, ({ω : Config | gp ω n = e.1.1} ∩ {ω : Config | gp ω (n + 1) = e.1.2}) := by
      ext ω; simp
    rw [this]
    refine MeasurableSet.iUnion fun n => MeasurableSet.inter ?_ ?_
    · exact ((measurable_pi_apply n).comp hgp) (measurableSet_singleton _)
    · exact ((measurable_pi_apply (n + 1)).comp hgp) (measurableSet_singleton _)
  exact h1.inter h2

theorem flowB_measurable_W (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : ∀ x k, Measurable fun ω => Gm ω x k) (N : ℕ)
    (U v : ℤ × ℤ) (e : DirEdge) {gmax : List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ}
    (hgmax : ∀ Q k, Measurable fun ω => gmax Q ω k) (i : Option (List (ℤ × ℤ))) :
    Measurable (flowB_W M Gm N U v e gmax i) := by
  classical
  have hGv : Measurable fun ω => Gm ω v := measurable_pi_iff.2 (hGm v)
  cases i with
  | none =>
    unfold flowB_W
    exact Measurable.ite (flowB_measurableSet_raysThrough hGv v e)
      (flowB_measurable_cm M hM hGm N U v hGv) measurable_const
  | some Q =>
    unfold flowB_W
    have hgQ : Measurable (gmax Q) := measurable_pi_iff.2 (hgmax Q)
    have hset : MeasurableSet {ω : Config | gmax Q ω ∈ cyl ω v Q ∧
        Q ≠ pathPrefix (Gm ω v) Q.length ∧ flowB_edge v e Q} := by
      have h3 : MeasurableSet {ω : Config | flowB_edge v e Q} := MeasurableSet.const _
      exact (flowB_measurableSet_cyl hgQ v Q).inter
        ((flowB_measurableSet_ne_prefix hGv Q).inter h3)
    exact Measurable.ite hset (flowB_measurable_cm M hM hGm N U v hgQ) measurable_const

end AhlbergHoffman.A2.PartD
