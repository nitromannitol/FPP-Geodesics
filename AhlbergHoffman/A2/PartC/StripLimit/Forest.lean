/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.StripLimit.Closed

/-! # The forest property persists under weak convergence -/

@[expose] public noncomputable section

open Set SimpleGraph MeasureTheory Filter Classical
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartC.StripLimit

def dataGraph {D : Type} (f : D → Bool × (Vertex × Vertex)) : SimpleGraph Vertex where
  Adj x y := x ≠ y ∧ ∃ d, (f d).1 = true ∧
    (((f d).2.1 = x ∧ (f d).2.2 = y) ∨ ((f d).2.1 = y ∧ (f d).2.2 = x))
  symm := ⟨by
    rintro x y ⟨hne, d, hd, h⟩
    exact ⟨hne.symm, d, hd, h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def finiteData (η : Vertex) (F : Finset (ℤ × ℤ)) (w : State)
    (d : F) : Bool × (Vertex × Vertex) :=
  ((w.2 d.1.1).1, path η w d.1.1 d.1.2, path η w d.1.1 (d.1.2 + 1))

def finiteGraph (η : Vertex) (F : Finset (ℤ × ℤ)) (w : State) : SimpleGraph Vertex :=
  dataGraph (finiteData η F w)

theorem finiteGraph_adj (η : Vertex) (F : Finset (ℤ × ℤ)) (w : State) (x y : Vertex) :
    (finiteGraph η F w).Adj x y ↔ x ≠ y ∧ ∃ d ∈ F, d.1 ∈ active w ∧
      ((path η w d.1 d.2 = x ∧ path η w d.1 (d.2 + 1) = y) ∨
        (path η w d.1 d.2 = y ∧ path η w d.1 (d.2 + 1) = x)) := by
  simp only [finiteGraph, dataGraph, finiteData, active, mem_ofPred_eq, Subtype.exists,
    exists_prop]

theorem finiteGraph_mono (η : Vertex) {F G : Finset (ℤ × ℤ)} (hFG : F ⊆ G) (w : State) :
    finiteGraph η F w ≤ finiteGraph η G w := by
  intro x y h
  rw [finiteGraph_adj] at h ⊢
  obtain ⟨hne, d, hd, hi, hp⟩ := h
  exact ⟨hne, d, hFG hd, hi, hp⟩

theorem isClopen_finiteGraph_acyclic (η : Vertex) (F : Finset (ℤ × ℤ)) :
    IsClopen {w | (finiteGraph η F w).IsAcyclic} := by
  have hf : Continuous (finiteData η F) := by
    apply continuous_pi
    intro d
    exact (continuous_fst.comp ((continuous_apply d.1.1).comp continuous_snd)).prodMk
      ((continuous_path η d.1.1 d.1.2).prodMk (continuous_path η d.1.1 (d.1.2 + 1)))
  exact (isClopen_discrete {f : F → Bool × (Vertex × Vertex) | (dataGraph f).IsAcyclic}).preimage hf

theorem graph_acyclic_of_finite (η : Vertex) (w : State)
    (h : ∀ F : Finset (ℤ × ℤ), (finiteGraph η F w).IsAcyclic) :
    (graph η w).IsAcyclic := by
  have he : graph η w = sSup (range fun F => finiteGraph η F w) := by
    apply le_antisymm
    · intro x y hxy
      obtain ⟨hne, i, hi, n, hp⟩ := hxy
      apply sSup_adj.2
      refine ⟨finiteGraph η {(i, n)} w, mem_range_self _, ?_⟩
      rw [finiteGraph_adj]
      exact ⟨hne, (i, n), Finset.mem_singleton_self _, hi, hp⟩
    · apply sSup_le
      rintro _ ⟨F, rfl⟩ x y hxy
      rw [finiteGraph_adj] at hxy
      obtain ⟨hne, d, -, hd, hp⟩ := hxy
      exact ⟨hne, d.1, hd, d.2, hp⟩
  rw [he]
  apply isAcyclic_sSup_of_isAcyclic_directedOn
  · rintro _ ⟨F, rfl⟩
    exact h F
  · rintro _ ⟨F, rfl⟩ _ ⟨G, rfl⟩
    exact ⟨finiteGraph η (F ∪ G) w, mem_range_self _,
      finiteGraph_mono η Finset.subset_union_left w,
      finiteGraph_mono η Finset.subset_union_right w⟩

theorem lift_finiteGraph_acyclic {ξ u v : Vertex} (hξ : IsPrimitiveVec ξ)
    {ω : Config} (hω : IsMetricConfig ω) (F : Finset (ℤ × ℤ)) (N : ℕ)
    (hN : ∀ d ∈ F, d.2.natAbs + 1 ≤ N)
    (hu : dotZ ξ u < -((|ξ.1| + |ξ.2|) * N))
    (hv : (|ξ.1| + |ξ.2|) * N < dotZ ξ v) :
    (finiteGraph (rotZ ξ) F (lift ξ u v ω)).IsAcyclic := by
  let w := lift ξ u v ω
  change (finiteGraph (rotZ ξ) F w).IsAcyclic
  let p (i : ℤ) : grid.Walk (u + i • rotZ ξ) (v + i • rotZ ξ) :=
    (hω.2.2 _ _).choose
  have hp (i : ℤ) : IsGeodesic ω (p i) := (hω.2.2 _ _).choose_spec.1
  have hstr (i : ℤ) (hi : i ∈ active w) : ∀ z ∈ (p i).support, z ∈ strip ξ u v := by
    obtain ⟨r, j, -, -, hr, -, hstrip, -⟩ := active_lift_spec hi
    have he : r = p i := (hω.2.2 _ _).unique hr (hp i)
    simpa only [he] using hstrip
  have huv : dotZ ξ u < dotZ ξ v := by
    have hn : 0 ≤ (|ξ.1| + |ξ.2|) * (N : ℤ) :=
      mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (Nat.cast_nonneg _)
    omega
  have hint := strip_interval_geodesic hω hξ huv p (fun i _ => hp i) hstr
  let I := (F.image Prod.fst).filter fun i => i ∈ active w
  have hI : (I : Set ℤ) ⊆ active w := fun _ hi => (Finset.mem_filter.1 hi).2
  have hforest := strip_forest_of_interval hω p (fun i _ => hp i) hint I hI
  apply hforest.anti
  intro x y hxy
  rw [finiteGraph_adj] at hxy
  obtain ⟨hne, d, hdF, hdi, hpair⟩ := hxy
  have hdI : d.1 ∈ I := Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hdF, hdi⟩
  obtain ⟨r, j, hj, -, hr, -, -, hm, hlen⟩ := active_lift_spec hdi
  change ∀ n, path (rotZ ξ) w d.1 n = centeredFiniteWalk r j n at hm
  have he : r = p d.1 := (hω.2.2 _ _).unique hr (hp d.1)
  obtain ⟨hl, hright⟩ := hlen N hu hv
  have hdn := hN d hdF
  obtain ⟨q, hq, hqm, -, -, hqe⟩ := centered_interval r j d.2 1 (by omega) (by omega)
  have hedge : s(path (rotZ ξ) w d.1 d.2, path (rotZ ξ) w d.1 (d.2 + 1)) ∈ r.edges := by
    apply hqe
    apply q.mk_mem_edges_iff_exists.2
    refine ⟨0, by omega, ?_⟩
    rw [hqm 0 (by omega), hqm 1 (by omega)]
    simp only [Nat.cast_zero, Nat.cast_one, add_zero, hm]
  rw [he] at hedge
  have hxyedge : s(x, y) ∈ (p d.1).edges := by
    rcases hpair with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · rwa [hx, hy] at hedge
    · simpa only [hx, hy, Sym2.eq_swap] using hedge
  exact (fromEdgeSet_adj _).2 ⟨Set.mem_iUnion₂.2 ⟨d.1, hdI, hxyedge⟩, hne⟩

theorem limit_forest {P : Measure Config} [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {ξ : Vertex} (hξ : IsPrimitiveVec ξ) {u v : ℕ → Vertex}
    (hu : Tendsto (fun k => dotZ ξ (u k)) atTop atBot)
    (hv : Tendsto (fun k => dotZ ξ (v k)) atTop atTop)
    {ν : ProbabilityMeasure State}
    (hν : Tendsto (fun k => law P ξ (u k) (v k)) atTop (𝓝 ν)) :
    ∀ᵐ w ∂(ν : Measure State), (graph (rotZ ξ) w).IsAcyclic := by
  have hf : ∀ᵐ w ∂(ν : Measure State), ∀ F : Finset (ℤ × ℤ),
      (finiteGraph (rotZ ξ) F w).IsAcyclic := by
    apply ae_all_iff.2
    intro F
    have hc := isClopen_finiteGraph_acyclic (rotZ ξ) F
    apply (mem_ae_iff_prob_eq_one hc.isClosed.measurableSet).2
    apply WeakLimit.measure_eq_one_of_tendsto hν hc.isClosed
    let N := F.sup fun d => d.2.natAbs + 1
    filter_upwards [eventually_endpoint_bounds hu hv N] with k hk
    change P.map (lift ξ (u k) (v k)) _ = 1
    rw [Measure.map_apply (measurable_lift _ _ _) hc.isClosed.measurableSet,
      ← mem_ae_iff_prob_eq_one ((measurable_lift _ _ _) hc.isClosed.measurableSet)]
    filter_upwards [ae_isMetricConfig P hP] with ω hω
    exact lift_finiteGraph_acyclic hξ hω F N
      (fun d hd => Finset.le_sup (f := fun d => d.2.natAbs + 1) hd) hk.1 hk.2
  filter_upwards [hf] with w hw
  exact graph_acyclic_of_finite _ w hw

end AhlbergHoffman.A2.PartC.StripLimit
