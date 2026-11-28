/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamGraph.BorelDArrows
public import AhlbergHoffman.A2.PartE.Route.T2GraphMeasurable
public import AhlbergHoffman.A2.PartE.Route.T2GraphLevels
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics

/-!
# The first neighbour of the tight rays is a Borel function of the cocycle

For an additive dominated cocycle, the `B`-tight geodesic rays from `x` are exactly the infinite
paths all of whose steps are tight successors. The set of such paths is the decreasing intersection
of the closed sets of paths whose first `m` steps are tight successors, and that a path of `m` steps
extends to such an infinite path is a countable union of finite step conditions. With the compactness
argument of `PartE` (`measurable_firstNeighbour_of_levels_route`, replacing König's lemma), the first
neighbour starting a tight ray is a Borel function of `(ω, B)`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace VarParamGraphAux

/-- Adjacent paths from `x` whose first `m` steps are tight successors of `B`. -/
def tightPathSet (ω : Config) (B : Cocycle) (x : Vertex) (m : ℕ) : Set Ray :=
  {γ | γ 0 = x ∧ (∀ k, grid.Adj (γ k) (γ (k + 1))) ∧
    ∀ k < m, IsTightSuccessor ω B (γ k) (γ (k + 1))}

theorem tightPathSet_antitone (ω : Config) (B : Cocycle) (x : Vertex) (m : ℕ) :
    tightPathSet ω B x (m + 1) ⊆ tightPathSet ω B x m :=
  fun _ h => ⟨h.1, h.2.1, fun k hk => h.2.2 k (Nat.lt_succ_of_lt hk)⟩

theorem isClosed_tightPathSet (ω : Config) (B : Cocycle) (x : Vertex) (m : ℕ) :
    IsClosed (tightPathSet ω B x m) := by
  have hc (R : Vertex → Vertex → Prop) (k : ℕ) : IsClosed {γ : Ray | R (γ k) (γ (k + 1))} :=
    IsClosed.preimage (f := fun γ : Ray => (γ k, γ (k + 1)))
      ((continuous_apply k).prodMk (continuous_apply (k + 1)))
      (isClosed_discrete (α := Vertex × Vertex) {p : Vertex × Vertex | R p.1 p.2})
  have h1 : IsClosed {γ : Ray | γ 0 = x} := isClosed_eq (continuous_apply 0) continuous_const
  have h2 : IsClosed {γ : Ray | ∀ k, grid.Adj (γ k) (γ (k + 1))} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun k => hc (fun v w => grid.Adj v w) k
  have h3 : IsClosed {γ : Ray | ∀ k < m, IsTightSuccessor ω B (γ k) (γ (k + 1))} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ => hc (IsTightSuccessor ω B) k
  exact h1.inter (h2.inter h3)

/-- A step of a ray whose cocycle value is the passage time is a tight successor. -/
theorem isTightSuccessor_of_isRay {ω : Config} {g : Ray} (hr : IsRay ω g) {B : Cocycle} (n : ℕ)
    (hB : B (g n) (g (n + 1)) = passageTime ω (g n) (g (n + 1))) :
    IsTightSuccessor ω B (g n) (g (n + 1)) := by
  obtain ⟨ha, hg⟩ := hr
  refine ⟨ha n, hB.trans ?_⟩
  have hh := congrArg ((↑) : NNReal → ℝ) (hg n 1)
  rw [R418.Exist.walkCost_raySegment] at hh
  simpa only [Finset.sum_range_one, add_zero] using hh.symm

/-- For an additive dominated cocycle, the tight rays from `x` are the tight-successor paths. -/
theorem iInter_tightPathSet {ω : Config} {B : Cocycle} {x : Vertex} (hB : Additive B)
    (hdom : ∀ v w : Vertex, |B v w| ≤ (passageTime ω v w : ℝ)) :
    ⋂ m, tightPathSet ω B x m = tightRaysFrom ω B x := by
  ext γ
  simp only [mem_iInter, tightRaysFrom, mem_ofPred_eq, tightPathSet]
  constructor
  · intro h
    have h0 : γ 0 = x := (h 0).1
    obtain ⟨hr, hcal⟩ := PartA.mem_rays_of_isTightSuccessor (ω := ω) (b := B) hB hdom (g := γ)
      fun k => (h (k + 1)).2.2 k (Nat.lt_succ_self k)
    exact ⟨h0, hr, fun k => hcal k (k + 1) (Nat.le_succ k)⟩
  · rintro ⟨h0, hr, hs⟩ m
    obtain ⟨ha, -⟩ := hr.2
    exact ⟨h0, ha, fun k _ => isTightSuccessor_of_isRay hr.2 k (hs k)⟩

theorem grid_adj_add_one (v : Vertex) : grid.Adj v (v + (1, 0)) :=
  PartE.unitStep_adj v 0

/-- The path of the first `m + 1` steps of `q`, continued to the right forever. -/
def extendPath (x : Vertex) (q : List Vertex) (m : ℕ) : Ray := fun k =>
  PartE.t2GraphSeed x q (min k (m + 1)) + (((k - (m + 1) : ℕ) : ℤ), 0)

theorem extendPath_of_le {x : Vertex} {q : List Vertex} {m k : ℕ} (hk : k ≤ m + 1) :
    extendPath x q m k = PartE.t2GraphSeed x q k := by
  simp [extendPath, min_eq_left hk, Nat.sub_eq_zero_of_le hk]

theorem extendPath_of_ge {x : Vertex} {q : List Vertex} {m k : ℕ} (hk : m + 1 ≤ k) :
    extendPath x q m k = PartE.t2GraphSeed x q (m + 1) + (((k - (m + 1) : ℕ) : ℤ), 0) := by
  simp [extendPath, min_eq_right hk]

theorem adj_extendPath {x : Vertex} {q : List Vertex} {m : ℕ}
    (hadj : ∀ k ≤ m, grid.Adj (PartE.t2GraphSeed x q k) (PartE.t2GraphSeed x q (k + 1)))
    (k : ℕ) : grid.Adj (extendPath x q m k) (extendPath x q m (k + 1)) := by
  by_cases hk : k ≤ m
  · rw [extendPath_of_le (by omega), extendPath_of_le (by omega)]
    exact hadj k hk
  · rw [extendPath_of_ge (by omega), extendPath_of_ge (by omega)]
    have : (((k + 1 - (m + 1) : ℕ) : ℤ), (0 : ℤ)) = (((k - (m + 1) : ℕ) : ℤ), (0 : ℤ)) + (1, 0) := by
      refine Prod.ext ?_ rfl
      simp only [Prod.fst_add]
      omega
    rw [this, ← add_assoc]
    exact grid_adj_add_one _

/-- A seed of a prefix agrees with a path with that prefix. -/
theorem seed_eq_of_prefix {γ : Ray} {x : Vertex} {q : List Vertex} (h0 : γ 0 = x)
    (hq : ∀ i (hi : i < q.length), γ (i + 1) = q[i]) {k : ℕ} (hk : k ≤ q.length) :
    γ k = PartE.t2GraphSeed x q k := by
  rcases k with _ | j
  · simp [PartE.t2GraphSeed, h0]
  · have hj : j < q.length := by omega
    simp [PartE.t2GraphSeed, hq j hj, hj]

/-- A tight-successor path of `m` steps from `x` starting with `y` is a finite path condition. -/
theorem nonempty_tightPathSet_iff {ω : Config} {B : Cocycle} {x y : Vertex} {m : ℕ} :
    (tightPathSet ω B x m ∩ {γ | γ 1 = y}).Nonempty ↔ ∃ q : List Vertex, q.length = m + 1 ∧
      q[0]? = some y ∧
      (∀ k ≤ m, grid.Adj (PartE.t2GraphSeed x q k) (PartE.t2GraphSeed x q (k + 1))) ∧
      ∀ k < m, IsTightSuccessor ω B (PartE.t2GraphSeed x q k) (PartE.t2GraphSeed x q (k + 1)) := by
  constructor
  · rintro ⟨γ, ⟨h0, ha, ht⟩, h1⟩
    have hlen : (PartD.pathPrefix γ (m + 1)).length = m + 1 := PartD.length_pathPrefix γ (m + 1)
    have hq : ∀ i (hi : i < (PartD.pathPrefix γ (m + 1)).length), γ (i + 1) =
        (PartD.pathPrefix γ (m + 1))[i] := fun i hi => (PartD.getElem_pathPrefix γ (m + 1) i hi).symm
    refine ⟨PartD.pathPrefix γ (m + 1), hlen, ?_, fun k hk => ?_, fun k hk => ?_⟩
    · rw [List.getElem?_eq_getElem (by rw [hlen]; omega), PartD.getElem_pathPrefix]
      exact congrArg some h1
    · rw [← seed_eq_of_prefix h0 hq (by omega), ← seed_eq_of_prefix h0 hq (by omega)]
      exact ha k
    · rw [← seed_eq_of_prefix h0 hq (by omega), ← seed_eq_of_prefix h0 hq (by omega)]
      exact ht k hk
  · rintro ⟨q, hlen, hq0, hadj, ht⟩
    refine ⟨extendPath x q m, ⟨?_, adj_extendPath hadj, fun k hk => ?_⟩, ?_⟩
    · rw [extendPath_of_le (by omega)]
      simp [PartE.t2GraphSeed]
    · rw [extendPath_of_le (by omega), extendPath_of_le (by omega)]
      exact ht k hk
    · show extendPath x q m 1 = y
      rw [extendPath_of_le (by omega)]
      have h0 : 0 < q.length := by omega
      simp [PartE.t2GraphSeed, List.getD_eq_getElem?_getD, hq0]

theorem measurableSet_isTightSuccessor {α : Type*} [MeasurableSpace α] {ωf : α → Config}
    {Bf : α → Cocycle} (hω : Measurable ωf) (hB : ∀ v w, Measurable fun a => Bf a v w)
    (v w : Vertex) : MeasurableSet {a | IsTightSuccessor (ωf a) (Bf a) v w} := by
  by_cases h : grid.Adj v w
  · have hm : Measurable fun a => ((ωf a ⟨s(v, w), h⟩ : NNReal) : ℝ) :=
      ((measurable_pi_apply _).comp hω).coe_nnreal_real
    convert measurableSet_eq_fun (hB v w) hm using 1
    ext a
    exact ⟨fun ⟨_, e⟩ => e, fun e => ⟨h, e⟩⟩
  · have : {a | IsTightSuccessor (ωf a) (Bf a) v w} = ∅ := by
      ext a
      exact ⟨fun ⟨h', _⟩ => absurd h' h, fun h' => h'.elim⟩
    rw [this]
    exact MeasurableSet.empty

theorem measurableSet_forall_lt' {α : Type*} [MeasurableSpace α] (m : ℕ) {p : ℕ → α → Prop}
    (h : ∀ k < m, MeasurableSet {a | p k a}) : MeasurableSet {a | ∀ k < m, p k a} :=
  PartE.t2Graph_measurableSet_forall_lt m h

open scoped Classical in
/-- The first neighbour starting a tight ray is a Borel function of `(ω, B)` on a Borel set where
`B` is additive and dominated. -/
theorem measurable_firstNeighbour_tight {α : Type*} [MeasurableSpace α] {A : Set α}
    (hA : MeasurableSet A) (x : Vertex) {ωf : α → Config} {Bf : α → Cocycle}
    (hω : Measurable ωf) (hB : ∀ v w, Measurable fun a => Bf a v w)
    (hgood : ∀ a ∈ A, Additive (Bf a) ∧
      ∀ v w : Vertex, |Bf a v w| ≤ (passageTime (ωf a) v w : ℝ)) :
    Measurable (fun a => if a ∈ A then PartE.firstNeighbour (tightRaysFrom (ωf a) (Bf a) x) x
      else 0) := by
  classical
  have h := PartE.measurable_firstNeighbour_of_levels_route A hA x
    (fun a m => tightPathSet (ωf a) (Bf a) x m) (fun _ => univ) (fun _ => MeasurableSet.univ)
    (fun _ => Subset.rfl) (fun a m => tightPathSet_antitone _ _ _ _)
    (fun a m γ hγ => ⟨hγ.1, hγ.2.1⟩) (fun a _ => ⟨0, mem_univ _⟩)
    (fun a _ m _ => isClosed_tightPathSet _ _ _ _) ?_
  · convert h using 1
    funext a
    by_cases ha : a ∈ A
    · rw [ite_eq_left ha, ite_eq_left ha, iInter_tightPathSet (hgood a ha).1 (hgood a ha).2]
    · rw [ite_eq_right ha, ite_eq_right ha]
  · intro m y
    have heq : {a | a ∈ A ∧ a ∈ (univ : Set α) ∧
        (tightPathSet (ωf a) (Bf a) x m ∩ {γ | γ 1 = y}).Nonempty} =
        A ∩ ⋃ q : List Vertex, ({a : α | q.length = m + 1 ∧ q[0]? = some y ∧
          ∀ k ≤ m, grid.Adj (PartE.t2GraphSeed x q k) (PartE.t2GraphSeed x q (k + 1))} ∩
          {a | ∀ k < m, IsTightSuccessor (ωf a) (Bf a) (PartE.t2GraphSeed x q k)
            (PartE.t2GraphSeed x q (k + 1))}) := by
      ext a
      simp only [mem_ofPred_eq, mem_univ, true_and, mem_inter_iff, mem_iUnion,
        nonempty_tightPathSet_iff, and_assoc]
    rw [heq]
    refine hA.inter (MeasurableSet.iUnion fun q => (MeasurableSet.const _).inter ?_)
    exact measurableSet_forall_lt' m fun k _ => measurableSet_isTightSuccessor hω hB _ _

end VarParamGraphAux

end AhlbergHoffman.A2.PartF
