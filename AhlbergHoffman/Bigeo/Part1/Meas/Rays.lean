/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.Statements.IsRay
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.R418.Basic.Family

/-!
# Measurability of the ray and bigeodesic sets

The sets of pairs `(ω, g)` with `g` a ray, respectively a bigeodesic, of `ω`, and the set of pairs
of coalescing paths, are measurable.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace AhlbergHoffman.Bigeo.Part1

open AhlbergHoffman

open Classical in
/-- The weight of the edge `{a, b}`, or `0` if `a, b` are not adjacent. -/
noncomputable def edgeWeightMeas (ω : Config) (a b : ℤ × ℤ) : ℝ≥0 :=
  if h : grid.Adj a b then ω ⟨s(a, b), h⟩ else 0

theorem measurable_edgeWeightMeas (a b : ℤ × ℤ) : Measurable fun ω : Config => edgeWeightMeas ω a b := by
  unfold edgeWeightMeas
  by_cases h : grid.Adj a b
  · simp only [h, dite_true]
    exact measurable_pi_apply _
  · simp [h]

/-- Measurability in `(ω, g)` of a quantity depending on two coordinates of `g`. -/
theorem measurable_two_coords {X Y β : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace β] (f : X → ℤ × ℤ → ℤ × ℤ → β) (hf : ∀ a b, Measurable fun x => f x a b)
    {φ : Y → X} (hφ : Measurable φ) {u v : Y → ℤ × ℤ} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun y => f (φ y) (u y) (v y) := by
  have h : Measurable fun p : X × ((ℤ × ℤ) × (ℤ × ℤ)) => f p.1 p.2.1 p.2.2 :=
    measurable_from_prod_countable_left fun y => hf y.1 y.2
  exact h.comp (hφ.prodMk (hu.prodMk hv))

theorem measurable_coord {Y : Type*} [MeasurableSpace Y] {G : Y → ℕ → ℤ × ℤ}
    (hG : Measurable G) (k : ℕ) : Measurable fun y => G y k :=
  (measurable_pi_apply k).comp hG

theorem walkCost_raySegment (ω : Config) (g : ℕ → ℤ × ℤ)
    (hg : ∀ k, grid.Adj (g k) (g (k + 1))) (i n : ℕ) :
    walkCost ω (raySegment g hg i n) =
      ∑ j ∈ Finset.range n, edgeWeightMeas ω (g (i + j)) (g (i + j + 1)) := by
  induction n with
  | zero => simp [raySegment, walkCost]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold walkCost
    rw [raySegment, SimpleGraph.Walk.darts_concat]
    simp only [List.concat_eq_append, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    congr 1
    simp [edgeWeightMeas, hg (i + n), SimpleGraph.Dart.edge]
    rfl

theorem isRay_iff (ω : Config) (g : ℕ → ℤ × ℤ) :
    IsRay ω g ↔ (∀ k, grid.Adj (g k) (g (k + 1))) ∧ ∀ i n : ℕ,
      ∑ j ∈ Finset.range n, edgeWeightMeas ω (g (i + j)) (g (i + j + 1)) =
        passageTime ω (g i) (g (i + n)) := by
  constructor
  · rintro ⟨hg, h⟩
    exact ⟨hg, fun i n => by rw [← walkCost_raySegment ω g hg]; exact h i n⟩
  · rintro ⟨hg, h⟩
    exact ⟨hg, fun i n => by
      unfold IsGeodesic
      rw [walkCost_raySegment ω g hg]; exact h i n⟩

theorem measurableSet_adj_path : MeasurableSet {g : ℕ → ℤ × ℤ | ∀ k, grid.Adj (g k) (g (k + 1))} := by
  have : {g : ℕ → ℤ × ℤ | ∀ k, grid.Adj (g k) (g (k + 1))} =
      ⋂ k, (fun g : ℕ → ℤ × ℤ => (g k, g (k + 1))) ⁻¹' {p | grid.Adj p.1 p.2} := by
    ext g; simp
  rw [this]
  refine MeasurableSet.iInter fun k => ?_
  exact ((measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))) (MeasurableSet.of_discrete)

theorem measurableSet_isRay : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | IsRay p.1 p.2} := by
  have : {p : Config × (ℕ → ℤ × ℤ) | IsRay p.1 p.2} =
      (Prod.snd ⁻¹' {g : ℕ → ℤ × ℤ | ∀ k, grid.Adj (g k) (g (k + 1))}) ∩
      ⋂ i : ℕ, ⋂ n : ℕ, {p : Config × (ℕ → ℤ × ℤ) |
        ∑ j ∈ Finset.range n, edgeWeightMeas p.1 (p.2 (i + j)) (p.2 (i + j + 1)) =
          passageTime p.1 (p.2 i) (p.2 (i + n))} := by
    ext p
    simp only [Set.mem_ofPred_eq, isRay_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
  rw [this]
  refine (measurable_snd measurableSet_adj_path).inter ?_
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun n => ?_
  refine measurableSet_eq_fun ?_ ?_
  · refine Finset.measurable_sum _ fun j _ => ?_
    exact measurable_two_coords (fun ω a b => edgeWeightMeas ω a b) measurable_edgeWeightMeas
      measurable_fst (measurable_coord measurable_snd _) (measurable_coord measurable_snd _)
  · exact measurable_two_coords (fun ω a b => passageTime ω a b)
      (fun a b => Shape.measurable_passageTime a b) measurable_fst
      (measurable_coord measurable_snd _) (measurable_coord measurable_snd _)

theorem measurableSet_isBigeodesic :
    MeasurableSet {p : Config × (ℤ → ℤ × ℤ) | IsBigeodesic p.1 p.2} := by
  have : {p : Config × (ℤ → ℤ × ℤ) | IsBigeodesic p.1 p.2} =
      ⋂ i : ℤ, (fun p : Config × (ℤ → ℤ × ℤ) => (p.1, fun k : ℕ => p.2 (i + k))) ⁻¹'
        {p : Config × (ℕ → ℤ × ℤ) | IsRay p.1 p.2} := by
    ext p; simp [IsBigeodesic]
  rw [this]
  refine MeasurableSet.iInter fun i => ?_
  refine (Measurable.prodMk measurable_fst (Measurable.of_eval fun k => ?_)) measurableSet_isRay
  exact (measurable_pi_apply (i + k)).comp measurable_snd

theorem measurableSet_coalesce :
    MeasurableSet {p : (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) | R418.Coalesce p.1 p.2} := by
  have : {p : (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) | R418.Coalesce p.1 p.2} =
      ⋃ a : ℕ, ⋃ b : ℕ, ⋂ n : ℕ, {p | p.1 (a + n) = p.2 (b + n)} := by
    ext p; simp [R418.Coalesce]
  rw [this]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => MeasurableSet.iInter fun n => ?_
  exact measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_fst)
    ((measurable_pi_apply _).comp measurable_snd)

end AhlbergHoffman.Bigeo.Part1
