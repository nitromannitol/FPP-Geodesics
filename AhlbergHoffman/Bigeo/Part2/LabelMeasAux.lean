/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part2.BigeoEventAux
public import AhlbergHoffman.R418.Rayb.Busemann

/-!
# Label measurability library, part 1: Busemann limits, rays and bigeodesics as Borel sets

The Busemann function of a path as a `liminf` (`busLim`), its measurability in `(ω, g)`, and the Borel
measurability of the sets of rays, bigeodesics and self-avoiding paths in `Config × paths`.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal

namespace AhlbergHoffman.Bigeo.Part2

/-- The Busemann difference `lim inf_n [T(x, g_n) - T(y, g_n)]`. -/
noncomputable def busLim (ω : Config) (g : ℕ → ℤ × ℤ) (x y : ℤ × ℤ) : ℝ :=
  Filter.liminf (fun n => (passageTime ω x (g n) : ℝ) - passageTime ω y (g n)) Filter.atTop

/-- A function of `ω` and finitely many path values, measurable in `ω` for each value, is measurable
on `Config × paths`. -/
theorem measurable_comp_path2 {ι : Type*} {β : Type*} [MeasurableSpace β]
    {f : Config → ℤ × ℤ → ℤ × ℤ → β} (hf : ∀ x y, Measurable fun ω => f ω x y) (a b : ι) :
    Measurable fun p : Config × (ι → ℤ × ℤ) => f p.1 (p.2 a) (p.2 b) := by
  have h : Measurable fun q : Config × ((ℤ × ℤ) × (ℤ × ℤ)) => f q.1 q.2.1 q.2.2 :=
    measurable_from_prod_countable_left fun y => hf y.1 y.2
  have h2 : Measurable fun p : Config × (ι → ℤ × ℤ) => (p.1, (p.2 a, p.2 b)) :=
    measurable_fst.prodMk
      (((measurable_pi_apply a).comp measurable_snd).prodMk ((measurable_pi_apply b).comp measurable_snd))
  exact h.comp h2

theorem measurable_comp_path1 {ι : Type*} {β : Type*} [MeasurableSpace β]
    {f : Config → ℤ × ℤ → β} (hf : ∀ x, Measurable fun ω => f ω x) (a : ι) :
    Measurable fun p : Config × (ι → ℤ × ℤ) => f p.1 (p.2 a) := by
  have h : Measurable fun q : Config × (ℤ × ℤ) => f q.1 q.2 :=
    measurable_from_prod_countable_left fun y => hf y
  have h2 : Measurable fun p : Config × (ι → ℤ × ℤ) => (p.1, p.2 a) :=
    measurable_fst.prodMk ((measurable_pi_apply a).comp measurable_snd)
  exact h.comp h2

theorem measurable_busDiff (x y : ℤ × ℤ) (n : ℕ) :
    Measurable fun p : Config × (ℕ → ℤ × ℤ) =>
      (passageTime p.1 x (p.2 n) : ℝ) - passageTime p.1 y (p.2 n) :=
  (measurable_comp_path1 (f := fun ω z => (passageTime ω x z : ℝ))
      (fun z => Shape.measurable_passageTime_real x z) n).sub
    (measurable_comp_path1 (f := fun ω z => (passageTime ω y z : ℝ))
      (fun z => Shape.measurable_passageTime_real y z) n)

theorem measurable_busLim (x y : ℤ × ℤ) :
    Measurable fun p : Config × (ℕ → ℤ × ℤ) => busLim p.1 p.2 x y :=
  Measurable.liminf fun n => measurable_busDiff x y n

theorem isBusemann_busLim {ω : Config} {g : ℕ → ℤ × ℤ} (hg : IsRay ω g) :
    IsBusemann ω g (busLim ω g) := by
  obtain ⟨B, hB⟩ := R418.exists_isBusemann ω hg
  have : busLim ω g = B := by
    funext x y
    exact (hB x y).liminf_eq
  rw [this]; exact hB

/-! ### Rays -/

theorem isRay_iff (ω : Config) (g : ℕ → ℤ × ℤ) :
    IsRay ω g ↔ (∀ k, grid.Adj (g k) (g (k + 1))) ∧
      ∀ i n : ℕ, ∑ k ∈ Finset.range n, edgeW ω (g (i + k)) (g (i + k + 1)) =
        passageTime ω (g i) (g (i + n)) := by
  constructor
  · rintro ⟨hg, h⟩
    exact ⟨hg, fun i n => by
      have := h i n
      unfold IsGeodesic at this
      rwa [walkCost_raySegment] at this⟩
  · rintro ⟨hg, h⟩
    refine ⟨hg, fun i n => ?_⟩
    unfold IsGeodesic
    rw [walkCost_raySegment]
    exact h i n

theorem measurableSet_adj_path {ι : Type*} (a b : ι) :
    MeasurableSet {p : Config × (ι → ℤ × ℤ) | grid.Adj (p.2 a) (p.2 b)} := by
  have : Measurable fun p : Config × (ι → ℤ × ℤ) => (p.2 a, p.2 b) :=
    (((measurable_pi_apply a).comp measurable_snd).prodMk ((measurable_pi_apply b).comp measurable_snd))
  exact this (Set.to_countable {q : (ℤ × ℤ) × (ℤ × ℤ) | grid.Adj q.1 q.2}).measurableSet

theorem measurable_pathCost (a : ℕ) (n : ℕ) :
    Measurable fun p : Config × (ℕ → ℤ × ℤ) =>
      ∑ k ∈ Finset.range n, edgeW p.1 (p.2 (a + k)) (p.2 (a + k + 1)) :=
  Finset.measurable_sum _ fun _ _ =>
    measurable_comp_path2 (f := fun ω x y => edgeW ω x y) measurable_edgeW _ _

theorem measurable_passageTime_path (a b : ℕ) :
    Measurable fun p : Config × (ℕ → ℤ × ℤ) => passageTime p.1 (p.2 a) (p.2 b) :=
  measurable_comp_path2 (f := fun ω x y => passageTime ω x y) Shape.measurable_passageTime _ _

theorem measurableSet_isRay : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | IsRay p.1 p.2} := by
  have : {p : Config × (ℕ → ℤ × ℤ) | IsRay p.1 p.2} =
      (⋂ k : ℕ, {p : Config × (ℕ → ℤ × ℤ) | grid.Adj (p.2 k) (p.2 (k + 1))}) ∩
      ⋂ i : ℕ, ⋂ n : ℕ, {p : Config × (ℕ → ℤ × ℤ) |
        ∑ k ∈ Finset.range n, edgeW p.1 (p.2 (i + k)) (p.2 (i + k + 1)) =
          passageTime p.1 (p.2 i) (p.2 (i + n))} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, isRay_iff]
  rw [this]
  refine (MeasurableSet.iInter fun k => measurableSet_adj_path _ _).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun n => ?_)
  exact measurableSet_eq_fun (measurable_pathCost i n) (measurable_passageTime_path i (i + n))

/-! ### Bigeodesics -/

theorem measurable_segCost_path (a : ℤ) (n : ℕ) :
    Measurable fun p : Config × (ℤ → ℤ × ℤ) => segCost p.1 p.2 a n :=
  Finset.measurable_sum _ fun _ _ =>
    measurable_comp_path2 (f := fun ω x y => edgeW ω x y) measurable_edgeW _ _

theorem measurableSet_isBigeodesic :
    MeasurableSet {p : Config × (ℤ → ℤ × ℤ) | IsBigeodesic p.1 p.2} := by
  have : {p : Config × (ℤ → ℤ × ℤ) | IsBigeodesic p.1 p.2} =
      (⋂ i : ℤ, {p : Config × (ℤ → ℤ × ℤ) | grid.Adj (p.2 i) (p.2 (i + 1))}) ∩
      ⋂ a : ℤ, ⋂ n : ℕ, {p : Config × (ℤ → ℤ × ℤ) |
        segCost p.1 p.2 a n = passageTime p.1 (p.2 a) (p.2 (a + n))} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, isBigeodesic_iff]
  rw [this]
  refine (MeasurableSet.iInter fun k => measurableSet_adj_path _ _).inter
    (MeasurableSet.iInter fun a => MeasurableSet.iInter fun n => ?_)
  exact measurableSet_eq_fun (measurable_segCost_path a n)
    (measurable_comp_path2 (f := fun ω x y => passageTime ω x y) Shape.measurable_passageTime _ _)

theorem measurableSet_injective : MeasurableSet {g : ℤ → ℤ × ℤ | Function.Injective g} := by
  have : {g : ℤ → ℤ × ℤ | Function.Injective g} = ⋂ i : ℤ, ⋂ j : ℤ, {g | i ≠ j → g i ≠ g j} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Function.Injective]
    constructor
    · intro h i j hij e; exact hij (h e)
    · intro h i j e; by_contra hij; exact h i j hij e
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [ne_eq, hij, not_false_eq_true, true_implies]
    exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

end AhlbergHoffman.Bigeo.Part2
