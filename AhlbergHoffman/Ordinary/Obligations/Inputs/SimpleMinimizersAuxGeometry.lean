/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Infra.Shape.Theorem
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Infra.Planar.Lattice
public import Mathlib.Data.Set.Finite.List

/-!
# Finite passage-time balls and simple minimizers

On a configuration satisfying the shape-theorem limit at the origin, every passage-time ball
`{w | T(x, w) ≤ M}` is finite (triangle inequality and `T(0, w) ≥ (c / 2) |w|` eventually). A walk of cost
at most `M` from `x` stays in such a ball, loop erasure does not increase the cost, and only finitely many paths
live in a finite ball, so the infimum over walks is attained by a path.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped NNReal

namespace AhlbergHoffman.Ordinary.SimpleMinimizersAux

open AhlbergHoffman

/-! ### Walk costs -/

theorem walkCost_append (ω : Config) {u v w : ℤ × ℤ} (p : grid.Walk u v) (q : grid.Walk v w) :
    walkCost ω (p.append q) = walkCost ω p + walkCost ω q := by
  simp [walkCost, SimpleGraph.Walk.darts_append, List.map_append, List.sum_append]

theorem passageTime_le_walkCost (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    passageTime ω u v ≤ walkCost ω p :=
  ciInf_le (OrderBot.bddBelow _) p

/-- Loop erasure does not increase the cost. -/
theorem walkCost_bypass_le (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    walkCost ω p.bypass ≤ walkCost ω p := by
  unfold walkCost
  exact (p.darts_bypass_sublist_darts.map _).sum_le_sum fun _ _ => zero_le

/-- Every vertex of a walk is reached from its start at a cost at most the cost of the walk. -/
theorem passageTime_le_walkCost_of_mem_support (ω : Config) {x y : ℤ × ℤ} (p : grid.Walk x y)
    {w : ℤ × ℤ} (hw : w ∈ p.support) : passageTime ω x w ≤ walkCost ω p := by
  calc passageTime ω x w ≤ walkCost ω (p.takeUntil w hw) := passageTime_le_walkCost ω _
    _ ≤ walkCost ω (p.takeUntil w hw) + walkCost ω (p.dropUntil w hw) := le_self_add
    _ = walkCost ω p := by rw [← walkCost_append, p.take_spec hw]

theorem grid_connected : grid.Connected := by
  rw [show grid = Planar.squareLattice from Planar.squareLattice_eq_fromRel.symm]
  exact Planar.squareLattice_connected

/-! ### Finite balls -/

/-- **Finite passage-time balls.** On a configuration satisfying the shape-theorem limit at the origin,
`{w | T(x, w) ≤ M}` is finite for every `x` and `M`. -/
theorem finite_ball {μ : PlaneNorm} {ω : Config}
    (hω : Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖)
      cofinite (𝓝 0)) (x : ℤ × ℤ) (M : ℝ≥0) : {w : ℤ × ℤ | passageTime ω x w ≤ M}.Finite := by
  obtain ⟨c, hc, hcμ⟩ := Convex.exists_pos_mul_norm_le μ.2
  set K : ℝ := (passageTime ω 0 x : ℝ) + M with hK
  have h1 : ∀ᶠ z : ℤ × ℤ in cofinite,
      |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖ < c / 2 :=
    hω.eventually (gt_mem_nhds (by positivity))
  have h2 : ∀ᶠ z : ℤ × ℤ in cofinite, max (2 * K / c) 0 < ‖toPlane z‖ :=
    Shape.tendsto_norm_toPlane_cofinite.eventually (eventually_gt_atTop _)
  have h3 : ∀ᶠ z : ℤ × ℤ in cofinite, K < passageTime ω 0 z := by
    filter_upwards [h1, h2] with z hz1 hz2
    have hpos : 0 < ‖toPlane z‖ := lt_of_le_of_lt (le_max_right _ _) hz2
    have hgt : 2 * K / c < ‖toPlane z‖ := lt_of_le_of_lt (le_max_left _ _) hz2
    rw [div_lt_iff₀ hpos] at hz1
    have hμz := hcμ (toPlane z)
    have habs := (abs_lt.1 hz1).1
    rw [div_lt_iff₀ hc] at hgt
    nlinarith
  rw [eventually_cofinite] at h3
  refine h3.subset fun w hw => ?_
  simp only [mem_ofPred_eq] at hw ⊢
  rw [not_lt]
  have htri := Shape.passageTime_triangle ω 0 x w
  have hle : (passageTime ω 0 w : ℝ) ≤ passageTime ω 0 x + passageTime ω x w := by
    exact_mod_cast htri
  have hM : (passageTime ω x w : ℝ) ≤ M := by exact_mod_cast hw
  linarith

/-! ### Finitely many paths in a finite set -/

theorem exists_list_map_val {B : Set (ℤ × ℤ)} (l : List (ℤ × ℤ)) (hl : ∀ a ∈ l, a ∈ B) :
    ∃ l' : List B, l'.map Subtype.val = l ∧ l'.length = l.length := by
  induction l with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons a l ih =>
    obtain ⟨l', h1, h2⟩ := ih fun b hb => hl b (List.mem_cons_of_mem a hb)
    exact ⟨⟨a, hl a List.mem_cons_self⟩ :: l', by simp [h1], by simp [h2]⟩

/-- Finitely many paths with all vertices in a finite set. -/
theorem finite_paths {B : Set (ℤ × ℤ)} (hB : B.Finite) (x y : ℤ × ℤ) :
    {p : grid.Walk x y | p.IsPath ∧ ∀ w ∈ p.support, w ∈ B}.Finite := by
  have : Finite B := hB.to_subtype
  set n := hB.toFinset.card with hn
  have hS : {l : List (ℤ × ℤ) | l.length ≤ n ∧ ∀ a ∈ l, a ∈ B}.Finite := by
    refine ((List.finite_length_le B n).image (List.map Subtype.val)).subset ?_
    rintro l ⟨hlen, hl⟩
    obtain ⟨l', h1, h2⟩ := exists_list_map_val l hl
    exact ⟨l', by simpa [h2] using hlen, h1⟩
  refine Set.Finite.of_finite_image (f := SimpleGraph.Walk.support) (hS.subset ?_)
    (fun p _ q _ h => SimpleGraph.Walk.ext_support h)
  rintro _ ⟨p, ⟨hp, hpB⟩, rfl⟩
  refine ⟨?_, hpB⟩
  have hnd : p.support.Nodup := hp.support_nodup
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_le_card fun a ha => ?_
  rw [List.mem_toFinset] at ha
  exact hB.mem_toFinset.2 (hpB a ha)

/-! ### The minimizer -/

/-- If every passage-time ball is finite, any two sites are joined by a geodesic path. -/
theorem exists_isPath_isGeodesic (ω : Config)
    (hfin : ∀ (x : ℤ × ℤ) (M : ℝ≥0), {w : ℤ × ℤ | passageTime ω x w ≤ M}.Finite)
    (x y : ℤ × ℤ) : ∃ p : grid.Walk x y, p.IsPath ∧ IsGeodesic ω p := by
  obtain ⟨q⟩ := grid_connected.preconnected x y
  have : Nonempty (grid.Walk x y) := ⟨q⟩
  obtain ⟨q0, hq0⟩ := exists_lt_of_ciInf_lt (f := fun p : grid.Walk x y => walkCost ω p)
    (show passageTime ω x y < passageTime ω x y + 1 from lt_add_one _)
  set M : ℝ≥0 := passageTime ω x y + 1 with hM
  have hB := hfin x M
  have hbyp : ∀ p : grid.Walk x y, walkCost ω p ≤ M →
      p.bypass ∈ {p : grid.Walk x y | p.IsPath ∧ ∀ w ∈ p.support, w ∈ {w | passageTime ω x w ≤ M}} := by
    intro p hp
    refine ⟨p.bypass_isPath, fun w hw => ?_⟩
    have hw' : w ∈ p.support := p.support_bypass_subset_support hw
    exact (passageTime_le_walkCost_of_mem_support ω p hw').trans hp
  obtain ⟨p, ⟨hpath, hpB⟩, hmin⟩ := Set.exists_min_image _ (fun p : grid.Walk x y => walkCost ω p)
    (finite_paths hB x y) ⟨q0.bypass, hbyp q0 hq0.le⟩
  refine ⟨p, hpath, le_antisymm ?_ (passageTime_le_walkCost ω p)⟩
  refine le_ciInf fun r => ?_
  by_cases hr : walkCost ω r ≤ M
  · exact (hmin _ (hbyp r hr)).trans (walkCost_bypass_le ω r)
  · rw [not_le] at hr
    exact (hmin _ (hbyp q0 hq0.le)).trans ((walkCost_bypass_le ω q0).trans (hq0.le.trans hr.le))

end AhlbergHoffman.Ordinary.SimpleMinimizersAux
