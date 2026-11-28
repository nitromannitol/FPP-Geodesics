/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.Basic
public import AhlbergHoffman.R418.Metric.PathEdges
public import CurvatureVariance.Infra.Percolation.Lattice

/-!
# Helpers for finite balls and unique geodesics

* Finite balls: with a norm `μ ≥ c |·|` and the shape estimate at the origin, `T(0, y) ≥ (c/2) |y|` for all
  but finitely many `y`, and `T(x, y) ≥ T(0, y) - T(0, x)`, so every ball `{T(x, ·) ≤ r}` is finite;
* existence of geodesics: with finite balls at `u`, the paths of cost at most that of a fixed walk `p₀` stay in a finite
  ball, hence are short; short walks form a finite set (through the bridge to the locally finite
  lattice of FPP-variance); loop erasure does not increase the cost, so a cheapest such path is a
  geodesic;
* no ties: two distinct simple paths with the same endpoints have different edge sets
  (`R418.eq_of_edges_toFinset_eq`), so A2 (iv) and a countable union give no ties.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- **Finite balls (helper).** -/
theorem finite_passageTime_le_of_tendsto' (μ : PlaneNorm) (ω : Config)
    (h : Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖)
      cofinite (𝓝 0))
    (x : ℤ × ℤ) (r : ℝ) : {y : ℤ × ℤ | (passageTime ω x y : ℝ) ≤ r}.Finite := by
  obtain ⟨c, hc, hcμ⟩ := Convex.exists_pos_mul_norm_le μ.2
  have hev := h.eventually (eventually_lt_nhds (half_pos hc))
  rw [eventually_cofinite] at hev
  set R : ℝ := 2 * (|r| + passageTime ω 0 x) / c with hRdef
  have hball : {y : ℤ × ℤ | ‖toPlane y‖ ≤ R}.Finite := by
    refine (Shape.box ⌈R⌉₊).finite_toSet.subset fun y hy => Shape.mem_box ?_
    have h1 := (Shape.supNorm_le_norm_toPlane y).trans (hy.trans (Nat.le_ceil R))
    exact_mod_cast h1
  refine (hev.union hball).subset fun y hy => ?_
  simp only [mem_ofPred_eq] at hy
  by_cases hyF : |(passageTime ω 0 y : ℝ) - μ.1 (toPlane y)| / ‖toPlane y‖ < c / 2
  · right
    simp only [mem_ofPred_eq]
    have hT0 : (0 : ℝ) ≤ passageTime ω 0 x := NNReal.coe_nonneg _
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [Shape.toPlane_zero, norm_zero, hRdef]
      positivity
    · have hn : 0 < ‖toPlane y‖ := norm_pos_iff.2 (Shape.toPlane_ne_zero hy0)
      rw [div_lt_iff₀ hn] at hyF
      have t1 : (passageTime ω 0 y : ℝ) ≤ passageTime ω 0 x + passageTime ω x y := by
        exact_mod_cast Shape.passageTime_triangle ω 0 x y
      have hμy := hcμ (toPlane y)
      have habs := neg_abs_le ((passageTime ω 0 y : ℝ) - μ.1 (toPlane y))
      have hr := le_abs_self r
      rw [hRdef, le_div_iff₀ hc]
      nlinarith
  · left
    exact hyF

theorem walkCost_append (ω : Config) {u v w : ℤ × ℤ} (p : grid.Walk u v) (q : grid.Walk v w) :
    walkCost ω (p.append q) = walkCost ω p + walkCost ω q := by
  simp [walkCost, SimpleGraph.Walk.darts_append, List.map_append, List.sum_append]

/-- Loop erasure does not increase the cost. -/
theorem walkCost_bypass_le (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    walkCost ω p.bypass ≤ walkCost ω p := by
  unfold walkCost
  exact (p.darts_bypass_sublist_darts.map _).sum_le_sum fun _ _ => zero_le

/-- Every vertex `y` of a walk from `u` has `T(u, y)` at most the cost of the walk. -/
theorem passageTime_le_of_mem_support (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v)
    {y : ℤ × ℤ} (hy : y ∈ p.support) : passageTime ω u y ≤ walkCost ω p := by
  classical
  have h := p.take_spec hy
  calc passageTime ω u y ≤ walkCost ω (p.takeUntil y hy) := Shape.passageTime_le_walkCost ω _
    _ ≤ walkCost ω (p.takeUntil y hy) + walkCost ω (p.dropUntil y hy) := le_add_of_nonneg_right
        zero_le
    _ = walkCost ω p := by rw [← walkCost_append, h]

/-- The walks of length less than `n` between two vertices form a finite set. -/
theorem finite_setOf_length_lt (u v : ℤ × ℤ) (n : ℕ) :
    {p : grid.Walk u v | p.length < n}.Finite := by
  classical
  have hfin := ((CurvatureVariance.latticeGraph 1).finsetWalkLengthLT n (Bridge.toVertex u)
      (Bridge.toVertex v)).finite_toSet
  refine (hfin.preimage (Bridge.walkEquiv u v).injective.injOn).subset fun p hp => ?_
  simp only [Set.mem_preimage, Finset.mem_coe, SimpleGraph.mem_finsetWalkLengthLT_iff,
    Bridge.length_walkEquiv]
  exact hp

theorem nonempty_walk (u v : ℤ × ℤ) : Nonempty (grid.Walk u v) := by
  obtain ⟨q⟩ := (CurvatureVariance.Infra.Percolation.latticeGraph_connected 1).preconnected
    (Bridge.toVertex u) (Bridge.toVertex v)
  exact ⟨(Bridge.walkEquiv u v).symm q⟩

/-- **Existence of geodesics (helper).** Finite balls give geodesic simple paths. -/
theorem exists_isPath_isGeodesic_of_finite' (ω : Config) (u : ℤ × ℤ)
    (h : ∀ r : ℝ, {y : ℤ × ℤ | (passageTime ω u y : ℝ) ≤ r}.Finite) (v : ℤ × ℤ) :
    ∃ p : grid.Walk u v, p.IsPath ∧ IsGeodesic ω p := by
  classical
  obtain ⟨p₀⟩ := nonempty_walk u v
  have : Nonempty (grid.Walk u v) := ⟨p₀⟩
  set C : ℝ := (walkCost ω p₀ : ℝ) with hCdef
  set B := (h C).toFinset with hB
  set n := B.card + 1 with hn
  have hshort : ∀ q : grid.Walk u v, q.IsPath → (walkCost ω q : ℝ) ≤ C → q.length < n := by
    intro q hq hqC
    have hsub : q.support.toFinset ⊆ B := by
      intro y hy
      rw [List.mem_toFinset] at hy
      rw [hB, Set.Finite.mem_toFinset]
      show (passageTime ω u y : ℝ) ≤ C
      have h1 : (passageTime ω u y : ℝ) ≤ walkCost ω q := by
        exact_mod_cast passageTime_le_of_mem_support ω q hy
      exact h1.trans hqC
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hq.support_nodup, SimpleGraph.Walk.length_support] at hcard
    omega
  set S := (finite_setOf_length_lt u v n).toFinset.filter (·.IsPath) with hS
  have hred : ∀ r : grid.Walk u v, r.bypass ∈ S ∨ C < walkCost ω r := by
    intro r
    by_cases hC : (walkCost ω r.bypass : ℝ) ≤ C
    · left
      rw [hS, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨hshort _ r.bypass_isPath hC, r.bypass_isPath⟩
    · right
      push Not at hC
      exact hC.trans_le (by exact_mod_cast walkCost_bypass_le ω r)
  have hp0S : p₀.bypass ∈ S := (hred p₀).resolve_right (by
    have : (walkCost ω p₀ : ℝ) ≤ C := le_rfl
    exact not_lt.2 this)
  obtain ⟨p, hpS, hmin⟩ := S.exists_min_image (fun r => walkCost ω r) ⟨_, hp0S⟩
  have hp : ∀ r : grid.Walk u v, walkCost ω p ≤ walkCost ω r := by
    intro r
    rcases hred r with h' | h'
    · exact (hmin _ h').trans (walkCost_bypass_le ω r)
    · refine ((hmin _ hp0S).trans (walkCost_bypass_le ω p₀)).trans ?_
      have : (walkCost ω p₀ : ℝ) ≤ walkCost ω r := h'.le
      exact_mod_cast this
  exact ⟨p, (Finset.mem_filter.1 hpS).2,
    le_antisymm (le_ciInf hp) (Shape.passageTime_le_walkCost ω p)⟩

/-- **No ties (helper).** No ties between simple paths with the same endpoints. -/
theorem ae_walkCost_ne_of_hasNoTies' {P : Measure Config} (hties : HasNoTies P) :
    ∀ᵐ ω ∂P, ∀ (u v : ℤ × ℤ) (p q : grid.Walk u v), p.IsPath → q.IsPath → p ≠ q →
      walkCost ω p ≠ walkCost ω q := by
  classical
  rw [ae_all_iff]; intro u
  rw [ae_all_iff]; intro v
  rw [ae_all_iff]; intro p
  rw [ae_all_iff]; intro q
  by_cases hpq : p.IsPath ∧ q.IsPath ∧ p ≠ q
  · obtain ⟨hp, hq, hne⟩ := hpq
    have hE : {e | e ∈ p.edges} ≠ {e | e ∈ q.edges} := by
      intro hEq
      apply hne
      refine R418.eq_of_edges_toFinset_eq p q hp hq ?_
      ext x
      simp only [List.mem_toFinset]
      exact Set.ext_iff.1 hEq x
    have h0 := hties u v u v p q hp hq hE
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω _ _ _ using hω
  · exact Filter.Eventually.of_forall fun ω hp hq hne => absurd ⟨hp, hq, hne⟩ hpq

end AhlbergHoffman.A2
