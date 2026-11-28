/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.Infra.RayGlue
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Filter.Finite
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Helpers for `exists_blockHit_of_small_excess`

Pathwise facts used in the escape-hit argument (Part IV, (6.2) and Section 6):

* `escapeHit_lineSegmentCost_eq`: on a bigeodesic `q`, the cost of the segment `q[i, j]` is `T(q_i, q_j)`;
* `escapeHit_geodesic_split`: a vertex of a geodesic splits the passage time additively;
* `escapeHit_exists_hit`: for a large index `N`, if the excess of `y` is below the block bound, the route
  `Geo(q_{-N}, y) ++ Geo(y, q_N)` meets the block interval;
* `escapeHit_exists_frequent_hit`: one site `w` and one leg are hit for infinitely many `N`;
* `escapeHit_eq_busemann_of_frequent`: along such `N` cancellation gives `T(y, w) = B_σ(y, w)`.
-/

public section

open Filter Set Topology
open scoped NNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- The cost of the segment of a nearest-neighbour path, as a sum over `Finset.range`. -/
theorem escapeHit_walkCost_raySegment (ω : Config) (g : ℕ → ℤ × ℤ)
    (hg : ∀ k, grid.Adj (g k) (g (k + 1))) (i n : ℕ) :
    (walkCost ω (raySegment g hg i n) : ℝ) =
      ∑ k ∈ Finset.range n, (ω ⟨s(g (i + k), g (i + k + 1)), hg (i + k)⟩ : ℝ) := by
  induction n with
  | zero => simp [raySegment, walkCost]
  | succ n ih =>
    rw [raySegment, SimpleGraph.Walk.concat_eq_append, Glue.walkCost_append, NNReal.coe_add, ih,
      Finset.sum_range_succ]
    simp [walkCost]
    rfl

/-- The segment cost `lineSegmentCost` as a sum over `Finset.range`. -/
theorem escapeHit_lineSegmentCost_eq_sum_range (ω : Config) (q : ℤ → ℤ × ℤ)
    (hq : ∀ k, grid.Adj (q k) (q (k + 1))) (i : ℤ) (n : ℕ) :
    lineSegmentCost ω q hq i (i + n) =
      ∑ k ∈ Finset.range n, (ω ⟨s(q (i + k), q (i + k + 1)), hq (i + k)⟩ : ℝ) := by
  unfold lineSegmentCost
  rw [Int.Ico_eq_finset_map, Finset.sum_map]
  simp

/-- On a bigeodesic the cost of a segment is the passage time between its endpoints. -/
theorem escapeHit_lineSegmentCost_eq (ω : Config) (q : ℤ → ℤ × ℤ)
    (hq : ∀ k, grid.Adj (q k) (q (k + 1))) (hbi : IsBigeodesic ω q) (i j : ℤ) (hij : i ≤ j) :
    lineSegmentCost ω q hq i j = passageTime ω (q i) (q j) := by
  obtain ⟨n, rfl⟩ := Int.le.dest hij
  obtain ⟨hg, hgeo⟩ := hbi i
  have h1 := hgeo 0 n
  unfold IsGeodesic at h1
  have h2 := escapeHit_walkCost_raySegment ω (fun k : ℕ => q (i + k)) hg 0 n
  rw [escapeHit_lineSegmentCost_eq_sum_range]
  have h3 : (passageTime ω (q (i + ((0 : ℕ) : ℤ))) (q (i + ((0 + n : ℕ) : ℤ))) : ℝ) =
      passageTime ω (q i) (q (i + n)) := by simp
  rw [← h3, ← h1, h2]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  apply Subtype.ext
  simp [add_assoc]

/-- A vertex of a geodesic splits the passage time additively. -/
theorem escapeHit_geodesic_split (ω : Config) {x v z : ℤ × ℤ} (G : grid.Walk x v)
    (hG : IsGeodesic ω G) (hz : z ∈ G.support) :
    (passageTime ω x z : ℝ) + passageTime ω z v = passageTime ω x v := by
  have hs := G.take_spec hz
  have hc : walkCost ω G = walkCost ω (G.takeUntil z hz) + walkCost ω (G.dropUntil z hz) := by
    conv_lhs => rw [← hs]
    exact Glue.walkCost_append ω _ _
  have h1 := Glue.passageTime_le ω (G.takeUntil z hz)
  have h2 := Glue.passageTime_le ω (G.dropUntil z hz)
  have h3 := Shape.passageTime_triangle ω x z v
  unfold IsGeodesic at hG
  have h4 : passageTime ω x z + passageTime ω z v = passageTime ω x v :=
    le_antisymm (by rw [← hG, hc]; exact add_le_add h1 h2) h3
  exact_mod_cast h4

/-- For `N > b` and small excess, the route `Geo(q_{-N}, y) ++ Geo(y, q_N)` meets the block
interval, i.e. a site of the interval lies on a geodesic `y → q_N` or on a geodesic `q_{-N} → y`. -/
theorem escapeHit_exists_hit (ω : Config) (hω : IsMetricConfig ω) (q : ℤ → ℤ × ℤ)
    (hq : ∀ j : ℤ, grid.Adj (q j) (q (j + 1))) (hbi : IsBigeodesic ω q) (a b : ℤ) (ha : 0 < a)
    (K : ℝ) (hK : BlockTest ω q hq a b K) (y : ℤ × ℤ) (N : ℕ) (hN : b < (N : ℤ))
    (hexc : (passageTime ω (q (-(N : ℤ))) y : ℝ) + passageTime ω y (q (N : ℤ)) -
      passageTime ω (q (-(N : ℤ))) (q (N : ℤ)) < K) :
    ∃ w ∈ q '' Set.Icc a b,
      ((passageTime ω y w : ℝ) + passageTime ω w (q (N : ℤ)) = passageTime ω y (q (N : ℤ))) ∨
        ((passageTime ω (q (-(N : ℤ))) w : ℝ) + passageTime ω w y =
          passageTime ω (q (-(N : ℤ))) y) := by
  obtain ⟨G1, hG1, -⟩ := hω.2.2 (q (-(N : ℤ))) y
  obtain ⟨G2, hG2, -⟩ := hω.2.2 y (q (N : ℤ))
  by_contra hno
  push Not at hno
  have havoid : ∀ z ∈ (G1.append G2).support, z ∉ q '' Set.Icc a b := by
    intro z hz hzS
    rw [SimpleGraph.Walk.mem_support_append_iff] at hz
    rcases hz with hz | hz
    · exact (hno z hzS).2 (escapeHit_geodesic_split ω G1 hG1 hz)
    · exact (hno z hzS).1 (escapeHit_geodesic_split ω G2 hG2 hz)
  have hneg : -(N : ℤ) < a := by omega
  have hblock := hK (-(N : ℤ)) (N : ℤ) hneg hN (G1.append G2) havoid
  have hseg := escapeHit_lineSegmentCost_eq ω q hq hbi (-(N : ℤ)) (N : ℤ) (by omega)
  have hcost : (walkCost ω (G1.append G2) : ℝ) =
      passageTime ω (q (-(N : ℤ))) y + passageTime ω y (q (N : ℤ)) := by
    rw [Glue.walkCost_append, NNReal.coe_add]
    unfold IsGeodesic at hG1 hG2
    rw [hG1, hG2]
  rw [hseg, hcost] at hblock
  linarith

/-- Some site of the block interval and one leg are hit for infinitely many `N`. -/
theorem escapeHit_exists_frequent_hit (ω : Config) (hω : IsMetricConfig ω) (q : ℤ → ℤ × ℤ)
    (hq : ∀ j : ℤ, grid.Adj (q j) (q (j + 1))) (hbi : IsBigeodesic ω q) (a b : ℤ) (ha : 0 < a)
    (K : ℝ) (hK : BlockTest ω q hq a b K) (y : ℤ × ℤ)
    (hexc : ∀ᶠ N : ℕ in atTop, (passageTime ω (q (-(N : ℤ))) y : ℝ) + passageTime ω y (q (N : ℤ)) -
      passageTime ω (q (-(N : ℤ))) (q (N : ℤ)) < K) :
    ∃ w ∈ q '' Set.Icc a b, ∃ σ : Bool, ∃ᶠ N : ℕ in atTop,
      if σ then
        ((passageTime ω y w : ℝ) + passageTime ω w (q (N : ℤ)) = passageTime ω y (q (N : ℤ)))
      else
        ((passageTime ω (q (-(N : ℤ))) w : ℝ) + passageTime ω w y =
          passageTime ω (q (-(N : ℤ))) y) := by
  classical
  have hS : (q '' Set.Icc a b).Finite := (Set.finite_Icc a b).image q
  by_contra hcon
  push Not at hcon
  have hall : ∀ p : (q '' Set.Icc a b) × Bool, ∀ᶠ N : ℕ in atTop,
      ¬ (if p.2 then
        ((passageTime ω y p.1 : ℝ) + passageTime ω p.1 (q (N : ℤ)) =
          passageTime ω y (q (N : ℤ)))
      else
        ((passageTime ω (q (-(N : ℤ))) p.1 : ℝ) + passageTime ω p.1 y =
          passageTime ω (q (-(N : ℤ))) y)) := by
    intro p
    exact hcon p.1 p.1.2 p.2
  have : Finite ((q '' Set.Icc a b) × Bool) := by
    have := hS.to_subtype
    infer_instance
  have hall' := Filter.eventually_all.2 hall
  obtain ⟨N, hN1, hN2, hN3⟩ := (hexc.and (hall'.and (eventually_gt_atTop b.toNat))).exists
  have hNb : b < (N : ℤ) := by omega
  obtain ⟨w, hw, h | h⟩ := escapeHit_exists_hit ω hω q hq hbi a b ha K hK y N hNb hN1
  · exact (hN2 (⟨w, hw⟩, true) |>.elim h)
  · exact (hN2 (⟨w, hw⟩, false) |>.elim h)

/-- Cancellation: if `σ`-leg of a geodesic through `w` is hit for infinitely many `N`, then
`T(y, w)` is the Busemann increment `B_σ(y, w)`. -/
theorem escapeHit_eq_busemann_of_frequent (ω : Config) (q : ℤ → ℤ × ℤ)
    (Bp Bm : ℤ × ℤ → ℤ × ℤ → ℝ) (hBp : IsBusemann ω (fun k : ℕ => q (k : ℤ)) Bp)
    (hBm : IsBusemann ω (fun k : ℕ => q (-(k : ℤ))) Bm) (y w : ℤ × ℤ) (σ : Bool)
    (hfreq : ∃ᶠ N : ℕ in atTop,
      if σ then
        ((passageTime ω y w : ℝ) + passageTime ω w (q (N : ℤ)) = passageTime ω y (q (N : ℤ)))
      else
        ((passageTime ω (q (-(N : ℤ))) w : ℝ) + passageTime ω w y =
          passageTime ω (q (-(N : ℤ))) y)) :
    (passageTime ω y w : ℝ) = if σ then Bp y w else Bm y w := by
  cases σ
  · simp only [Bool.false_eq_true, ite_false] at hfreq ⊢
    refine tendsto_nhds_unique_of_frequently_eq tendsto_const_nhds (hBm y w) (hfreq.mono fun N h => ?_)
    have e1 := Shape.passageTime_symm ω y (q (-(N : ℤ)))
    have e2 := Shape.passageTime_symm ω w (q (-(N : ℤ)))
    have e3 := Shape.passageTime_symm ω y w
    have e1' : (passageTime ω y (q (-(N : ℤ))) : ℝ) = passageTime ω (q (-(N : ℤ))) y := by
      exact_mod_cast e1
    have e2' : (passageTime ω w (q (-(N : ℤ))) : ℝ) = passageTime ω (q (-(N : ℤ))) w := by
      exact_mod_cast e2
    have e3' : (passageTime ω y w : ℝ) = passageTime ω w y := by exact_mod_cast e3
    show (passageTime ω y w : ℝ) = (passageTime ω y (q (-(N : ℤ))) : ℝ) -
      passageTime ω w (q (-(N : ℤ)))
    linarith
  · simp only [ite_true] at hfreq ⊢
    refine tendsto_nhds_unique_of_frequently_eq tendsto_const_nhds (hBp y w) (hfreq.mono fun N h => ?_)
    show (passageTime ω y w : ℝ) = (passageTime ω y (q (N : ℤ)) : ℝ) - passageTime ω w (q (N : ℤ))
    linarith

end AhlbergHoffman.A2.EndBoundary
