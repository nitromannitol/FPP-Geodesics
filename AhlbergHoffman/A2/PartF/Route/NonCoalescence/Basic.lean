/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.NonCoalescence
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.PartC.WedgeAux.LineSides
public import AhlbergHoffman.R418.Rayb.Supporting

/-!
# The non-coalescence bound: deterministic steps on cones, rays and Jordan separation

* `Route.F448`: the intersection `Q^+(z, H) ∩ Q^-(x, H')` lies in a
  finite box of `ℤ²`, whose sides are read off from the sum of the two cone inequalities.
* `Route.F453`: a geodesic ray of a metric configuration is injective,
  so it meets the finite vertex set of a walk at finitely many indices, and the index set contains `0`.
* `Route.F468`: if `g_j = v` then the segment `g[0, j]` is a geodesic
  walk from `z` to `v`, hence the unique geodesic, so `j` is its length; `L` is the largest of these lengths over the
  finite set.
* `Route.F470`: a walk avoiding `a` and `b` keeps the side of `Υ =
  lineOfRays a b` (`IsLeftOf.of_walk`), which Jordan separation excludes.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace NonCoalescenceAux

/-- The sum of the two cone inequalities bounds the first coordinate of a point of `Q^+(z, H) ∩ Q^-(x, H')`. -/
theorem abs_sub_le_of_mem_Qplus_inter_Qminus {z x w : Vertex} {H H' : ℝ}
    (hw : w ∈ Qplus z H ∩ Qminus x H') :
    |(w.1 : ℝ) - z.1| ≤ 3 * ((x.2 : ℝ) - z.2 + H + H') := by
  obtain ⟨h1, h2⟩ := hw
  rw [mem_Qplus] at h1
  rw [mem_Qminus] at h2
  have hs : sJ = 1 / 3 := rfl
  have ht := abs_nonneg ((w.1 : ℝ) - x.1)
  rw [hs] at h1 h2
  linarith

/-- The vertices of a walk that has a vertex at each index of an injective ray form a finite index set. -/
theorem finite_indices_mem_support {g : ℕ → Vertex} (hg : Function.Injective g) {u v : Vertex}
    (G : grid.Walk u v) : {i : ℕ | g i ∈ G.support}.Finite :=
  (List.finite_toSet G.support).preimage hg.injOn

/-- Composing a geodesic with a transport of its endpoints keeps it a geodesic. -/
theorem isGeodesic_copy_iff {ω : Config} {a b a' b' : Vertex} (p : grid.Walk a b) (ha : a = a')
    (hb : b = b') : IsGeodesic ω (p.copy ha hb) ↔ IsGeodesic ω p := by
  subst ha hb
  rfl

/-- On the metric event, a vertex of a geodesic ray from `z` sits at the length of the geodesic from `z` to it. -/
theorem index_eq_length_of_geodesic {ω : Config} (hω : IsMetricConfig ω) {z : Vertex} {g : ℕ → Vertex}
    (hg : g ∈ rays ω z) {j : ℕ} {v : Vertex} (hv : g j = v) (p : grid.Walk z v) (hp : IsGeodesic ω p) :
    j = p.length := by
  obtain ⟨h0, hadj, hgeo⟩ := hg
  have hseg : IsGeodesic ω
      ((raySegment g hadj 0 j).copy h0 (by rw [Nat.zero_add]; exact hv) : grid.Walk z v) :=
    (isGeodesic_copy_iff _ _ _).2 (hgeo 0 j)
  have heq := (hω.2.2 z v).unique hseg hp
  rw [← heq, SimpleGraph.Walk.length_copy, Glue.length_raySegment]

end NonCoalescenceAux

/-- **Cone intersection is finite**: `Q^+(z, H) ∩ Q^-(x, H')` is finite. -/
theorem Route.F448 : Stmt.F448 := by
  intro z x H H'
  refine Set.Finite.subset (Set.finite_Icc
    ((⌊(z.1 : ℝ) - 3 * ((x.2 : ℝ) - z.2 + H + H')⌋, ⌊(z.2 : ℝ) - H⌋) : ℤ × ℤ)
    (⌈(z.1 : ℝ) + 3 * ((x.2 : ℝ) - z.2 + H + H')⌉, ⌈(x.2 : ℝ) + H'⌉)) ?_
  intro w hw
  have hb := NonCoalescenceAux.abs_sub_le_of_mem_Qplus_inter_Qminus hw
  obtain ⟨h1, h2⟩ := hw
  rw [mem_Qplus] at h1
  rw [mem_Qminus] at h2
  have hs : sJ = 1 / 3 := rfl
  have ht := abs_nonneg ((w.1 : ℝ) - z.1)
  have ht' := abs_nonneg ((w.1 : ℝ) - x.1)
  rw [hs] at h1 h2
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have e1 : ⌊(z.1 : ℝ) - 3 * ((x.2 : ℝ) - z.2 + H + H')⌋ ≤ w.1 := by
    have := Int.floor_le ((z.1 : ℝ) - 3 * ((x.2 : ℝ) - z.2 + H + H'))
    have h : (⌊(z.1 : ℝ) - 3 * ((x.2 : ℝ) - z.2 + H + H')⌋ : ℝ) ≤ w.1 := by linarith
    exact_mod_cast h
  have e2 : ⌊(z.2 : ℝ) - H⌋ ≤ w.2 := by
    have := Int.floor_le ((z.2 : ℝ) - H)
    have h : (⌊(z.2 : ℝ) - H⌋ : ℝ) ≤ w.2 := by linarith
    exact_mod_cast h
  have e3 : w.1 ≤ ⌈(z.1 : ℝ) + 3 * ((x.2 : ℝ) - z.2 + H + H')⌉ := by
    have := Int.le_ceil ((z.1 : ℝ) + 3 * ((x.2 : ℝ) - z.2 + H + H'))
    have h : (w.1 : ℝ) ≤ (⌈(z.1 : ℝ) + 3 * ((x.2 : ℝ) - z.2 + H + H')⌉ : ℝ) := by linarith
    exact_mod_cast h
  have e4 : w.2 ≤ ⌈(x.2 : ℝ) + H'⌉ := by
    have := Int.le_ceil ((x.2 : ℝ) + H')
    have h : (w.2 : ℝ) ≤ (⌈(x.2 : ℝ) + H'⌉ : ℝ) := by linarith
    exact_mod_cast h
  exact ⟨⟨e1, e2⟩, e3, e4⟩

/-- **A largest index**: there is a largest index of a geodesic ray in the support of a walk. -/
theorem Route.F453 : Stmt.F453 := by
  intro P _ hP
  filter_upwards [ae_isMetricConfig P hP] with ω hω
  intro x₁ x₂ g hg G
  have hinj : Function.Injective g := R418.isRay_injective_of_pos hω.1 hg.2
  have hfin := NonCoalescenceAux.finite_indices_mem_support hinj G
  have hne : ({i : ℕ | g i ∈ G.support}).Nonempty :=
    ⟨0, by rw [Set.mem_ofPred_eq, hg.1]; exact G.start_mem_support⟩
  have hbdd := hfin.bddAbove
  exact ⟨sSup {i : ℕ | g i ∈ G.support}, Nat.sSup_mem hne hbdd,
    fun j hj hmem => absurd (le_csSup hbdd hmem) (not_le.2 hj)⟩

/-- **Bounded visiting indices**: a geodesic ray from `z` visits a finite set only at bounded indices. -/
theorem Route.F468 : Stmt.F468 := by
  intro P _ hP
  filter_upwards [ae_isMetricConfig P hP] with ω hω
  intro z F hF
  choose p hp huniq using fun v => hω.2.2 z v
  refine ⟨hF.toFinset.sup fun v => (p v).length, fun g hg j hj hjF => ?_⟩
  have hj' := NonCoalescenceAux.index_eq_length_of_geodesic hω hg rfl (p (g j)) (hp (g j))
  exact absurd (hj'.trans_le (Finset.le_sup (f := fun v => (p v).length)
    (hF.mem_toFinset.2 hjF))) (not_le.2 hj)

/-- **Jordan separation** across `Υ = lineOfRays a b`. -/
theorem Route.F470 : Stmt.F470 := by
  intro P _ hP
  filter_upwards [ae_isMetricConfig P hP] with ω hω
  intro v a b ha hb hab M u w p hu hw hp
  by_contra hcon
  push Not at hcon
  have havoid : ∀ y ∈ p.support, y ∉ Set.range (Planar.lineOfRays a b) := by
    intro y hy hyl
    obtain ⟨hya, hyb⟩ := hp y hy
    rcases Planar.range_lineOfRays_subset a b hyl with h | ⟨n, hn⟩
    · exact hya h
    · rcases le_total n M with hnM | hnM
      · exact hyb n hnM hn.symm
      · exact hcon y hy n hnM hn
  exact PartC.not_isLeftOf_and_isRightOf_lineOfRays hω ha hb hab w
    ⟨hu.of_walk p havoid, hw⟩

end AhlbergHoffman.A2.PartF
