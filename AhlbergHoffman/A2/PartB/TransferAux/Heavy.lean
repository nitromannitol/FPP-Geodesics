/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.RayForce
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.A2.PartA.EndOrderAux

/-!
# Counting heavy edges of annular geodesics

Step of the one-sided root transfer. The event in A2 (vii)(b) supplies a count of
heavy darts. A simple path has no repeated undirected edges, so that count
is the cardinality of a finite set of heavy edges. The norm gap between
the two annular boundaries supplies the lower bound on path length.
-/

@[expose] public section

open Filter Set
open scoped NNReal

namespace AhlbergHoffman.A2.PartB.Transfer

theorem heavy_count_ge {ω : Config} {n : ℕ} {t γ : ℝ} (hγ : 0 ≤ γ)
    {x y : ℤ × ℤ} {p : grid.Walk x y} (hlen : n ≤ p.length)
    (hh : γ * p.length < (p.darts.countP fun d => t < (ω ⟨d.edge, d.edge_mem⟩ : ℝ) : ℕ)) :
    γ * n ≤ (p.darts.countP fun d => t < (ω ⟨d.edge, d.edge_mem⟩ : ℝ) : ℕ) := by
  have hn : (n : ℝ) ≤ p.length := by exact_mod_cast hlen
  exact (mul_le_mul_of_nonneg_left hn hγ).trans hh.le

theorem length_ge_of_annular_endpoints {n : ℕ} {x y : ℤ × ℤ} (p : grid.Walk x y)
    (hx : max |x.1| |x.2| = (n : ℤ)) (hy : max |y.1| |y.2| = 2 * (n : ℤ)) :
    n ≤ p.length := by
  have hb := R418.Trap.getVert_mem_pathBox p p.length (mem_univ _)
  change |(p.getVert p.length).1 - x.1| ≤ (p.length : ℤ) ∧
    |(p.getVert p.length).2 - x.2| ≤ (p.length : ℤ) at hb
  rw [SimpleGraph.Walk.getVert_length] at hb
  have hx1 := (le_max_left |x.1| |x.2|).trans hx.le
  have hx2 := (le_max_right |x.1| |x.2|).trans hx.le
  have hy1 : |y.1| ≤ |y.1 - x.1| + |x.1| := by
    simpa only [sub_add_cancel] using abs_add_le (y.1 - x.1) x.1
  have hy2 : |y.2| ≤ |y.2 - x.2| + |x.2| := by
    simpa only [sub_add_cancel] using abs_add_le (y.2 - x.2) x.2
  have hyle : max |y.1| |y.2| ≤ (p.length : ℤ) + n :=
    max_le (by omega) (by omega)
  omega

theorem exists_heavy_finset {ω : Config} {x y : ℤ × ℤ} {p : grid.Walk x y}
    (hp : p.IsPath) (t : ℝ) :
    ∃ F : Finset Edge,
      (∀ e, e ∈ F ↔ (e : Sym2 (ℤ × ℤ)) ∈ p.edges ∧ t < (ω e : ℝ)) ∧
      F.card = (p.darts.countP fun d => t < (ω ⟨d.edge, d.edge_mem⟩ : ℝ) : ℕ) := by
  classical
  let es := (R418.edgeList p).filter (fun e => decide (t < (ω e : ℝ)))
  refine ⟨es.toFinset, fun e => ?_, ?_⟩
  · have hedge : e ∈ R418.edgeList p ↔ (e : Sym2 (ℤ × ℤ)) ∈ p.edges := by
      simp only [R418.edgeList, SimpleGraph.Walk.edges, List.mem_map]
      constructor
      · rintro ⟨d, hd, rfl⟩
        exact ⟨d, hd, rfl⟩
      · rintro ⟨d, hd, he⟩
        exact ⟨d, hd, Subtype.ext he⟩
    simp only [es, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, hedge]
  · rw [List.toFinset_card_of_nodup ((R418.edgeList_nodup hp).filter _)]
    simp only [← List.countP_eq_length_filter, R418.edgeList, List.countP_map]
    rfl

theorem heavy_finset_of_annular_geodesic {ω : Config} {n : ℕ} {t γ : ℝ} (hγ : 0 ≤ γ)
    (hgood : ∀ x y : ℤ × ℤ, max |x.1| |x.2| = n → max |y.1| |y.2| = 2 * n →
      ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p →
        γ * p.length < (p.darts.countP fun d => t < (ω ⟨d.edge, d.edge_mem⟩ : ℝ) : ℕ))
    {x y : ℤ × ℤ} (hx : max |x.1| |x.2| = n) (hy : max |y.1| |y.2| = 2 * n)
    {p : grid.Walk x y} (hp : p.IsPath) (hg : IsGeodesic ω p) :
    ∃ F : Finset Edge,
      (∀ e, e ∈ F ↔ (e : Sym2 (ℤ × ℤ)) ∈ p.edges ∧ t < (ω e : ℝ)) ∧ γ * n ≤ F.card := by
  obtain ⟨F, hF, hcard⟩ := exists_heavy_finset (ω := ω) hp t
  refine ⟨F, hF, ?_⟩
  rw [hcard]
  exact heavy_count_ge hγ (length_ge_of_annular_endpoints p hx hy) (hgood x y hx hy p hp hg)

/-- The first hit of the outer boundary after the last inner-box visit.
Every edge of the intervening segment is outside the inner edge box and
inside the outer edge box. -/
theorem exists_annular_ray_segment {ω : Config} (hω : IsMetricConfig ω)
    {v : ℤ × ℤ} {h : ℕ → ℤ × ℤ} (hh : h ∈ rays ω v) {n : ℕ} (hn : 0 < n)
    (hv : max |v.1| |v.2| ≤ (n : ℤ)) :
    ∃ i J : ℕ, IsLastVisit h n i ∧ i < J ∧
      max |(h J).1| |(h J).2| = 2 * (n : ℤ) ∧
      ∀ k, i ≤ k → k < J → ∀ e : Edge,
        s(h k, h (k + 1)) = (e : Sym2 (ℤ × ℤ)) →
          ¬ IsBoxEdge n e ∧ IsBoxEdge (2 * n) e := by
  have hinj := R418.isRay_injective_of_pos hω.1 hh.2
  have hadj : ∀ k, Planar.squareLattice.Adj (h k) (h (k + 1)) := by
    simpa only [← Glue.grid_eq_squareLattice] using hh.2.1
  obtain ⟨i, hi⟩ := PartA.exists_isLastVisit_of_injective hinj (by simpa only [hh.1] using hv)
  obtain ⟨K, hK⟩ := PartA.exists_isLastVisit_of_injective hinj
    (n := 2 * n) (by rw [hh.1]; omega)
  have hiK := hi.le_of_radius_le hK (by omega : n ≤ 2 * n)
  have hex : ∃ d, 2 * (n : ℤ) ≤ max |(h (i + d)).1| |(h (i + d)).2| := by
    refine ⟨K + 1 - i, ?_⟩
    rw [Nat.add_sub_of_le (by omega : i ≤ K + 1)]
    have hout := hK.2 (K + 1) (by omega)
    push_cast at hout
    omega
  let d := Nat.find hex
  have hd := Nat.find_spec hex
  have hsmall : ∀ r < d, max |(h (i + r)).1| |(h (i + r)).2| < 2 * (n : ℤ) := by
    intro r hr
    exact lt_of_not_ge (Nat.find_min hex hr)
  have hiNorm := hi.max_abs_eq hadj
  have hdpos : 0 < d := by
    by_contra hzero
    have hd0 : d = 0 := by omega
    change 2 * (n : ℤ) ≤ max |(h (i + d)).1| |(h (i + d)).2| at hd
    rw [hd0, Nat.add_zero, hiNorm] at hd
    omega
  have hinside : ∀ r < d, max |(h (i + r)).1| |(h (i + r)).2| ≤ 2 * (n : ℤ) :=
    fun r hr => (hsmall r hr).le
  have hlast : max |(h (i + d)).1| |(h (i + d)).2| = 2 * (n : ℤ) := by
    have hprev := hsmall (d - 1) (by omega)
    have hstep := hadj (i + (d - 1))
    rw [Planar.squareLattice_adj_iff] at hstep
    have hx := abs_lt.1 (lt_of_le_of_lt (le_max_left _ _) hprev)
    have hy := abs_lt.1 (lt_of_le_of_lt (le_max_right _ _) hprev)
    have hind : i + (d - 1) + 1 = i + d := by omega
    rw [hind] at hstep
    have hnext : max |(h (i + d)).1| |(h (i + d)).2| ≤ 2 * (n : ℤ) := by
      rw [max_le_iff, abs_le, abs_le]
      omega
    exact le_antisymm hnext hd
  refine ⟨i, i + d, hi, by omega, hlast, fun k hik hkJ e he => ?_⟩
  have hbk : max |(h k).1| |(h k).2| ≤ 2 * (n : ℤ) := by
    have hk := hinside (k - i) (by omega)
    rwa [Nat.add_sub_of_le hik] at hk
  have hbk1 : max |(h (k + 1)).1| |(h (k + 1)).2| ≤ 2 * (n : ℤ) := by
    rcases lt_or_eq_of_le (by omega : k + 1 ≤ i + d) with hlt | heq
    · have hk := hinside (k + 1 - i) (by omega)
      rwa [Nat.add_sub_of_le (by omega : i ≤ k + 1)] at hk
    · rw [heq, hlast]
  constructor
  · intro hbox
    have hm : h (k + 1) ∈ (e : Sym2 (ℤ × ℤ)) := by rw [← he]; simp only [Sym2.mem_iff, or_true]
    have hle := hbox (h (k + 1)) hm
    exact (not_le_of_gt (hi.2 (k + 1) (by omega))) hle
  · intro z hz
    rw [← he, Sym2.mem_iff] at hz
    push_cast
    rcases hz with rfl | rfl
    · exact hbk
    · exact hbk1

end AhlbergHoffman.A2.PartB.Transfer
