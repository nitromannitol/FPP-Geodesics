/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Wedge
public import AhlbergHoffman.R418.Trap.Walk

/-!
# Stem prefixes of geodesics to wedge points

Pathwise helpers for stem prefix squeezing. An exterior ray that parts from the common stem before depth `m`
misses the wedge curve altogether. Its root therefore lies in the exterior component. A finite
lattice walk leaving that component must visit a lattice vertex of the curve.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartC

variable {ω : Config} {x : ℤ × ℤ} {Rm Rp E : ℕ → ℤ × ℤ}

/-- Every vertex of the wedge curve has index at least the depth of a common prefix. -/
theorem le_curve_index_of_agree {m k : ℕ} (hstem : AgreeUpTo Rm Rp m)
    (hk : ¬ AgreeUpTo Rm Rp (k + 1)) : m ≤ k := by
  by_contra hmk
  exact hk (fun i hi => hstem i (by omega))

/-- If the exterior ray has already parted from the common stem, all of it misses the curve. -/
theorem toPlane_notMem_wedgeCurve_of_not_agree (hω : IsMetricConfig ω)
    (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x)
    (hext : EndsCCW Rp E Rm) {m : ℕ} (hstem : AgreeUpTo Rm Rp m)
    (hEm : ¬ AgreeUpTo E Rm m) (k : ℕ) :
    toPlane (E k) ∉ wedgeCurve Rm Rp hω hRm hRp hext.left_ne_right.symm := by
  intro hk
  obtain ⟨j, hj, hjm | hjp⟩ :=
    (toPlane_mem_wedgeCurve_iff hω hRm hRp hext.left_ne_right.symm).1 hk
  · obtain ⟨rfl, hpre⟩ := Glue.treeLike_of_mem_rays hω.2.2 hE hRm k j hjm.symm
    exact hEm (fun i hi => hpre i (hi.trans (le_curve_index_of_agree hstem hj)))
  · obtain ⟨rfl, hpre⟩ := Glue.treeLike_of_mem_rays hω.2.2 hE hRp k j hjp.symm
    exact hEm (fun i hi =>
      (hpre i (hi.trans (le_curve_index_of_agree hstem hj))).trans (hstem i hi).symm)

/-- The root lies in the exterior component when the exterior ray parts before the common stem ends. -/
theorem toPlane_root_mem_wedgeExterior_of_not_agree (hω : IsMetricConfig ω)
    (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x)
    (hext : EndsCCW Rp E Rm) {m : ℕ} (hstem : AgreeUpTo Rm Rp m)
    (hEm : ¬ AgreeUpTo E Rm m) :
    toPlane x ∈ wedgeExterior Rm Rp E hω hRm hRp hE hext := by
  have havoid := toPlane_notMem_wedgeCurve_of_not_agree hω hRm hRp hE hext hstem hEm
  have heq := wedgeExterior_eq_connectedComponentIn hω hRm hRp hE hext
    (k₀ := 0) (fun k _ => havoid k) (k := 0) le_rfl
  have hmem : toPlane (E 0) ∈ connectedComponentIn
      (wedgeCurve Rm Rp hω hRm hRp hext.left_ne_right.symm)ᶜ (toPlane (E 0)) :=
    mem_connectedComponentIn (havoid 0)
  rw [heq]
  simpa only [hE.1] using hmem

/-- An edge with endpoints off the curve preserves membership in the exterior component. -/
theorem mem_wedgeExterior_of_adj (hω : IsMetricConfig ω)
    (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x)
    (hext : EndsCCW Rp E Rm) {a b : ℤ × ℤ} (hab : grid.Adj a b)
    (ha : toPlane a ∈ wedgeExterior Rm Rp E hω hRm hRp hE hext)
    (hb : toPlane b ∉ wedgeCurve Rm Rp hω hRm hRp hext.left_ne_right.symm) :
    toPlane b ∈ wedgeExterior Rm Rp E hω hRm hRp hE hext := by
  have hs := segment_subset_compl_wedgeCurve hω hRm hRp hext.left_ne_right.symm hab
    (notMem_wedgeCurve_of_mem_wedgeExterior hω hRm hRp hE hext ha) hb
  have hc := (convex_segment (toPlane a) (toPlane b)).isPreconnected.subset_connectedComponentIn
    (left_mem_segment ℝ _ _) hs
  exact mem_wedgeExterior_of_mem_connectedComponentIn hω hRm hRp hE hext ha
    (hc (right_mem_segment ℝ _ _))

/-- A lattice walk from the exterior component to its complement visits a curve vertex. -/
theorem exists_getVert_mem_wedgeCurve (hω : IsMetricConfig ω)
    (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x)
    (hext : EndsCCW Rp E Rm) {u v : ℤ × ℤ} (q : grid.Walk u v)
    (hu : toPlane u ∈ wedgeExterior Rm Rp E hω hRm hRp hE hext)
    (hv : toPlane v ∉ wedgeExterior Rm Rp E hω hRm hRp hE hext) :
    ∃ j ≤ q.length, toPlane (q.getVert j) ∈
      wedgeCurve Rm Rp hω hRm hRp hext.left_ne_right.symm := by
  by_contra h
  push Not at h
  have hall : ∀ j, j ≤ q.length →
      toPlane (q.getVert j) ∈ wedgeExterior Rm Rp E hω hRm hRp hE hext := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa only [SimpleGraph.Walk.getVert_zero] using hu
    | succ j ih =>
      intro hj
      exact mem_wedgeExterior_of_adj hω hRm hRp hE hext
        (q.adj_getVert_succ (by omega)) (ih (by omega)) (h (j + 1) hj)
  exact hv (by simpa only [SimpleGraph.Walk.getVert_length] using hall q.length le_rfl)

/-- A ray needs at least `m` unit steps to reach sup-distance `m` from its root. -/
theorem le_ray_index_of_dist_ge {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x) {m n : ℕ}
    (h : (m : ℤ) ≤ max |(g n - x).1| |(g n - x).2|) : m ≤ n := by
  have hn := R418.Trap.mem_pathBox_of_mem_rays hg n (mem_univ n)
  have hmn : (m : ℤ) ≤ (n : ℤ) := h.trans (max_le hn.1 hn.2)
  exact_mod_cast hmn

/-- A geodesic to a sufficiently distant vertex of a ray follows its initial `m` edges. -/
theorem geodesic_prefix_of_eq_ray_vertex (hω : IsMetricConfig ω) {g : ℕ → ℤ × ℤ}
    (hg : g ∈ rays ω x) {m n : ℕ} {y : ℤ × ℤ} (hy : g n = y)
    (hyx : (m : ℤ) ≤ max |(y - x).1| |(y - x).2|)
    (q : grid.Walk x y) (hq : IsGeodesic ω q) :
    m ≤ q.length ∧ ∀ i ≤ m, q.getVert i = g i := by
  have hmn : m ≤ n := le_ray_index_of_dist_ge hg (hy ▸ hyx)
  obtain ⟨hlen, hpre⟩ := R418.Trap.walk_eq_ray_of_getVert_eq hω.2.2 hq hg
    (le_refl q.length) (by rw [SimpleGraph.Walk.getVert_length, hy])
  exact ⟨hlen ▸ hmn, fun i hi => hpre i (by omega)⟩

end AhlbergHoffman.A2.PartC
