/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.Paths

/-! # The marked point lies between the endpoint mergers

A vertex more than `m` coordinate steps from each endpoint cannot lie
in either endpoint's first `m` steps. Consequently any two mergers
reached in those prefixes have the marked point between them on the
unique finite geodesic.
-/

@[expose] public section

open SimpleGraph Set

namespace AhlbergHoffman.A2.PartC

theorem expectation_index_gt_of_far_vertex {u v x : ℤ × ℤ}
    (p : grid.Walk u v) {j m : ℕ} (hx : p.getVert j = x)
    (hfar : (m : ℤ) < max |x.1 - u.1| |x.2 - u.2|) : m < j := by
  have hbox := R418.Trap.getVert_mem_pathBox p j (mem_univ j)
  change |(p.getVert j).1 - u.1| ≤ (j : ℤ) ∧ |(p.getVert j).2 - u.2| ≤ (j : ℤ) at hbox
  rw [hx] at hbox
  have hmax := max_le hbox.1 hbox.2
  have hj : (m : ℤ) < (j : ℤ) := hfar.trans_le hmax
  exact_mod_cast hj

theorem expectation_midpoint_between_prefix_vertices {ω : Config}
    {u v x : ℤ × ℤ} {p : grid.Walk u v} (hp : IsGeodesic ω p)
    (hx : x ∈ p.support) {m a b : ℕ} (ha : a ≤ m) (hb : b ≤ m)
    (hfarU : (m : ℤ) < max |x.1 - u.1| |x.2 - u.2|)
    (hfarV : (m : ℤ) < max |x.1 - v.1| |x.2 - v.2|) :
    x ∈ geoSet ω (p.getVert a) (p.reverse.getVert b) := by
  obtain ⟨j, hroot, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  have hleft := expectation_index_gt_of_far_vertex p hroot hfarU
  have hrev : p.reverse.getVert (p.length - j) = x := by
    rw [Walk.getVert_reverse, Nat.sub_sub_self hj, hroot]
  have hright := expectation_index_gt_of_far_vertex p.reverse hrev hfarV
  have hbetween := expectation_vertex_between_mem_geoSet hp (ha.trans hleft.le)
    (show j ≤ p.length - b by omega)
  rw [← Walk.getVert_reverse, hroot] at hbetween
  exact hbetween

end AhlbergHoffman.A2.PartC
