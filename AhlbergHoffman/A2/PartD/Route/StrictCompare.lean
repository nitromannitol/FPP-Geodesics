/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartB.TransferAux.Limits
public import AhlbergHoffman.Infra.RayGlue
public import AhlbergHoffman.Infra.Shape.Radial
import Mathlib.Tactic.Linarith

/-!
# The strict comparison of Busemann differences

Algebra of passage times along four rays with common tails, plus uniqueness of finite geodesics
for the strict case.
-/

@[expose] public section

open Filter Topology
open scoped NNReal

namespace AhlbergHoffman.A2.PartD

private theorem strictCompare_geodesic_copy {ω : Config} {u v v' : ℤ × ℤ} {p : grid.Walk u v}
    (hv : v = v') (hp : IsGeodesic ω p) : IsGeodesic ω (p.copy rfl hv) := by
  cases hv
  exact hp

/-- A ray vertex `z` with `T(x,z) + T(z,g n) = T(x,g n)` on a metric configuration is a ray vertex. -/
theorem strictCompare_mem_ray {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ}
    (hg : g ∈ rays ω x) (n : ℕ) {z : ℤ × ℤ}
    (hz : (passageTime ω x z : ℝ) + passageTime ω z (g n) = passageTime ω x (g n)) :
    ∃ a, g a = z := by
  obtain ⟨hg0, hadj, hgeo⟩ := hg
  subst hg0
  obtain ⟨p, hp, -⟩ := hω.2.2 (g 0) z
  obtain ⟨q, hq, -⟩ := hω.2.2 z (g n)
  have hseg : IsGeodesic ω ((raySegment g hadj 0 n).copy rfl (by rw [zero_add])) :=
    strictCompare_geodesic_copy _ (hgeo 0 n)
  have happ : IsGeodesic ω (p.append q) := by
    unfold IsGeodesic at hp hq ⊢
    rw [Glue.walkCost_append, hp, hq]
    exact_mod_cast hz
  have heq := (hω.2.2 (g 0) (g n)).unique happ hseg
  have hmem : z ∈ (p.append q).support := by
    rw [SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inl p.end_mem_support
  rw [heq, SimpleGraph.Walk.support_copy, Glue.support_raySegment] at hmem
  obtain ⟨j, -, hj⟩ := List.mem_map.1 hmem
  exact ⟨0 + j, hj⟩

/-- Along a common tail, `T(x,·) - T(y,·)` is eventually constant, so its limit is its value at the join. -/
theorem strictCompare_limit {ω : Config} {x y : ℤ × ℤ} {A A' : ℕ → ℤ × ℤ} (hA : A ∈ rays ω x)
    (hA' : A' ∈ rays ω y) {B : ℝ}
    (hB : Tendsto (fun k => (passageTime ω x (A k) : ℝ) - passageTime ω y (A k)) atTop (𝓝 B))
    {i j : ℕ} (htail : ∀ m, A (i + m) = A' (j + m)) :
    B = (passageTime ω x (A i) : ℝ) - passageTime ω y (A i) := by
  refine tendsto_nhds_unique hB (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop i] with k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 := PartB.Transfer.passageTime_ray_add hA (Nat.le_add_right i m)
  have h2 := PartB.Transfer.passageTime_ray_add hA' (Nat.le_add_right j m)
  have h0 : A' j = A i := by simpa using (htail 0).symm
  rw [h0, ← htail m] at h2
  rw [h1, h2]
  ring

/-- **Strict comparison of Busemann differences**: the difference of the two
Busemann limits equals the sum of two nonnegative triangle defects, and is positive unless `z` lies on all four
rays. -/
theorem strict_compare_display_proof {ω : Config} (hω : IsMetricConfig ω) {x y : ℤ × ℤ}
    {Ax Ay Hx Hy : ℕ → ℤ × ℤ} (hAx : Ax ∈ rays ω x) (hAy : Ay ∈ rays ω y) (hHx : Hx ∈ rays ω x)
    (hHy : Hy ∈ rays ω y) {BA BH : ℝ}
    (hBA : Tendsto (fun k => (passageTime ω x (Ax k) : ℝ) - passageTime ω y (Ax k)) atTop (𝓝 BA))
    (hBH : Tendsto (fun k => (passageTime ω x (Hx k) : ℝ) - passageTime ω y (Hx k)) atTop (𝓝 BH))
    {iz jz i j i' j' : ℕ} (hz : Ax iz = Hy jz) (hiz : iz ≤ i) (hjz : jz ≤ j')
    (hAtail : ∀ m, Ax (i + m) = Ay (j + m)) (hHtail : ∀ m, Hx (i' + m) = Hy (j' + m)) :
    BA - BH =
        ((passageTime ω y (Ax iz) : ℝ) + passageTime ω (Ax iz) (Ax i) - passageTime ω y (Ax i)) +
          ((passageTime ω x (Ax iz) : ℝ) + passageTime ω (Ax iz) (Hy j') - passageTime ω x (Hy j')) ∧
      0 ≤ (passageTime ω y (Ax iz) : ℝ) + passageTime ω (Ax iz) (Ax i) - passageTime ω y (Ax i) ∧
      0 ≤ (passageTime ω x (Ax iz) : ℝ) + passageTime ω (Ax iz) (Hy j') - passageTime ω x (Hy j') ∧
      (0 < BA - BH ∨ ((∃ a, Ay a = Ax iz) ∧ ∃ b, Hx b = Ax iz)) := by
  have hBA' := strictCompare_limit hAx hAy hBA hAtail
  have hBH' := strictCompare_limit hHx hHy hBH hHtail
  have hw : Hx i' = Hy j' := by simpa using hHtail 0
  have hv : Ax i = Ay j := by simpa using hAtail 0
  rw [hw] at hBH'
  have ha := PartB.Transfer.passageTime_ray_add hAx hiz
  have hb := PartB.Transfer.passageTime_ray_add hHy hjz
  rw [← hz] at hb
  have t1 : (passageTime ω y (Ax i) : ℝ) ≤ passageTime ω y (Ax iz) + passageTime ω (Ax iz) (Ax i) := by
    exact_mod_cast Shape.passageTime_triangle ω y (Ax iz) (Ax i)
  have t2 : (passageTime ω x (Hy j') : ℝ) ≤ passageTime ω x (Ax iz) + passageTime ω (Ax iz) (Hy j') := by
    exact_mod_cast Shape.passageTime_triangle ω x (Ax iz) (Hy j')
  refine ⟨by rw [hBA', hBH']; linarith, by linarith, by linarith, ?_⟩
  by_cases hpos : 0 < BA - BH
  · exact Or.inl hpos
  refine Or.inr ⟨?_, ?_⟩
  · obtain ⟨a, ha'⟩ := strictCompare_mem_ray hω hAy j (z := Ax iz) (by rw [← hv]; linarith)
    exact ⟨a, ha'⟩
  · obtain ⟨b, hb'⟩ := strictCompare_mem_ray hω hHx i' (z := Ax iz) (by rw [hw]; linarith)
    exact ⟨b, hb'⟩

end AhlbergHoffman.A2.PartD
