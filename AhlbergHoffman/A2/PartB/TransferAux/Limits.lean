/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.R418.Trap.Shift
public import AhlbergHoffman.R418.Rayb.Busemann

/-!
# Prefix limits and the excess of continuing along a ray

Deterministic steps of the one-sided root transfer. Meeting the target
ray forces a prefix limit to share its forward tail. Independently, every
specified prefix of a limit occurs at a point beyond which continuing along
the target ray has arbitrarily small excess.
-/

@[expose] public section

open Filter Set
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartB.Transfer

theorem mem_rays_of_prefixLimit {ω : Config} {x : ℤ × ℤ}
    {h k : ℕ → ℤ × ℤ} (hk : IsGeodesicPrefixLimit ω x h k) : k ∈ rays ω x := by
  apply R418.Trap.mem_rays_of_approx
  intro m
  obtain ⟨j, p, hp, hlen, hagree⟩ := (hk m).exists
  exact ⟨h j, p, hp, hlen.le, hagree⟩

theorem coalesce_of_prefixLimit_meets {ω : Config} (hω : IsMetricConfig ω)
    {v x : ℤ × ℤ} {h k : ℕ → ℤ × ℤ} (hh : h ∈ rays ω v)
    (hk : IsGeodesicPrefixLimit ω x h k) {i j : ℕ} (hij : k i = h j) :
    Coalesce k h := by
  refine ⟨i, j, fun n => ?_⟩
  obtain ⟨J, ⟨p, hp, hlen, hagree⟩, hJ⟩ :=
    ((hk (i + n)).and_eventually (eventually_ge_atTop j)).exists
  have hstart : p.getVert i = h j := (hagree i (by omega)).trans hij
  let r : grid.Walk (h j) (h J) := (p.drop i).copy hstart rfl
  have hr : IsGeodesic ω r := by
    change walkCost ω ((p.drop i).copy hstart rfl) = _
    rw [Glue.walkCost_copy, R418.Trap.isGeodesic_drop hp i, hstart]
  have hend : r.getVert r.length = (fun l => h (j + l)) (J - j) := by
    rw [SimpleGraph.Walk.getVert_length]
    congr 1
    omega
  obtain ⟨-, heq⟩ := R418.Trap.walk_eq_ray_of_getVert_eq hω.2.2 hr
    (R418.Trap.mem_rays_suffix hh j) le_rfl hend
  have hn : n ≤ r.length := by
    dsimp only [r]
    rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length]
    omega
  have hget := heq n hn
  dsimp only [r] at hget
  rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.drop_getVert,
    hagree (i + n) le_rfl] at hget
  exact hget

/-- Additivity of passage time along a ray, with its specified root. -/
theorem passageTime_ray_add {ω : Config} {v : ℤ × ℤ} {h : ℕ → ℤ × ℤ}
    (hh : h ∈ rays ω v) {i j : ℕ} (hij : i ≤ j) :
    (passageTime ω v (h j) : ℝ) = passageTime ω v (h i) + passageTime ω (h i) (h j) := by
  obtain ⟨B, hB⟩ := R418.exists_isBusemann ω hh.2
  have h0j := R418.isBusemann_calibration hB hh.2 (Nat.zero_le j)
  have h0i := R418.isBusemann_calibration hB hh.2 (Nat.zero_le i)
  have hij' := R418.isBusemann_calibration hB hh.2 hij
  rw [hh.1] at h0j h0i
  rw [← h0j, ← h0i, ← hij']
  exact R418.isBusemann_add hB v (h i) (h j)

end AhlbergHoffman.A2.PartB.Transfer
