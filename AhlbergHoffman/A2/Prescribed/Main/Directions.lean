/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Bigeo.Core.Paths
public import Mathlib.Topology.Instances.Int

/-!
# Spine: directions of a bi-infinite path

A direction of a bi-infinite path (accumulation as `|k| → ∞`) is a direction of its forward or of its
backward arm.
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed.Main

/-- A direction of a bi-infinite path is a direction of one of its two arms. -/
theorem mem_dir_arm_of_mem_biDir (g : ℤ → ℤ × ℤ) (u : Plane) (hu : u ∈ biDir g) :
    u ∈ dir (Bigeo.upperArm g) ∨ u ∈ dir (Bigeo.lowerArm g) := by
  obtain ⟨hu1, hcl⟩ := hu
  rw [MapClusterPt, Int.cofinite_eq, Filter.map_sup, clusterPt_sup] at hcl
  rcases hcl with hbot | htop
  · right
    refine ⟨hu1, ?_⟩
    have hle : (atBot : Filter ℤ) ≤ map (fun n : ℕ => -(n : ℤ)) atTop := by
      intro s hs
      rw [mem_map, mem_atTop_sets] at hs
      obtain ⟨N, hN⟩ := hs
      rw [mem_atBot_sets]
      refine ⟨-(N : ℤ), fun m hm => ?_⟩
      have h := hN (-m).toNat (by omega)
      simp only [mem_preimage] at h
      rwa [Int.toNat_of_nonneg (by omega), neg_neg] at h
    have := hbot.mono (map_mono hle)
    rw [map_map] at this
    exact this
  · left
    refine ⟨hu1, ?_⟩
    rw [← Nat.map_cast_int_atTop, map_map] at htop
    exact htop

end AhlbergHoffman.A2.Prescribed.Main
