/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.NonCoalescence
public import AhlbergHoffman.A2.Shape.GeodesicsAux
public import AhlbergHoffman.Infra.RayGlue

/-!
# The non-coalescence bound: the competitor path

* `Route.F456`: the competitor `π` is the loop erasure of the walk
  `G₂₁ ++ g₁[x₁, z] ++ G_z`. Loop erasure keeps the edges of the walk and does not raise its cost. No edge of any
  of the three pieces is an edge of `g₂[k₀, m]`: its endpoint `g₂ i` (`k₀ ≤ i < m`) is not a vertex of `G₂₁`
  (which avoids `g₂[k₀, ∞)`), not a vertex of `G_z` (which avoids `g₂[0, m]`), and not a vertex of `g₁`
  (which is disjoint from `g₂`). Each piece is a geodesic, so the cost of the concatenation is the sum of the
  three passage times.
-/

@[expose] public section

open Set
open scoped NNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- **The competitor**: the loop erasure of `G₂₁ ++ g₁[x₁, z] ++ G_z` is a competitor. -/
theorem Route.F456 : Stmt.F456 := by
  intro ω x₁ x₂ g₁ g₂ hg₁ hg₂ hdisj k₀ m r kz _ _ _ G₂₁ hG₂₁ hG₂₁avoid Gz hGz hGzavoid
  obtain ⟨h0, hadj, hgeo⟩ := hg₁
  subst h0
  have hseg : IsGeodesic ω (Glue.rayPrefix g₁ hadj kz) := Glue.isGeodesic_rayPrefix hadj hgeo kz
  refine ⟨(((G₂₁.append (Glue.rayPrefix g₁ hadj kz)).append Gz)).bypass,
    SimpleGraph.Walk.bypass_isPath _, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro e he hseg'
    obtain ⟨i, hki, him, rfl⟩ := hseg'
    have he' := SimpleGraph.Walk.edges_bypass_subset_edges _ he
    simp only [SimpleGraph.Walk.edges_append, List.mem_append] at he'
    rcases he' with (he' | he') | he'
    · exact hG₂₁avoid i hki (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ he')
    · have h1 := SimpleGraph.Walk.fst_mem_support_of_mem_edges _ he'
      rw [Glue.support_rayPrefix] at h1
      obtain ⟨j, -, hj⟩ := List.mem_map.1 h1
      exact Set.disjoint_left.1 hdisj ⟨j, hj⟩ ⟨i, rfl⟩
    · exact hGzavoid i him.le (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ he')
  · have hle := A2.walkCost_bypass_le ω ((G₂₁.append (Glue.rayPrefix g₁ hadj kz)).append Gz)
    rw [Glue.walkCost_append, Glue.walkCost_append, hG₂₁.2, hseg, hGz.2] at hle
    exact_mod_cast hle

end AhlbergHoffman.A2.PartF
