/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.RestrictedMinimum
public import AhlbergHoffman.Infra.Shape.Cylinder

/-! # Local dependence of the confined minimum

The selected path reads only weights
of edges whose endpoints both belong to the deterministic finite region.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.Roads

def regionEdges (V : Finset (ℤ × ℤ)) : Set Edge :=
  {e | ∀ x ∈ e.val, x ∈ V}

theorem restrictedPath_edges_subset {V : Finset (ℤ × ℤ)} {u v : ℤ × ℤ}
    (path : RestrictedPath V u v) : Shape.walkEdgeSet path.val ⊆ regionEdges V := by
  intro e he x hx
  exact path.property.2 x (SimpleGraph.Walk.mem_support_of_mem_edges he hx)

theorem restrictedMinimum_dependsOn (V : Finset (ℤ × ℤ)) (u v : ℤ × ℤ)
    [Nonempty (RestrictedPath V u v)] :
    DependsOn (restrictedMinimum V u v) (regionEdges V) := by
  intro ω ω' hω
  have he (path : RestrictedPath V u v) : walkCost ω path.val = walkCost ω' path.val :=
    Shape.dependsOn_walkCost path.val (fun e he => hω e (restrictedPath_edges_subset path he))
  apply IsRestrictedMinimum.unique (restrictedMinimum_spec V u v ω)
  have hh := restrictedMinimum_spec V u v ω'
  refine ⟨fun path => ?_, fun path hp => ?_⟩
  · rw [he, he]
    exact hh.1 path
  · apply hh.2 path
    rwa [← he, ← he]

end AhlbergHoffman.Strict.Roads
