/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.FiniteArrowPathPrefix
public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.FiniteTargetPrefixes

/-!
# Favorable limits identify finite-target arrow prefixes

When every geodesic prefix limit from a source to a retained target ray equals the retained source
ray, the finite-target arrows agree with that source ray through each fixed depth for all sufficiently
far targets.
-/

@[expose] public section

open Filter

namespace AhlbergHoffman.A2.PartB.Ideal

/-- A unique prefix limit to `G y` forces finite-target arrows to follow `G x` at fixed depth. -/
theorem eventually_finiteTargetArrowPath_agrees {ω : Config} (hω : IsMetricConfig ω)
    {G : WeakVertex → ℕ → WeakVertex} {x y : WeakVertex}
    (hGy : G y ∈ rays ω y)
    (hunique : ∀ k, IsGeodesicPrefixLimit ω x (G y) k → k = G x) (j : ℕ) :
    ∀ᶠ N in atTop,
      AgreeUpTo (arrowPath (fun u => finiteTargetDisplacement ω u (G y N)) x) (G x) j := by
  classical
  let p : ∀ N, grid.Walk x (G y N) := fun N => Classical.choose (hω.2.2 x (G y N)).exists
  have hp (N : ℕ) : IsGeodesic ω (p N) := Classical.choose_spec (hω.2.2 x (G y N)).exists
  have hprefix := eventually_finiteGeodesic_prefix_eq_of_unique_limit hω hGy hunique j
  have hesc : Tendsto (G y) atTop cofinite :=
    R418.Trap.tendsto_cofinite_of_mem_rays hω.1 hGy
  have hlong : ∀ᶠ N in atTop, j < (p N).length := by
    have h := R418.Trap.eventually_le_length hesc p (j + 1)
    exact h.mono fun N hN => by omega
  filter_upwards [hprefix, hlong] with N hprefix hlong i hi
  rw [finiteTargetArrowPath_eq_geodesic hω (p N) (hp N) i (by omega)]
  exact hprefix (p N) (hp N) hlong i hi

end AhlbergHoffman.A2.PartB.Ideal
