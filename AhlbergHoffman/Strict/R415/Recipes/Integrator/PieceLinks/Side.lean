module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks.WallBounds

/-! # Ordered numeric choices for the per-piece link comparison

Phase mesh, row tolerance and fine radius
are chosen from the requested shear before the run, independently of roads.
-/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks

open AhlbergHoffman.Strict.R415.Integrator

/-- Only plan-level numeric inequalities; no geometric conclusion or
road-dependent condition occurs in this structure. -/
structure Side (s σ bb ϱ K H : ℝ) : Prop where
  s_pos : 0 < s
  s_lt : s < 1 / 4
  sigma_pos : 0 < σ
  half_mesh : σ / 2 ≤ bb
  radius_nonneg : 0 ≤ ϱ
  band : bb + 2 * (s + 1) * ϱ ≤ s / 50
  draw : s / 500 + 4 * (1 - s^2) * ϱ ≤ s / 20
  radius_coarse : 12 * ϱ < K / 2
  coarse : 2 ≤ K
  terminal : H < K / 10

end AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks
