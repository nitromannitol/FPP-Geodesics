/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
import AhlbergHoffman.Ordinary.Obligations.Differences.OriginExcessAuxWalls
import AhlbergHoffman.Ordinary.Obligations.Differences.StairWallExcessSymm
import AhlbergHoffman.R418.Metric.Box

/-!
# Excess of passage through the origin from far behind (7.3)

Source: Part I, Section 7 ((7.3): Δ_z(p,0)/R → μ(u), in the form excess/R → 0).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Excess of passage through the origin from far behind (7.3)** (Part I, Section 7). Under the broader law, almost
surely, for every unit vector `u`, every `R n → ∞` and every `p n = -R n u + O(1)`, and every terminals `z n` with
`|z n| / R n → ∞` and `ẑ n → u`, the excess `T(p n, 0) + T(0, z n) - T(p n, z n)` is `o(R n)`. Equivalently
`(T(p,z) - T(0,z)) / R → μ(u)`. -/
theorem ae_tendsto_passExcess_div_of_far_terminal (P : Measure Config) [IsProbabilityMeasure P]
    (hP : BroaderLaw P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ u : Plane, ‖u‖ = 1 → ∀ R : ℕ → ℕ, Tendsto R atTop atTop → ∀ p z : ℕ → ℤ × ℤ,
      (∃ C : ℝ, ∀ n, ‖toPlane (p n) + (R n : ℝ) • u‖ ≤ C) →
      Tendsto (fun n => ‖toPlane (z n)‖ / R n) atTop atTop → Tendsto (fun n => unitDir (z n)) atTop (𝓝 u) →
      Tendsto (fun n => passExcess ω 0 (p n) (z n) / R n) atTop (𝓝 0) := by
  obtain ⟨F, hF, hiid⟩ := hP.exists_isIIDWeights
  have hbox : ∀ᵐ ω ∂P, ∀ A : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop, ∀ x y : ℤ × ℤ,
      Shape.supNorm x ≤ A * R → Shape.supNorm y ≤ A * R →
        |(passageTime ω x y : ℝ) - μ.1 (toPlane y - toPlane x)| ≤ ε * R := by
    filter_upwards [ae_all_iff.2 fun A : ℕ => R418.ae_boxshape hiid hμ (A : ℝ)] with ω hω A ε hε
    filter_upwards [hω A ε hε] with R hR x y hx hy
    exact hR x y (by exact_mod_cast hx) (by exact_mod_cast hy)
  filter_upwards [hμ, hbox, ae_forall_symm_stair_wall_excess_le P hP μ hμ] with ω hroot hM hwall u hu R hR p z hp hz
    hzu
  exact OriginExcessAux.tendsto_passExcess_div_of_walls ω μ hroot hM hwall u hu R hR p z hp hz hzu

end AhlbergHoffman.Ordinary
