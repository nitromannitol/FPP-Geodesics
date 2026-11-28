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
public import AhlbergHoffman.Infra.Shape.Lattice
import AhlbergHoffman.Ordinary.Main.Differentiability
import AhlbergHoffman.Ordinary.Obligations.Differences.UniformBound
import AhlbergHoffman.Ordinary.Obligations.Contact.ContactLimitLinearAuxGeometry

/-!
# Ordinary limits are asymptotically linear (8.1)

Source: Part I, Section 8 ((8.1): ordinary limits `P_s` satisfy `|P_s(x, y) - f_s(y - x)| ≤ e_A(R)` on the box).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Ordinary limits are asymptotically linear (8.1)** (Part I, Section 8). Under the broader law, almost surely
the following holds for every compact set `K` of unit vectors at all of which `μ` has the same derivative `f`, and
every ordinary limit `P` of the passage-time differences along terminals `z → K`: for every `A` and `ε > 0`, for all
large `R` and all sites `x, y` in the box of half-width `A R`, `|P(x, y) - f(y - x)| ≤ ε R`. -/
theorem ae_abs_contactLimit_sub_le (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ (K : Set Plane) (f : Plane →L[ℝ] ℝ), IsCompact K →
      (∀ u ∈ K, ‖u‖ = 1 ∧ HasFDerivAt (⇑μ.1) f u) →
      ∀ Pl : ℤ × ℤ → ℤ × ℤ → ℝ, IsContactLimit ω K Pl → ∀ A : ℕ, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ R : ℕ in atTop, ∀ x y : ℤ × ℤ, Shape.supNorm x ≤ A * R → Shape.supNorm y ≤ A * R →
          |Pl x y - f (toPlane (y - x))| ≤ ε * R := by
  filter_upwards [ae_differenceBound P hP μ hμ] with ω hdb K f hK hKf Pl hPl A ε hε
  have hd := Main.differentiableAt_of_broaderLaw P hP μ hμ
  obtain ⟨z, hz, hzP⟩ := hPl
  filter_upwards [hdb A ε hε] with R hR x y hx hy
  -- along `z n → K` the norm difference tends to `f (y - x)`, and `Δ_{z n}(x, y)` tends to `Pl x y`
  have hlim := ContactLimitLinearAux.tendsto_norm_diff μ hd hK hKf hz x y
  have h2 : Tendsto (fun n => |((passageTime ω x (z n) : ℝ) - passageTime ω y (z n)) -
      (μ.1 (toPlane (z n - x)) - μ.1 (toPlane (z n - y)))|) atTop
      (𝓝 |Pl x y - f (toPlane (y - x))|) := ((hzP x y).sub hlim).abs
  refine le_of_tendsto h2 (Eventually.of_forall fun n => ?_)
  have h1 := hR x y (z n) hx hy
  convert h1 using 2
  ring

end AhlbergHoffman.Ordinary
