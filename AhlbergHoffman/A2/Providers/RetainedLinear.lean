/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsLabelSkeleton
public import AhlbergHoffman.A2.Surface.IsRetained
public import AhlbergHoffman.A2.Surface.IsLabel
public import AhlbergHoffman.A2.PartA

/-!
# Proof of `AhlbergHoffman.A2.retained_busemann_linear`

`PartA.ae_existsUnique_isLabel` (labels), `PartA.ae_retained_uniform` (uniform linearity) and
`PartA.ae_retained_realized` (every slope of `D` is realized), on one event.
-/

public section

open MeasureTheory

namespace AhlbergHoffman.A2.Providers.RetainedLinear

/-- **Linearity of the retained rays.** Under A2, for a label skeleton `Q` and canonical families
`G q` (`q ∈ Q`), almost surely: every retained ray has a unique label; for each test root `x`,
`|B_g(x, x + z) - ℓ(g)(z)| ≤ ε |z|` for `|z| ≥ N(ε)` uniformly over all retained rays `g`; and
every `r ∈ D` is realized at every root by a retained ray Busemann-linear to `r`. -/
theorem retained_busemann_linear (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (Q : Set (Plane →L[ℝ] ℝ)) (hQ : IsLabelSkeleton (slopeSet P) Q)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ q ∈ Q, IsCanonicalFamily P (G q) q) :
    ∀ᵐ ω ∂P,
      (∀ v : ℤ × ℤ, ∀ g ∈ rays ω v, IsRetained (slopeSet P) G ω g →
        ∃! r : Plane →L[ℝ] ℝ, IsLabel (slopeSet P) Q G ω g r) ∧
      (∀ x : ℤ × ℤ, ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, ∀ v : ℤ × ℤ, ∀ g ∈ rays ω v,
        IsRetained (slopeSet P) G ω g → ∃ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g B ∧
          ∀ r : Plane →L[ℝ] ℝ, IsLabel (slopeSet P) Q G ω g r → ∀ z : ℤ × ℤ,
            N ≤ ‖toPlane z‖ → |B x (x + z) - r (toPlane z)| ≤ ε * ‖toPlane z‖) ∧
      ∀ r ∈ slopeSet P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, IsRetained (slopeSet P) G ω g ∧
        BusemannLinearTo ω g r :=
  by
    filter_upwards [PartA.ae_existsUnique_isLabel P hP Q hQ G hG, PartA.ae_retained_uniform P hP Q hQ G hG,
      PartA.ae_retained_realized P hP Q hQ G hG] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩

end AhlbergHoffman.A2.Providers.RetainedLinear
