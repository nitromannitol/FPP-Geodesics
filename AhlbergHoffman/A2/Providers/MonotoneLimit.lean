/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.A2.PartA

/-!
# Proof of `AhlbergHoffman.A2.canonicalFamily_monotone_limit`

The limit slope is in `D` by `PartA.mem_slopeSet_of_monotone`, and the families converge by
`PartA.ae_tendsto_of_monotone`.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace AhlbergHoffman.A2.Providers.MonotoneLimit

/-- **Monotone limits of slopes.** Under A2, if `r_n ∈ D` is monotone in a circular chart
and converges to `r`, then `r ∈ D`, and for canonical families `G_{r_n}`, `G_r`, almost surely
`G_{r_n}(x) → G_r(x)` in finite prefixes at every root and `B_{r_n}(x, y) = B_r(x, y)` for all
large `n`, for every pair `x, y`. -/
theorem canonicalFamily_monotone_limit (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (s : ℕ → Plane →L[ℝ] ℝ) (r : Plane →L[ℝ] ℝ)
    (hs : ∀ n, s n ∈ slopeSet P)
    (hmono : (∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW (s n) (s (n + 1)) r) ∨
      ∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW r (s (n + 1)) (s n))
    (hlim : Tendsto s atTop (𝓝 r)) :
    r ∈ slopeSet P ∧
      ∀ (Gs : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
        (∀ n, IsCanonicalFamily P (Gs n) (s n)) → IsCanonicalFamily P G r →
        ∀ᵐ ω ∂P, (∀ x : ℤ × ℤ, Tendsto (fun n => Gs n ω x) atTop (𝓝 (G ω x))) ∧
          ∃ (Bs : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ) (B : ℤ × ℤ → ℤ × ℤ → ℝ),
            (∀ n, IsBusemann ω (Gs n ω 0) (Bs n)) ∧ IsBusemann ω (G ω 0) B ∧
            ∀ x y : ℤ × ℤ, ∀ᶠ n in atTop, Bs n x y = B x y :=
  ⟨PartA.mem_slopeSet_of_monotone P hP s r hs hmono hlim,
    PartA.ae_tendsto_of_monotone P hP s r hs hmono hlim⟩

end AhlbergHoffman.A2.Providers.MonotoneLimit
