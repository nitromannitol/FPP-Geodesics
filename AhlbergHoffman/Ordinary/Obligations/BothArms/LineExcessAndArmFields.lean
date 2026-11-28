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
import AhlbergHoffman.Ordinary.Obligations.BothArms.LineExcessAndArmFieldsAuxGeometry

/-!
# The limiting excess of a line and equal arm fields (11.1), (11.2)

Source: Part I, Section 11 ((11.1): the limiting excess d_q(y) = (B_{q^-} + B_{q^+})(y, o) ≥ 0), Part I, Section 11 ((11.2): equal arm fields give d_p(y) = d_q(x) = 0).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The limiting excess of a line and equal arm fields (11.1), (11.2)** (Part I, Section 11). For a bigeodesic `p`
the finite excesses `T(y, p(-N)) + T(y, p N) - T(p(-N), p N)` decrease with `N` to `(B⁻ + B⁺)(y, p 0) ≥ 0`, where `B^±`
are the Busemann functions of the two arms. If the arm fields of two bigeodesics `p`, `q` coincide, then the excess of `p`
through every vertex `y` of `q` tends to zero. -/
theorem tendsto_passExcess_of_isBigeodesic (ω : Config) (p q : ℤ → ℤ × ℤ) (hp : IsBigeodesic ω p)
    (hq : IsBigeodesic ω q) :
    (∀ y : ℤ × ℤ, Antitone (fun N : ℕ => passExcess ω y (p (-(N : ℤ))) (p N)) ∧
      ∀ Bp Bm : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω (fun j : ℕ => p j) Bp →
        IsBusemann ω (fun j : ℕ => p (-(j : ℤ))) Bm →
          Tendsto (fun N : ℕ => passExcess ω y (p (-(N : ℤ))) (p N)) atTop (𝓝 (Bm y (p 0) + Bp y (p 0))) ∧
            0 ≤ Bm y (p 0) + Bp y (p 0)) ∧
    ∀ Bp Bm Cp Cm : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω (fun j : ℕ => p j) Bp →
      IsBusemann ω (fun j : ℕ => p (-(j : ℤ))) Bm → IsBusemann ω (fun j : ℕ => q j) Cp →
      IsBusemann ω (fun j : ℕ => q (-(j : ℤ))) Cm → Bp = Cp → Bm = Cm →
        ∀ y ∈ Set.range q, Tendsto (fun N : ℕ => passExcess ω y (p (-(N : ℤ))) (p N)) atTop (𝓝 0) := by
  exact ⟨fun y => LineExcessAndArmFieldsAux.part_one hp y, fun Bp Bm Cp Cm hBp hBm hCp hCm e1 e2 =>
    LineExcessAndArmFieldsAux.part_two hp hq hBp hBm hCp hCm e1 e2⟩

end AhlbergHoffman.Ordinary
