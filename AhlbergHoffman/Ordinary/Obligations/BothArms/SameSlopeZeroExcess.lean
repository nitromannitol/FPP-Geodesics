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
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Infra.Ergodic.IIDPermutationEquiv
public import AhlbergHoffman.Ordinary.Obligations.BothArms.ArmFieldsEqual
public import AhlbergHoffman.Ordinary.Obligations.BothArms.LatticeSymmetryTransport
public import AhlbergHoffman.Ordinary.Obligations.Differences.RaysLinear
public import AhlbergHoffman.Ordinary.Obligations.BothArms.SameSlopeZeroExcessAuxAssembly

/-!
# Lines of the same slope have zero excess through each other's vertices (11.2)

Source: Part I, Section 11 ((11.2): for vertices x ∈ p, y ∈ q of two lines with the same oriented slope, d_p(y) + d_q(x) = 0 and d_p(y) = d_q(x) = 0; reverse signs for the other arm).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Lines of the same slope have zero excess through each other's vertices (11.2)** (Part I, Section 11). Under A1,
almost surely for any two injective bigeodesics `p`, `q` whose forward arms are Busemann-linear to the same supporting
form `f` with positive second coefficient, the limiting excess of `p` through every vertex `y` of `q` is zero. -/
theorem ae_tendsto_passExcess_zero_of_forward_slope (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA1 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ p q : ℤ → ℤ × ℤ, Function.Injective p → IsBigeodesic ω p → Function.Injective q →
      IsBigeodesic ω q → ∀ f : Plane →L[ℝ] ℝ, IsSupporting μ f → 0 < f (!₂[0, 1]) →
        BusemannLinearTo ω (fun j : ℕ => p j) f → BusemannLinearTo ω (fun j : ℕ => q j) f →
          ∀ y ∈ Set.range q, Tendsto (fun N : ℕ => passExcess ω y (p (-(N : ℤ))) (p N)) atTop (𝓝 0) := by
  have hP' := hP
  obtain ⟨F, hF, hPF, -⟩ := hP'
  have := hF
  have hmp := measurePreserving_comp_mapEdgeSet P F hPF SameSlopeZeroExcessAux.negIso
  have h1 := ae_busemann_eq_of_forward_slope_pos P hP μ hμ
  have h2 := hmp.1.quasiMeasurePreserving.ae h1
  have h3 := ae_busemannLinearTo_of_injective_ray P hP.broaderLaw μ hμ
  filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
  exact SameSlopeZeroExcessAux.tendsto_passExcess_zero_of_reflected
    (ω' := ω ∘ SameSlopeZeroExcessAux.negIso.mapEdgeSet) (fun x y => hmp.2.1 ω x y)
    (fun g => hmp.2.2.2 ω g) hω1 hω2 hω3

end AhlbergHoffman.Ordinary
