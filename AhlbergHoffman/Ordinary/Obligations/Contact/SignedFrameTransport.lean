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
public import AhlbergHoffman.Ordinary.Obligations.Inputs.LatticeSymmetry
public import AhlbergHoffman.Ordinary.Obligations.Contact.SignedFrameTransportAuxGeometry
public import AhlbergHoffman.Ordinary.Obligations.Contact.SignedFrameTransportAuxTransport

/-!
# Reduction of (8.4) to the standard frame

Source: Part I, Section 8 ("Use a signed permutation of the axes in which the supporting form `f` has `f(e₂) > 0`"), Part I, Section 2 (lattice symmetry).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Reduction of (8.4) to the standard frame** (Part I, Section 8). Under the broader law, suppose that for every
supporting form with positive second coefficient the differences `T(x, z) - T(y, z)` converge almost surely at every
pair as `z` tends to its contact. Then the same holds for every supporting form. -/
theorem ae_exists_tendsto_contactArc_of_standardFrame (P : Measure Config) [IsProbabilityMeasure P]
    (hP : BroaderLaw P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (hstd : ∀ g : Plane →L[ℝ] ℝ, IsSupporting μ g → 0 < g (!₂[0, 1]) →
      ∀ᵐ ω ∂P, ∃ B : ℤ × ℤ → ℤ × ℤ → ℝ, ∀ x y : ℤ × ℤ,
        Tendsto (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω y z) (toContact (contactArc μ g))
          (𝓝 (B x y)))
    (f : Plane →L[ℝ] ℝ) (hf : IsSupporting μ f) :
    ∀ᵐ ω ∂P, ∃ B : ℤ × ℤ → ℤ × ℤ → ℝ, ∀ x y : ℤ × ℤ,
      Tendsto (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω y z) (toContact (contactArc μ f))
        (𝓝 (B x y)) := by
  obtain ⟨F, hF, hPF, -⟩ := hP.exists_atom_lt_half
  have hsymm := shapeNorm_swap_and_reflect P F hPF μ hμ
  obtain ⟨Fr, hFr, hpos⟩ := SignedFrameTransportAux.exists_frame_pull_pos (fun x => (hsymm x).1)
    (fun x => (hsymm x).2) hf
  exact SignedFrameTransportAux.ae_exists_tendsto_of_pull hPF Fr hFr f
    (hstd _ (Fr.isSupporting_pull hFr hf) hpos)

end AhlbergHoffman.Ordinary
