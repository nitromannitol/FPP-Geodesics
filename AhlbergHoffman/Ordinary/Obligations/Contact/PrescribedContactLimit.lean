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
public import AhlbergHoffman.Bigeo.Part2.SelectedAux
public import AhlbergHoffman.Ordinary.Obligations.Contact.ContactLimitStandardFrame
public import AhlbergHoffman.Ordinary.Obligations.Contact.SignedFrameTransport
public import AhlbergHoffman.Ordinary.Obligations.Contact.PrescribedContactLimitAuxGeometry
public import AhlbergHoffman.Ordinary.Obligations.Differences.RaysLinear

/-!
# Prescribed-contact convergence (8.4)

Source: Part I, Section 8 ((8.4): ordinary differences converge at a prescribed contact; rays of slope f have this Busemann function).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Prescribed-contact convergence (8.4)** (Part I, Section 8). Under the broader law, for each deterministic
supporting form `f`, almost surely the ordinary differences `T(x, z) − T(y, z)` converge at every pair as `z` tends to
the contact `K = S_f`, and every injective ray whose Busemann function is asymptotically linear to `f` has the limit
`B_K` as its Busemann function. -/
theorem ae_tendsto_contact (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (f : Plane →L[ℝ] ℝ) (hf : IsSupporting μ f) :
    ∀ᵐ ω ∂P, ∃ B : ℤ × ℤ → ℤ × ℤ → ℝ,
      (∀ x y : ℤ × ℤ, Tendsto (fun z => (passageTime ω x z : ℝ) - passageTime ω y z)
        (toContact (contactArc μ f)) (𝓝 (B x y))) ∧
      ∀ g : ℕ → ℤ × ℤ, IsRay ω g → Function.Injective g → BusemannLinearTo ω g f → IsBusemann ω g B := by
  have hconv := ae_exists_tendsto_contactArc_of_standardFrame P hP μ hμ
    (fun g hg hg2 => ae_exists_tendsto_contactArc_of_pos P hP μ hμ g hg hg2) f hf
  filter_upwards [hconv, ae_busemannLinearTo_of_injective_ray P hP μ hμ] with ω ⟨B, hB⟩ hlin
  refine ⟨B, hB, fun g hray hinj hg => ?_⟩
  obtain ⟨ρ, -, hρ, hdir⟩ := hlin (g 0) g ⟨rfl, hray⟩ hinj
  have hρf : ρ = f := Bigeo.Part2.busemannLinearTo_unique hρ hg
  rw [hρf] at hdir
  have hg' := PrescribedContactLimitAux.tendsto_toContact_of_dir_subset hinj hdir
  exact fun x y => (hB x y).comp hg'

end AhlbergHoffman.Ordinary
