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
import AhlbergHoffman.Ordinary.Obligations.Inputs.InjectiveRays
import AhlbergHoffman.Ordinary.Obligations.Differences.RaysLinear
import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.AeTendstoToContactOfBusemannLinearToAuxGeometry

/-!
# Slope-`f` rays tend to `S_f`

Source: Part I, Section 9 (conversely every slope-f ray has its vertices tending to S_f).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Slope-`f` rays tend to `S_f`** (Part I, Section 9). Under A1, for each deterministic supporting form `f`, almost surely
every ray from any root whose Busemann function is asymptotically linear to `f` has its vertices tending to the contact
`S_f` (that is, `|g n| → ∞` and `dist(ĝ n, S_f) → 0`). -/
theorem ae_tendsto_toContact_of_busemannLinearTo (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA1 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (f : Plane →L[ℝ] ℝ) (hf : IsSupporting μ f) :
    ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (g : ℕ → ℤ × ℤ), g ∈ rays ω x → BusemannLinearTo ω g f →
      Tendsto g atTop (toContact (contactArc μ f)) := by
  filter_upwards [ae_injective_of_isRay_of_isBigeodesic P hP,
    ae_busemannLinearTo_of_injective_ray P hP.broaderLaw μ hμ] with ω hinj hlin x g hg hgf
  have hginj : Function.Injective g := hinj.1 g hg.2
  obtain ⟨ρ, -, hgρ, hdir⟩ := hlin x g hg hginj
  obtain rfl := AeTendstoToContactOfBusemannLinearToAux.eq_of_busemannLinearTo hgρ hgf
  have hesc : Tendsto g atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact hginj.tendsto_cofinite
  exact AeTendstoToContactOfBusemannLinearToAux.tendsto_toContact_of_dir_subset hesc hdir

end AhlbergHoffman.Ordinary
