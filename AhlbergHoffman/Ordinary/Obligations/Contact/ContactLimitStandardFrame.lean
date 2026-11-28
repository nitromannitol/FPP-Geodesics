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
public import AhlbergHoffman.Ordinary.Main.Differentiability
public import AhlbergHoffman.Ordinary.Obligations.Inputs.LatticeSymmetry
public import AhlbergHoffman.Ordinary.Obligations.Contact.ZeroWidth
public import AhlbergHoffman.Ordinary.Obligations.Contact.StrictDifferencePersists
public import AhlbergHoffman.Ordinary.Obligations.Contact.ContactOrder
public import AhlbergHoffman.Ordinary.Obligations.Contact.ContactLimitStandardFrameAuxGeometry

/-!
# Convergence at a prescribed contact in the standard frame

Source: Part I, Section 8 ((8.4): ordinary differences converge at a prescribed contact; the contradiction from a strict difference).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Convergence at a prescribed contact in the standard frame** (Part I, Section 8). Under the broader law, for
each deterministic supporting form `f` with `f e₂ > 0`, almost surely the differences `T(x, z) - T(y, z)` converge at
every pair of sites as `z` tends to the contact of `f`. -/
theorem ae_exists_tendsto_contactArc_of_pos (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (f : Plane →L[ℝ] ℝ) (hf : IsSupporting μ f)
    (hf2 : 0 < f (!₂[0, 1])) :
    ∀ᵐ ω ∂P, ∃ B : ℤ × ℤ → ℤ × ℤ → ℝ, ∀ x y : ℤ × ℤ,
      Tendsto (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω y z) (toContact (contactArc μ f))
        (𝓝 (B x y)) := by
  obtain ⟨F, hF, hPF⟩ := hP.exists_isIIDWeights
  have hsymm := shapeNorm_swap_and_reflect P F hPF μ hμ
  have hdiff := Main.differentiableAt_of_broaderLaw P hP μ hμ
  have hpos : ∀ u ∈ contactArc μ f, 0 < u 1 :=
    (contactArc_pos_and_lt_of_firstCoeff_lt μ (fun x => (hsymm x).1) (fun x => (hsymm x).2) hdiff f f hf hf hf2
      hf2).1
  filter_upwards [ae_limsup_eq_liminf_of_sameRow P hP μ hμ f hf hf2,
    ae_exists_rowPair_ne_of_contactLimit_ne P hP μ hμ] with ω hW hPers
  refine ⟨fun x y => Filter.limsup (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω y z)
    (toContact (contactArc μ f)), fun x y => ?_⟩
  exact ContactLimitStandardFrameAux.tendsto_diff_of_limsup_eq_liminf ω _ x y
    (ContactLimitStandardFrameAux.limsup_eq_liminf_of_persist ω (contactArc μ f)
      (ContactLimitStandardFrameAux.isCompact_contactArc μ f) (ContactLimitStandardFrameAux.contactArc_nonempty hf)
      (fun u hu => hu.1) hW (hPers f hf hpos) x y)

end AhlbergHoffman.Ordinary
