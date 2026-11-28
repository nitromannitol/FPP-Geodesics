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
public import AhlbergHoffman.Ordinary.Obligations.Inputs.InjectiveRays
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.ExistsMeasurableCovariantFamily
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.AeTendstoToContactOfBusemannLinearTo
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.NoLineOfSlopeAuxGeometry
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.NoLineOfSlopeAuxAncestors
public import AhlbergHoffman.R418.Geometry.Main

/-!
# No line of a prescribed slope

Source: Part I, Section 9 (two opposite prescribed supports; the rightmost-site argument).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **No line of a prescribed slope** (Part I, Section 9). Under A1, for each deterministic supporting form `f`,
almost surely no bigeodesic has a forward arm whose Busemann function is asymptotically linear to `f`. -/
theorem ae_no_bigeodesic_of_busemannLinearTo (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (f : Plane →L[ℝ] ℝ) (hf : IsSupporting μ f) :
    ∀ᵐ ω ∂P, ¬ ∃ q : ℤ → ℤ × ℤ, IsBigeodesic ω q ∧ BusemannLinearTo ω (fun j : ℕ => q j) f := by
  -- the measurable covariant family of slope-`f` rays
  obtain ⟨G, hmeas, hcov, hae⟩ := exists_measurable_covariant_family P hP μ hμ f hf
  have hsmooth : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ μ.1 x :=
    Main.differentiableAt_of_broaderLaw P hP.broaderLaw μ hμ
  -- a lattice frame whose half-plane contains the contact arc
  obtain ⟨F, hF⟩ := R418.geometry_frame hP hμ hsmooth hf
  have hK : IsCompact (contactArc μ f) := Convex.isCompact_contactArc (μ := μ.1) f
  have hne : (contactArc μ f).Nonempty := Convex.IsSupporting.contactArc_nonempty (μ := μ.1) hf
  -- every ancestor set of the family is finite (the rightmost-site count)
  have hfin : ∀ᵐ ω ∂P, ∀ v, {z | ∃ n, G ω z n = v}.Finite := by
    refine NoLineOfSlopeAux.ae_finite_anc hP F G hmeas hcov ?_ ?_ ?_ ?_
    · filter_upwards [hae] with ω h x
      exact (h.1 x).1.1
    · filter_upwards [hae] with ω h
      exact h.2.2.2
    · filter_upwards [hae] with ω h
      exact h.2.2.1
    · filter_upwards [hae, ae_tendsto_toContact_of_busemannLinearTo P hP μ hμ f hf] with ω h ht x
      exact NoLineOfSlopeAux.tendsto_fst_of_tendsto_toContact hK hne F hF
        (ht x (G ω x) (h.1 x).1 (h.1 x).2.2)
  filter_upwards [hae, hfin, ae_injective_of_isRay_of_isBigeodesic P hP] with ω h hfin' hinj
  rintro ⟨q, hq, hB⟩
  exact NoLineOfSlopeAux.false_of_finite_anc h.2.1 hfin' hinj.2 hq hB

end AhlbergHoffman.Ordinary
