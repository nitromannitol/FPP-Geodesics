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
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.PrescribedFamily
public import AhlbergHoffman.Ordinary.Obligations.Inputs.UniqueGeodesics
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.ExistsMeasurableCovariantFamilyAuxGeometry
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.ExistsMeasurableCovariantFamilyAuxEvent

/-!
# A measurable covariant version of the prescribed family

Source: Part I, Section 9 (the limits are measurable along every deterministic sequence; translation cofinality gives covariance; invariant full event, empty path on its complement).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **A measurable covariant version of the prescribed family** (Part I, Section 9). Under A1, for each deterministic
supporting form `f`, there is a family `G ω x` of paths, measurable in `ω`, covariant under translation of the
configuration for every `ω`, such that almost surely each `G ω x` is an injective ray from `x` that is Busemann-linear to
`f`, the unique such ray at `x`, the rays of different roots coalesce, and the family is consistent along each ray
(`G ω (G ω x n) = G ω x (n + ·)`). -/
theorem exists_measurable_covariant_family (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (f : Plane →L[ℝ] ℝ) (hf : IsSupporting μ f) :
    ∃ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ,
      (∀ x n, Measurable fun ω => G ω x n) ∧
      (∀ (z : ℤ × ℤ) (ω : Config) (x : ℤ × ℤ) (n : ℕ), G (Shape.shift z ω) x n = G ω (x + z) n - z) ∧
      ∀ᵐ ω ∂P, (∀ x, G ω x ∈ rays ω x ∧ Function.Injective (G ω x) ∧ BusemannLinearTo ω (G ω x) f) ∧
        (∀ x, ∀ g ∈ rays ω x, BusemannLinearTo ω g f → g = G ω x) ∧
        (∀ x y, ∃ m n : ℕ, ∀ k : ℕ, G ω x (m + k) = G ω y (n + k)) ∧
        (∀ (x : ℤ × ℤ) (n : ℕ), G ω (G ω x n) = fun k => G ω x (n + k)) := by
  classical
  obtain ⟨F, hFprob, hIID, -⟩ := id hP
  have hfam := ae_prescribed_coalescing_family P hP μ hμ f hf
  have hgeo := ae_forall_pos_and_existsUnique_isGeodesic P hP
  -- pathwise data: geodesics exist, and the prescribed family of A1-FAMILY
  have hdata : ∀ᵐ ω ∂P, ExistsMeasurableCovariantFamilyAux.FamilyData (contactArc μ f) f ω := by
    filter_upwards [hfam, hgeo] with ω h1 h2
    exact ⟨fun u v => (h2.2 u v).exists, h1⟩
  -- a measurable shift-invariant full event on which the pathwise data hold
  obtain ⟨Ω₀, hΩm, hΩfull, hΩinv, hΩdata⟩ :=
    ExistsMeasurableCovariantFamilyAux.exists_invariant_measurable_full hIID hdata
  obtain ⟨u, hu⟩ := Convex.IsSupporting.contactArc_nonempty (μ := μ.1) hf
  have hNe : (toContact (contactArc μ f)).NeBot := toContact_neBot hu hu.1
  have hK : IsCompact (contactArc μ f) := Convex.isCompact_contactArc (μ := μ.1) f
  refine ⟨ExistsMeasurableCovariantFamilyAux.famRay f Ω₀, fun x n => ?_, ?_, ?_⟩
  · exact ExistsMeasurableCovariantFamilyAux.measurable_famRay hK ⟨u, hu⟩ hNe f hΩm hΩdata x n
  · exact fun z ω x n => ExistsMeasurableCovariantFamilyAux.famRay_shift hΩinv z ω x n
  · filter_upwards [hΩfull] with ω hω
    obtain ⟨-, G, h1, h2, h3, -⟩ := hΩdata ω hω
    have hfix : ∀ x, ExistsMeasurableCovariantFamilyAux.IsFixedRay f ω x (G x) := fun x =>
      ⟨(h1 x).1, (h1 x).2.2⟩
    have hG : ExistsMeasurableCovariantFamilyAux.famRay f Ω₀ ω = G := funext fun x =>
      ExistsMeasurableCovariantFamilyAux.famRay_eq_of_mem hω hfix (fun x g hg => h2 x g hg.1 hg.2) x
    rw [hG]
    refine ⟨h1, h2, h3, fun x n => ?_⟩
    have hs := (hfix x).suffix n
    exact (h2 _ _ hs.1 hs.2).symm

end AhlbergHoffman.Ordinary
