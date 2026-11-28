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
public import AhlbergHoffman.Ordinary.Obligations.Contact.ContactLimitOrder
public import AhlbergHoffman.Ordinary.Obligations.Inputs.LatticeSymmetry
public import AhlbergHoffman.Ordinary.Obligations.BothArms.LatticeSymmetryTransport
public import AhlbergHoffman.Ordinary.Obligations.BothArms.ContactLimitOrderLowerAuxGeometry

/-!
# Ordering of ordinary limits at separated lower contacts (8.2, reflected)

Source: Part I, Section 13 ('both signs satisfy the separation in (8.2)': (8.2) for contacts in the lower half-plane, in the frame with reversed vertical coordinate and the same horizontal axis).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Ordering of ordinary limits at separated lower contacts (8.2, reflected)** (Part I, Section 13). Under the broader
law, almost surely the following holds for every compact set `U` of unit vectors in the open lower half-plane and every
two supporting forms `fs`, `ft` whose contacts lie in `U`, with the contact of `fs` strictly to the left of that of `ft`
in the reflected frame (`v₀ u₁ < u₀ v₁` for `u ∈ S_{fs}`, `v ∈ S_{ft}`): if `a`, `b` lie on one row with
`a₁ + Ha + Hb < b₁`, where `Ha`, `Hb` bound, for all late terminals `z → U`, how far above or on its own row any simple
geodesic from `a` (resp. `b`) to `z` strays, then every ordinary limit `Ps` at `S_{fs}` and every ordinary limit `Pt` at
`S_{ft}` satisfy `Ps(a, b) ≤ Pt(a, b)`. -/
theorem ae_contactLimit_le_of_separated_lower (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ U : Set Plane, IsCompact U → (∀ u ∈ U, ‖u‖ = 1 ∧ u 1 < 0) →
      ∀ fs ft : Plane →L[ℝ] ℝ, IsSupporting μ fs → IsSupporting μ ft →
        contactArc μ fs ⊆ U → contactArc μ ft ⊆ U →
        (∀ u ∈ contactArc μ fs, ∀ v ∈ contactArc μ ft, v 0 * u 1 < u 0 * v 1) →
        ∀ (a b : ℤ × ℤ) (Ha Hb : ℕ), a.2 = b.2 → a.1 + Ha + Hb < b.1 →
          (∀ᶠ z in toContact U, ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω p →
        ∀ w ∈ p.support, a.2 ≤ w.2 → ‖toPlane (w - a)‖ ≤ Ha) →
          (∀ᶠ z in toContact U, ∀ p : grid.Walk b z, p.IsPath → IsGeodesic ω p →
        ∀ w ∈ p.support, b.2 ≤ w.2 → ‖toPlane (w - b)‖ ≤ Hb) →
          ∀ Ps Pt : ℤ × ℤ → ℤ × ℤ → ℝ, IsContactLimit ω (contactArc μ fs) Ps →
            IsContactLimit ω (contactArc μ ft) Pt → Ps a b ≤ Pt a b := by
  obtain ⟨F, hF, hPF, -⟩ := hP.exists_atom_lt_half
  obtain ⟨hmp, hT, hG, -⟩ := measurePreserving_comp_mapEdgeSet P F hPF ContactLimitOrderLowerAux.reflIso
  have hμrefl : ∀ x, μ.1 (ContactLimitOrderLowerAux.reflLIE x) = μ.1 x := fun x =>
    ContactLimitOrderLowerAux.norm_reflLIE μ (fun y => (shapeNorm_swap_and_reflect P F hPF μ hμ y).1)
      (fun y => (shapeNorm_swap_and_reflect P F hPF μ hμ y).2) x
  filter_upwards [hmp.quasiMeasurePreserving.ae (ae_contactLimit_le_of_separated P hP μ hμ)] with ω hω
  exact ContactLimitOrderLowerAux.lowerOrder_of_upperOrder hμrefl (hT ω) (fun p => hG ω p) hω

end AhlbergHoffman.Ordinary
