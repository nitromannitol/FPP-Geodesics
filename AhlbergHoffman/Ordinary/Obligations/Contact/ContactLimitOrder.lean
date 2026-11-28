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
public import AhlbergHoffman.Ordinary.Obligations.Contact.CalibratedRay
public import AhlbergHoffman.Ordinary.Obligations.Contact.MeetingOfRays
public import AhlbergHoffman.Ordinary.Obligations.Contact.ContactLimitOrderAuxGeometry

/-!
# Ordering of ordinary limits at separated contacts (8.2)

Source: Part I, Section 8 ((8.2): `u_ab(s) ≤ l_ab(t)` for `s < t` when `b₁ - a₁ > H_a + H_b`).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Ordering of ordinary limits at separated contacts (8.2)** (Part I, Section 8). Under the broader law, almost
surely the following holds for every compact set `U` of unit vectors in the open upper half-plane and every two
supporting forms `fs`, `ft` whose contacts lie in `U`, with the contact of `fs` strictly to the left of that of `ft`:
if `a`, `b` lie on one row with `a₁ + Ha + Hb < b₁`, where `Ha`, `Hb` bound, for all late terminals `z → U`, how far
below or on its own row any simple geodesic from `a` (resp. `b`) to `z` strays from `a` (resp. `b`), then every
ordinary limit `Ps` at the contact of `fs` and every ordinary limit `Pt` at the contact of `ft` satisfy
`Ps(a, b) ≤ Pt(a, b)`. -/
theorem ae_contactLimit_le_of_separated (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ U : Set Plane, IsCompact U → (∀ u ∈ U, ‖u‖ = 1 ∧ 0 < u 1) →
      ∀ fs ft : Plane →L[ℝ] ℝ, IsSupporting μ fs → IsSupporting μ ft →
        contactArc μ fs ⊆ U → contactArc μ ft ⊆ U →
        (∀ u ∈ contactArc μ fs, ∀ v ∈ contactArc μ ft, u 0 * v 1 < v 0 * u 1) →
        ∀ (a b : ℤ × ℤ) (Ha Hb : ℕ), a.2 = b.2 → a.1 + Ha + Hb < b.1 →
          (∀ᶠ z in toContact U, ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω p →
            ∀ w ∈ p.support, w.2 ≤ a.2 → ‖toPlane (w - a)‖ ≤ Ha) →
          (∀ᶠ z in toContact U, ∀ p : grid.Walk b z, p.IsPath → IsGeodesic ω p →
            ∀ w ∈ p.support, w.2 ≤ b.2 → ‖toPlane (w - b)‖ ≤ Hb) →
          ∀ Ps Pt : ℤ × ℤ → ℤ × ℤ → ℝ, IsContactLimit ω (contactArc μ fs) Ps →
            IsContactLimit ω (contactArc μ ft) Pt → Ps a b ≤ Pt a b := by
  filter_upwards [ae_exists_calibratedRay P hP μ hμ] with ω hω
  intro U hUc hU1 fs ft hfs hft hsU htU hsep a b Ha Hb hab hsepab hlateA hlateB Ps Pt hPs hPt
  have hdiff : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ μ.1 x := fun x hx =>
    Main.differentiableAt_of_broaderLaw P hP μ hμ x hx
  have hds : ∀ u ∈ contactArc μ fs, ‖u‖ = 1 ∧ HasFDerivAt (⇑μ.1) fs u := fun u hu =>
    ⟨hu.1, ContactLimitOrderAux.hasFDerivAt_of_mem_contactArc hfs hdiff hu⟩
  have hdt : ∀ u ∈ contactArc μ ft, ‖u‖ = 1 ∧ HasFDerivAt (⇑μ.1) ft u := fun u hu =>
    ⟨hu.1, ContactLimitOrderAux.hasFDerivAt_of_mem_contactArc hft hdiff hu⟩
  have hcs := ContactLimitOrderAux.isCompact_contactArc μ fs
  have hct := ContactLimitOrderAux.isCompact_contactArc μ ft
  -- the calibrated ray `p` from `b` for `Ps` and the calibrated ray `q` from `a` for `Pt`
  obtain ⟨p, hp, hpinj, hpdir, -, hpret, hp81⟩ := hω _ fs hcs hds Ps hPs b
  obtain ⟨q, hq, hqinj, hqdir, -, hqret, hq81⟩ := hω _ ft hct hdt Pt hPt a
  obtain ⟨hpadj, -⟩ := hp.2
  obtain ⟨hqadj, -⟩ := hq.2
  have hpg : Tendsto p atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact hpinj.tendsto_cofinite
  have hqg : Tendsto q atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact hqinj.tendsto_cofinite
  have hs1 : ∀ u ∈ contactArc μ fs, 0 < u 1 := fun u hu => (hU1 u (hsU hu)).2
  have ht1 : ∀ u ∈ contactArc μ ft, 0 < u 1 := fun u hu => (hU1 u (htU hu)).2
  obtain ⟨us, hus⟩ := ContactLimitOrderAux.dir_nonempty hpg
  obtain ⟨ut, hut⟩ := ContactLimitOrderAux.dir_nonempty hqg
  obtain ⟨c₀, c₁, hc, hc₀, hc₁⟩ := ContactLimitOrderAux.exists_slope_gap hcs hct ⟨us, hpdir hus⟩
    ⟨ut, hqdir hut⟩ hs1 ht1 hsep
  -- a common vertex of the two rays
  obtain ⟨i, j, hij⟩ := exists_common_vertex_of_separated_paths p q hpadj hqadj a b hab hq.1 hp.1 Ha Hb
    hsepab (ContactLimitOrderAux.retained_bound htU Ha hlateA hqret)
    (ContactLimitOrderAux.retained_bound hsU Hb hlateB hpret)
    (ContactLimitOrderAux.tendsto_snd_atTop hct hqg hqdir ht1)
    (ContactLimitOrderAux.tendsto_snd_atTop hcs hpg hpdir hs1) c₀ c₁ hc
    (ContactLimitOrderAux.eventually_fst_le hcs hpg hpdir hc₀)
    (ContactLimitOrderAux.eventually_le_fst hct hqg hqdir hc₁)
  -- (8.1a) at the common vertex
  have h1 := hp81 _ Pt hPt a i
  have h2 := hq81 _ Ps hPs a j
  rw [hij] at h1
  rw [hPt.self a, hPs.self a] at h2
  linarith

end AhlbergHoffman.Ordinary
