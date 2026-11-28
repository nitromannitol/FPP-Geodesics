/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.ExactForms.Forms4
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL3.Rays
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL5.Final
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL5.Strict
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL6.CoalesceOnJoining
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL6.RestrictedFinite

/-!
# Exact forms of the equality of restricted Busemann increments and of coalescence on the joining
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace AhlbergHoffman.A2.PartD

private theorem forms5_agree (P : Measure Config) [IsProbabilityMeasure P] (n t : ℤ × ℤ)
    {κ : Kernel Config Config} (hκ : IsRedrawKernel P n t κ) :
    ∀ᵐ p ∂(P.compProd κ), ∀ e ∈ edgesIn (fwdHalfPlane n t), p.1 e = p.2 e := by
  filter_upwards [Measure.ae_compProd_of_ae_ae (dl_measurableSet_agree n t) hκ.2.2.1] with q h e he
  exact (h e he).symm

private theorem forms5_marg (P : Measure Config) [IsProbabilityMeasure P] {κ : Kernel Config Config}
    (hκm : IsMarkovKernel κ) : (P.compProd κ).map Prod.fst = P := dl_fst_compProd_map P κ

/-- **Equal restricted Busemann increments on the joining**: on the stationary joining `P ⊗ κ` the
restricted Busemann increments of the two canonical ends coincide along the boundary. -/
theorem ae_restricted_busemann_eq_on_joining_proof (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : IsCanonicalFamily P G r) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {n : ℤ × ℤ}
    (hn : IsAxialOrDiagonal n) (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1)
    (t : ℤ × ℤ) {κ : Kernel Config Config} (hκ : IsRedrawKernel P n t κ) :
    ∀ᵐ q ∂(P.compProd κ), ∀ b b' : ℤ → ℤ → ℝ, IsSiteBusemann q.1 n t (G q.1 0) b →
      IsSiteBusemann q.2 n t (G q.2 0) b' → b = b' :=
  ae_restricted_busemann_eq_on_joining_of P hG t hκ
    (ae_restricted_busemann_weakly_ordered_proof P hP hG hμ hn hpos t _
      (forms5_marg P hκ.1) hκ.2.2.2.1 (forms5_agree P n t hκ))
    (ae_restricted_drift_proof P hP hμ hn hpos t)

/-- **Coalescence of the canonical tails on the joining**: on the joining `P ⊗ κ` the canonical tails
coalesce almost surely. -/
theorem ae_coalesce_on_joining_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : IsCanonicalFamily P G r) {μ : PlaneNorm}
    (hμ : IsShapeNorm P μ) {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n)
    (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1) (t : ℤ × ℤ)
    {R : Config → ℤ → ℕ → ℤ × ℤ} (hR : IsRestrictedRayFamily P n t G R) {κ : Kernel Config Config}
    (hκ : IsRedrawKernel P n t κ) :
    ∀ᵐ q ∂(P.compProd κ), Coalesce (G q.1 0) (G q.2 0) := by
  have hκm : IsMarkovKernel κ := hκ.1
  obtain ⟨_, -, hb⟩ := exists_restrictedRays_and_busemann_proof P hP hG hμ hn hpos t
  exact ae_coalesce_on_joining_of P hP hG hn t hR hκ
    (ae_restricted_rays_cross_proof P hP hG hμ hn hpos t hR _ (forms5_marg P hκm) hκ.2.2.2.1
      (forms5_agree P n t hκ))
    (ae_restricted_strict_compare_proof P t hP hR _ (forms5_marg P hκm) hκ.2.2.2.1 (forms5_agree P n t hκ))
    hb
    (ae_restricted_busemann_weakly_ordered_proof P hP hG hμ hn hpos t _
      (forms5_marg P hκm) hκ.2.2.2.1 (forms5_agree P n t hκ))
    (ae_restricted_drift_proof P hP hμ hn hpos t)

end AhlbergHoffman.A2.PartD
