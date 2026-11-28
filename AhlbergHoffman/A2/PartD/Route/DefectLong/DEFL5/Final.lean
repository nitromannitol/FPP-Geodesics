/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL5.Cross
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL5.PlanarDiagCross

/-!
# The restricted Busemann order, crossing and strict comparison
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- The planar facts hold for every axial or diagonal normal. -/
theorem halfPlanePlanar_of_axialOrDiagonal {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n) (t : ℤ × ℤ) :
    HalfPlanePlanar n t := by
  by_cases hd : n.1 ≠ 0 ∧ n.2 ≠ 0
  · exact halfPlanePlanar_diag hn hd t
  · exact halfPlanePlanar_axial (IsAxial.of_axialOrDiagonal hn hd) t

/-- **Ordering of the forward ends**: in any coupling `π` with marginals `P` agreeing on `H` (so that the restricted metrics coincide),
the restricted Busemann increments of the two canonical ends are weakly ordered along the boundary: almost surely
either `B^H_{G(ω)}(p_i, p_j) ≤ B^H_{G(ω')}(p_i, p_j)` for all `i ≤ j`, or the reverse for all `i ≤ j`
(planar crossing of `T_H`-geodesics; equality when the ends coincide). -/
theorem ae_restricted_busemann_weakly_ordered_proof (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : IsCanonicalFamily P G r) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {n : ℤ × ℤ}
    (hn : IsAxialOrDiagonal n) (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1)
    (t : ℤ × ℤ) (π : Measure (Config × Config)) (h1 : π.map Prod.fst = P) (h2 : π.map Prod.snd = P)
    (hagree : ∀ᵐ p ∂π, ∀ e ∈ edgesIn (fwdHalfPlane n t), p.1 e = p.2 e) :
    ∀ᵐ p ∂π, ∀ b b' : ℤ → ℤ → ℝ, IsSiteBusemann p.1 n t (G p.1 0) b →
      IsSiteBusemann p.2 n t (G p.2 0) b' →
      (∀ i j : ℤ, i ≤ j → b i j ≤ b' i j) ∨ (∀ i j : ℤ, i ≤ j → b' i j ≤ b i j) :=
  ae_restricted_busemann_weakly_ordered_of (fun {_ _} hn' => halfPlanePlanar_of_axialOrDiagonal hn' _)
    P hP hG hμ hn hpos t π h1 h2 hagree

/-- **Crossing step**: under A2, for
`r` with a canonical family `G`, the shape norm `μ`, an axial or diagonal normal `n` strictly positive on the
contact arc `S_r` and restricted rays `R`, in a coupling `π` agreeing on `H` (so that the restricted metrics `T_H` of
the two copies coincide), if the canonical ends of `ω, ω'` differ there is a side `σ` such that for all sites
`i, j` in the order `σ` the restricted rays `R_i(ω)` and `R_j(ω')` meet. The proof has to establish, almost surely:
the `T_H`-rays `R_i` are injective, hence leave every finite set (positive weights, A2); two `T_H`-rays that do not
coalesce meet in a finite set (finite `T_H`-geodesics are unique: no ties, by the no-ties condition in A2), so the tails of `G(ω)` and
`G(ω')`, which the rays `R_i(ω)`, `R_j(ω')` follow, are eventually disjoint; and the planar crossing in the
half-plane (`R_i(ω)` runs from `p_i` to the tail of `G(ω)`, `R_j(ω')` from the other side of `p_i` to the tail of
`G(ω')`, which lies on the other side of `R_i(ω)`). Without A2 the statement is false (zero weights allow
non-coalescing restricted rays that never meet). -/
theorem ae_restricted_rays_cross_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : IsCanonicalFamily P G r) {μ : PlaneNorm}
    (hμ : IsShapeNorm P μ) {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n)
    (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1) (t : ℤ × ℤ)
    {R : Config → ℤ → ℕ → ℤ × ℤ} (hR : IsRestrictedRayFamily P n t G R) (π : Measure (Config × Config))
    (h1 : π.map Prod.fst = P) (h2 : π.map Prod.snd = P)
    (hagree : ∀ᵐ p ∂π, ∀ e ∈ edgesIn (fwdHalfPlane n t), p.1 e = p.2 e) :
    ∀ᵐ p ∂π, ¬ Coalesce (G p.1 0) (G p.2 0) → ∃ σ : Bool, ∀ i j : ℤ, (if σ then i < j else j < i) →
      ∃ a b, R p.1 i a = R p.2 j b :=
  ae_restricted_rays_cross_of (fun {_ _} hn' => halfPlanePlanar_of_axialOrDiagonal hn' _)
    P hP hG hμ hn hpos t hR π h1 h2 hagree

end AhlbergHoffman.A2.PartD
