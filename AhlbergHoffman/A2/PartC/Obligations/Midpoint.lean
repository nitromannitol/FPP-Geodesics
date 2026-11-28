/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.PartA.Obligations.Compare
public import AhlbergHoffman.A2.PartA.Obligations.References
public import AhlbergHoffman.A2.PartA.Obligations.TheoremA
public import AhlbergHoffman.A2.PartA.Obligations.Families
public import AhlbergHoffman.A2.PartB.Obligations.GapSet
public import AhlbergHoffman.A2.PartC.Obligations.Sector
public import AhlbergHoffman.A2.PartC.Obligations.Strip
public import AhlbergHoffman.A2.PartC.Barrier.InnerActive
public import AhlbergHoffman.A2.PartC.Barrier.InnerSymmetry
public import AhlbergHoffman.A2.PartC.MidpointAux.SharedFaceBracket
public import AhlbergHoffman.A2.PartC.MidpointAux.SharedFacePrimitive
public import AhlbergHoffman.A2.PartC.MidpointAux.CornerGeometry
public import AhlbergHoffman.A2.PartC.MidpointAux.WedgeCompare
public import AhlbergHoffman.A2.PartC.MidpointAux.Walks
public import AhlbergHoffman.A2.PartC.MidpointProofs.RegularEndpoint
public import AhlbergHoffman.A2.PartC.MidpointProofs.CornerWedge
public import AhlbergHoffman.A2.PartC.MidpointProofs.Disjoint
public import AhlbergHoffman.A2.PartC.MidpointProofs.Sequence
public import AhlbergHoffman.A2.PartC.MidpointProofs.Remaining
import AhlbergHoffman.A2.PartC.DisplacementAux
import AhlbergHoffman.A2.PartC.Barrier.GapProbability
import AhlbergHoffman.A2.PartC.Barrier.EndIntervals
import AhlbergHoffman.A2.PartC.Barrier.SupportDirection
import AhlbergHoffman.A2.PartC.Barrier.CornerOrder
import AhlbergHoffman.A2.PartC.Barrier.Back
import AhlbergHoffman.A2.PartC.Barrier.OuterSlopes
import AhlbergHoffman.A2.PartC.Barrier.BackActive
import AhlbergHoffman.A2.PartC.Barrier.Exclusion
import AhlbergHoffman.A2.PartC.Barrier.FiniteUnion
import AhlbergHoffman.A2.PartC.Barrier.CornerEvent
import AhlbergHoffman.A2.PartC.Barrier.SingletonSlopes
import AhlbergHoffman.A2.PartC.Barrier.RegularAssembly
import AhlbergHoffman.A2.PartC.Barrier.RegularCutoffs
import AhlbergHoffman.A2.PartC.Barrier.SparseSlopes
import AhlbergHoffman.R418.Sector.Bigeodesic
import AhlbergHoffman.A2.PartA.Obligations.Compare
import AhlbergHoffman.A2.PartA.Obligations.Families
import AhlbergHoffman.A2.PartA.Obligations.TheoremA
import AhlbergHoffman.A2.PartB.Obligations.GapSet
import AhlbergHoffman.A2.PartC.Obligations.RootedGap
import AhlbergHoffman.A2.PartC.Obligations.Compactness

/-!
# The midpoint estimates: the probability that a geodesic passes through the origin

The proof is organized as follows: outer barriers, sparse and active corners (`Core/Corners.lean`),
the exterior-exclusion lemma, inner barriers and six sectors, the minor-gap lemma, the case analysis of
the sequence form and the expectation bound, and the uniform form.

Notation: for a sequence `u_k` with `u_k/|u_k| → u_*`, the boundary point is `p_u = u_*/μ(u_*)`; `I_p` is
`supportSet μ p`; `I_{p_u} ∩ (−I_{p_v}) = ∅` is `∀ r ∈ I_{p_u}, −r ∉ I_{p_v}`. The barrier rays, the six
sectors and the minor-gap arcs are constructions inside the proofs of the regular-endpoint, corner-wedge,
intersecting-arcs and remaining-case estimates.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartC

/-- **Regular endpoint** (exterior exclusion, first case): under A2, if
`v_k/|v_k| → w` and `w/μ(w)` is a differentiability point or a sparse corner, then
`P(0 ∈ Geo(u_k, v_k)) → 0`. The proof uses the outer barriers and prefix squeezing. -/
theorem tendsto_midpoint_of_regular_endpoint (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (u v : ℕ → ℤ × ℤ)
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|)) atTop atTop)
    {w : Plane} (hw : ‖w‖ = 1) (hv : Tendsto (fun k => unitDir (v k)) atTop (𝓝 w))
    (hreg : IsDiffPoint μ ((μ.1 w)⁻¹ • w) ∨ IsSparseCorner P μ ((μ.1 w)⁻¹ • w)) :
    Tendsto (fun k => P {ω | 0 ∈ geoSet ω (u k) (v k)}) atTop (𝓝 0) :=
  tendsto_midpoint_of_regular_endpoint_proof P hP μ hμ u v huv hw hv hreg
    AhlbergHoffman.A2.PartA.coalescing_family_busemann
    AhlbergHoffman.A2.PartA.ae_finite_ancestors
    AhlbergHoffman.A2.PartA.ae_dir_subset_contactArc
    AhlbergHoffman.A2.PartA.isSupporting_of_isCanonicalFamily
    AhlbergHoffman.A2.PartA.ae_eq_of_isCanonicalFamily
    AhlbergHoffman.A2.PartA.ae_endsCCW_iff_slopeCCW
    AhlbergHoffman.A2.PartA.extremePoints_supportSet_subset_slopeSet
    AhlbergHoffman.A2.PartA.exists_corner_of_isGap
    AhlbergHoffman.A2.PartA.ae_tendsto_of_monotone
    AhlbergHoffman.A2.PartA.isCompact_slopeSet
    AhlbergHoffman.A2.PartA.exists_mem_slopeSet_planeRot

/-- **Corner wedge** (exterior exclusion, second case): under A2, if `v_k/|v_k| → w` and
`p = w/μ(w)` is an active corner with `I_p = [r⁻, r⁺]` (`r⁻` the clockwise endpoint), then
`P(0 ∈ Geo(u_k, v_k), v_k ∉ W_0(G_{r⁻}(0), G_{r⁺}(0))) → 0`, the wedge taken with exterior reference
`G_{−r⁻}(0)`. The wedge is defined on its domain (`Core/Wedge.lean`: metric event, three rays
from `0`, `G_{−r⁻}(0)` strictly outside `[G_{r⁻}(0), G_{r⁺}(0)]`, almost sure by the comparison of the
order of ends with the order of slopes); "`v_k ∉ W_0`" is the complement of "`W_0` is defined and contains `v_k`". -/
theorem tendsto_midpoint_outside_corner_wedge (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (u v : ℕ → ℤ × ℤ)
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|)) atTop atTop)
    {w : Plane} (hw : ‖w‖ = 1) (hv : Tendsto (fun k => unitDir (v k)) atTop (𝓝 w))
    (hact : IsActiveCorner P μ ((μ.1 w)⁻¹ • w)) {rm rp : Plane →L[ℝ] ℝ}
    (hrm : rm ∈ (supportSet μ ((μ.1 w)⁻¹ • w)).extremePoints ℝ)
    (hrp : rp ∈ (supportSet μ ((μ.1 w)⁻¹ • w)).extremePoints ℝ) (hne : rm ≠ rp)
    (horient : ∀ r ∈ supportInterior μ ((μ.1 w)⁻¹ • w), SlopeCCW rm r rp)
    {Gm Gp Gn : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm rm)
    (hGp : IsCanonicalFamily P Gp rp) (hGn : IsCanonicalFamily P Gn (-rm)) :
    Tendsto (fun k => P {ω | 0 ∈ geoSet ω (u k) (v k) ∧
      ¬ ∃ (hω : IsMetricConfig ω) (hm : Gm ω 0 ∈ rays ω 0) (hp : Gp ω 0 ∈ rays ω 0)
        (hn : Gn ω 0 ∈ rays ω 0) (hext : EndsCCW (Gp ω 0) (Gn ω 0) (Gm ω 0)),
        v k ∈ wedge (Gm ω 0) (Gp ω 0) (Gn ω 0) hω hm hp hn (Or.inr hext)}) atTop (𝓝 0) :=
  tendsto_midpoint_outside_corner_wedge_proof P hP μ hμ u v huv hw hv hact hrm hrp hne horient hGm hGp hGn
    AhlbergHoffman.A2.PartA.ae_dir_subset_contactArc
    AhlbergHoffman.A2.PartA.isSupporting_of_isCanonicalFamily
    AhlbergHoffman.A2.PartA.ae_eq_of_isCanonicalFamily
    AhlbergHoffman.A2.PartA.ae_endsCCW_iff_slopeCCW
    AhlbergHoffman.A2.PartA.exists_corner_of_isGap
    AhlbergHoffman.A2.PartA.ae_tendsto_of_monotone
    AhlbergHoffman.A2.PartA.isCompact_slopeSet
    AhlbergHoffman.A2.PartA.exists_mem_slopeSet_planeRot
    AhlbergHoffman.A2.PartB.ae_gap_empty_or_infinite

/-- **Bounded displacement**: under A2, for a fixed displacement `h` and
`‖u_k‖_∞ → ∞`, `P(0 ∈ Geo(u_k, u_k + h)) → 0` (`T(0, u_k) ≤ T(u_k, u_k + h)` is tight while
`T(0, u_k) → ∞`). -/
theorem tendsto_midpoint_of_const_displacement (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (h : ℤ × ℤ) (u : ℕ → ℤ × ℤ)
    (hu : Tendsto (fun k => max |(u k).1| |(u k).2|) atTop atTop) :
    Tendsto (fun k => P {ω | 0 ∈ geoSet ω (u k) (u k + h)}) atTop (𝓝 0) :=
  tendsto_midpoint_of_const_displacement_aux P hP h u hu

/-- **Disjoint contact arcs**: under A2, if `u_k/|u_k| → u_*`, `v_k/|v_k| → v_*`, both
boundary points are active corners and `I_{p_u} ∩ (−I_{p_v}) = ∅`, then `P(0 ∈ Geo(u_k, v_k)) → 0`. -/
theorem tendsto_midpoint_case_disjoint (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (u v : ℕ → ℤ × ℤ)
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|)) atTop atTop)
    {us vs : Plane} (hus : ‖us‖ = 1) (hvs : ‖vs‖ = 1)
    (hu : Tendsto (fun k => unitDir (u k)) atTop (𝓝 us))
    (hv : Tendsto (fun k => unitDir (v k)) atTop (𝓝 vs))
    (hau : IsActiveCorner P μ ((μ.1 us)⁻¹ • us)) (hav : IsActiveCorner P μ ((μ.1 vs)⁻¹ • vs))
    (hdisj : ∀ r ∈ supportSet μ ((μ.1 us)⁻¹ • us), -r ∉ supportSet μ ((μ.1 vs)⁻¹ • vs)) :
    Tendsto (fun k => P {ω | 0 ∈ geoSet ω (u k) (v k)}) atTop (𝓝 0) :=
  tendsto_midpoint_case_disjoint_proof P hP μ hμ u v huv hus hvs hu hv hau hav hdisj
    AhlbergHoffman.A2.PartA.ae_eq_of_isCanonicalFamily
    AhlbergHoffman.A2.PartA.ae_endsCCW_iff_slopeCCW
    AhlbergHoffman.A2.PartA.extremePoints_supportSet_subset_slopeSet
    AhlbergHoffman.A2.PartA.exists_mem_slopeSet_planeRot
    AhlbergHoffman.A2.PartC.tendsto_midpoint_outside_corner_wedge

/-- **Intersecting contact arcs, comparable lengths**: under A2, if `u_k/|u_k| → u_*`,
`v_k/|v_k| → v_*` with `u_* ≠ −v_*`, `|u_k|/(|u_k| + |v_k|) → λ ∈ (0, 1)`, both boundary points are active
corners and `I_{p_u} ∩ (−I_{p_v}) ≠ ∅`, then `P(0 ∈ Geo(u_k, v_k)) → 0`. -/
theorem tendsto_midpoint_case_shared_face (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (u v : ℕ → ℤ × ℤ)
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|)) atTop atTop)
    {us vs : Plane} (hus : ‖us‖ = 1) (hvs : ‖vs‖ = 1)
    (hu : Tendsto (fun k => unitDir (u k)) atTop (𝓝 us))
    (hv : Tendsto (fun k => unitDir (v k)) atTop (𝓝 vs)) (hne : us ≠ -vs) {lam : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hlim : Tendsto (fun k => ‖toPlane (u k)‖ / (‖toPlane (u k)‖ + ‖toPlane (v k)‖)) atTop (𝓝 lam))
    (hau : IsActiveCorner P μ ((μ.1 us)⁻¹ • us)) (hav : IsActiveCorner P μ ((μ.1 vs)⁻¹ • vs))
    (hshared : ∃ r ∈ supportSet μ ((μ.1 us)⁻¹ • us), -r ∈ supportSet μ ((μ.1 vs)⁻¹ • vs)) :
    Tendsto (fun k => P {ω | 0 ∈ geoSet ω (u k) (v k)}) atTop (𝓝 0) := by
  classical
  have hμu : 0 < μ.1 us := Convex.pos_of_ne_zero μ.2 (by
    intro h
    simp only [h, norm_zero, zero_ne_one] at hus)
  have hμv : 0 < μ.1 vs := Convex.pos_of_ne_zero μ.2 (by
    intro h
    simp only [h, norm_zero, zero_ne_one] at hvs)
  have hnormalize (w : Plane) (hw : ‖w‖ = 1) (hμw : 0 < μ.1 w) :
      ‖(μ.1 w)⁻¹ • w‖⁻¹ • ((μ.1 w)⁻¹ • w) = w := by
    rw [normalize_pos_smul (inv_pos.mpr hμw), hw, inv_one, one_smul]
  obtain ⟨Ku, _, hKum, _, hKuPair⟩ := Barrier.exists_directed_rays_of_active P hP μ hμ
    (PartA.ae_dir_subset_contactArc P hP μ hμ) (PartA.ae_endsCCW_iff_slopeCCW P hP)
    (PartA.extremePoints_supportSet_subset_slopeSet P hP μ hμ)
    (PartB.ae_gap_empty_or_infinite P hP) hau
  obtain ⟨Kv, _, hKvm, _, hKvPair⟩ := Barrier.exists_directed_rays_of_active P hP μ hμ
    (PartA.ae_dir_subset_contactArc P hP μ hμ) (PartA.ae_endsCCW_iff_slopeCCW P hP)
    (PartA.extremePoints_supportSet_subset_slopeSet P hP μ hμ)
    (PartB.ae_gap_empty_or_infinite P hP) hav
  have hKu : ∀ᵐ ω ∂P, Ku ω ∈ rays ω 0 ∧ dir (Ku ω) = {us} := by
    filter_upwards [hKuPair] with ω hg
    exact ⟨hg.1, by simpa only [hnormalize us hus hμu] using hg.2.2.1⟩
  have hKv : ∀ᵐ ω ∂P, Kv ω ∈ rays ω 0 ∧ dir (Kv ω) = {vs} := by
    filter_upwards [hKvPair] with ω hg
    exact ⟨hg.1, by simpa only [hnormalize vs hvs hμv] using hg.2.2.1⟩
  obtain ⟨Knu, hKnum, hKnu⟩ := Barrier.exists_negated_directed_ray P hP Ku hKum hKu
  obtain ⟨Knv, hKnvm, hKnv⟩ := Barrier.exists_negated_directed_ray P hP Kv hKvm hKv
  obtain ⟨r0, hru, hrv⟩ := hshared
  have huContact : us ∈ contactArc μ r0 :=
    (Barrier.mem_contactArc_iff_mem_supportSet hru.1 hus).mpr hru
  have hvContact : vs ∈ contactArc μ (-r0) :=
    (Barrier.mem_contactArc_iff_mem_supportSet hrv.1 hvs).mpr hrv
  have hnuContact : -us ∈ contactArc μ (-r0) := R418.Allrays.mem_contactArc_neg huContact
  obtain ⟨ξ, hξ, hξpos⟩ := exists_primitive_pos_on_contactArc μ (-r0)
    (PartA.exists_axialDiagonal_pos_on_contactArc μ (isShapeNorm_planeRot' hP.symmetric.1 hμ) hrv.1)
  have hd := shared_face_displacement_ne_zero hus hvs hlam ⟨r0, hru, hrv⟩
  have hlimits := tendsto_displacement_direction_and_norm u v huv hu hv hlim hd
  have hneDirections : -us ≠ vs := by
    intro heq
    exact hne (neg_eq_iff_eq_neg.mp heq)
  have hposU := supporting_value_pos_of_mem_contactArc hnuContact
  have hposV := supporting_value_pos_of_mem_contactArc hvContact
  rcases argCCW_or_swap_of_positive_support hnuContact.1 hvContact.1 hposU hposV hneDirections with
    horder | horder
  · have heq : lam • (-us) + (1 - lam) • vs = (1 - lam) • vs - lam • us := by
      simp only [smul_neg, sub_eq_add_neg, add_comm]
    have hbetween := argCCW_normalized_positive_combination hnuContact.1 hvContact.1
      hposU hposV horder hlam.1 (sub_pos.mpr hlam.2)
    rw [heq] at hbetween
    apply tendsto_midpoint_of_oriented_directed_rays P hP μ hrv.1 hξ hξpos Knu Kv Ku Knv
      (fun k => ⟨hKnum k, hKvm k, hKum k, hKnvm k⟩) hnuContact hvContact
      horder hbetween ?_ u v huv hlimits.2 hlimits.1
    filter_upwards [hKnu, hKv, hKu, hKnv] with ω hnu hv hu hnv
    exact ⟨hnu.1, hv.1, hu.1, hnv.1, hnu.2, hv.2,
      by simpa only [neg_neg] using hu.2, hnv.2⟩
  · have heq : (1 - lam) • vs + lam • (-us) = (1 - lam) • vs - lam • us := by
      simp only [smul_neg, sub_eq_add_neg]
    have hbetween := argCCW_normalized_positive_combination hvContact.1 hnuContact.1
      hposV hposU horder (sub_pos.mpr hlam.2) hlam.1
    rw [heq] at hbetween
    apply tendsto_midpoint_of_oriented_directed_rays P hP μ hrv.1 hξ hξpos Kv Knu Knv Ku
      (fun k => ⟨hKvm k, hKnum k, hKnvm k, hKum k⟩) hvContact hnuContact
      horder hbetween ?_ u v huv hlimits.2 hlimits.1
    filter_upwards [hKv, hKnu, hKnv, hKu] with ω hv hnu hnv hu
    exact ⟨hv.1, hnu.1, hnv.1, hu.1, hv.2, hnu.2, hnv.2,
      by simpa only [neg_neg] using hu.2⟩

/-- **The remaining corner cases**: under A2, if both boundary points are active corners and either
`u_* = −v_*`, or `u_* ≠ −v_*`, `I_{p_u} ∩ (−I_{p_v}) ≠ ∅` and `|u_k|/|v_k| → 0`, then
`P(0 ∈ Geo(u_k, v_k)) → 0`. The proof uses the inner barriers, six sectors, the minor-gap lemma,
the parameter chain, the merger count and the bracket estimate for shifted wedges for the nine
main-cone pairs. -/
theorem tendsto_midpoint_case_remaining (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (u v : ℕ → ℤ × ℤ)
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|)) atTop atTop)
    {us vs : Plane} (hus : ‖us‖ = 1) (hvs : ‖vs‖ = 1)
    (hu : Tendsto (fun k => unitDir (u k)) atTop (𝓝 us))
    (hv : Tendsto (fun k => unitDir (v k)) atTop (𝓝 vs))
    (hau : IsActiveCorner P μ ((μ.1 us)⁻¹ • us)) (hav : IsActiveCorner P μ ((μ.1 vs)⁻¹ • vs))
    (hcase : us = -vs ∨
      (us ≠ -vs ∧ (∃ r ∈ supportSet μ ((μ.1 us)⁻¹ • us), -r ∈ supportSet μ ((μ.1 vs)⁻¹ • vs)) ∧
        Tendsto (fun k => ‖toPlane (u k)‖ / ‖toPlane (v k)‖) atTop (𝓝 0))) :
    Tendsto (fun k => P {ω | 0 ∈ geoSet ω (u k) (v k)}) atTop (𝓝 0) :=
  tendsto_midpoint_case_remaining_proof P hP μ hμ u v huv hus hvs hu hv hau hav hcase
    AhlbergHoffman.A2.PartA.ae_dir_subset_contactArc
    AhlbergHoffman.A2.PartA.isSupporting_of_isCanonicalFamily
    AhlbergHoffman.A2.PartA.ae_eq_of_isCanonicalFamily
    AhlbergHoffman.A2.PartA.ae_endsCCW_iff_slopeCCW
    AhlbergHoffman.A2.PartA.exists_corner_of_isGap
    AhlbergHoffman.A2.PartA.ae_tendsto_of_monotone
    AhlbergHoffman.A2.PartA.isCompact_slopeSet
    AhlbergHoffman.A2.PartA.exists_mem_slopeSet_planeRot
    AhlbergHoffman.A2.PartB.ae_gap_empty_or_infinite
    AhlbergHoffman.A2.PartA.extremePoints_supportSet_subset_slopeSet
    tendsto_midpoint_outside_corner_wedge

/-- **Sequence form of the midpoint estimate**: under A2, for all
deterministic sequences with `min(‖u_k‖_∞, ‖v_k‖_∞) → ∞`, `P(0 ∈ Geo(u_k, v_k)) → 0` (a case analysis
using the estimates for a regular endpoint, bounded displacement, disjoint and intersecting contact arcs, and the
remaining corner cases). -/
theorem tendsto_midpoint_seq (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    ∀ u v : ℕ → ℤ × ℤ,
      Tendsto (fun k => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|)) atTop atTop →
      Tendsto (fun k => P {ω | ∃ p : grid.Walk (u k) (v k), IsGeodesic ω p ∧
        (0 : ℤ × ℤ) ∈ p.support}) atTop (𝓝 0) :=
  tendsto_midpoint_seq_proof P hP
    AhlbergHoffman.A2.PartC.tendsto_midpoint_of_regular_endpoint
    AhlbergHoffman.A2.PartC.tendsto_midpoint_case_disjoint
    AhlbergHoffman.A2.PartC.tendsto_midpoint_case_shared_face
    AhlbergHoffman.A2.PartC.tendsto_midpoint_case_remaining

/-- **Uniform form of the midpoint estimate**: under A2,
`sup_{min(‖u‖_∞, ‖v‖_∞) ≥ R} P(0 ∈ Geo(u, v)) → 0` as `R → ∞`. -/
theorem tendsto_midpoint_uniform (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    Tendsto (fun R : ℕ => ⨆ (u : ℤ × ℤ) (v : ℤ × ℤ)
        (_ : (R : ℤ) ≤ min (max |u.1| |u.2|) (max |v.1| |v.2|)),
        P {ω | ∃ p : grid.Walk u v, IsGeodesic ω p ∧ (0 : ℤ × ℤ) ∈ p.support}) atTop (𝓝 0) := by
  classical
  let f : ℕ → ℝ≥0∞ := fun R => ⨆ (u : ℤ × ℤ) (v : ℤ × ℤ)
      (_ : (R : ℤ) ≤ min (max |u.1| |u.2|) (max |v.1| |v.2|)),
      P {ω | ∃ p : grid.Walk u v, IsGeodesic ω p ∧ (0 : ℤ × ℤ) ∈ p.support}
  have hf : Antitone f := by
    intro R S hRS
    dsimp [f]
    refine iSup_le fun u => iSup_le fun v => iSup_le fun hS => ?_
    have hcast : (R : ℤ) ≤ (S : ℤ) := by exact_mod_cast hRS
    have hR : (R : ℤ) ≤ min (max |u.1| |u.2|) (max |v.1| |v.2|) := hcast.trans hS
    exact le_iSup_of_le u <| le_iSup_of_le v <| le_iSup_of_le hR le_rfl
  change Tendsto f atTop (𝓝 0)
  rw [ENNReal.tendsto_atTop_zero_iff_le_of_antitone hf]
  intro ε hε
  by_contra hno
  have hlarge : ∀ R : ℕ, ε < f R := by
    intro R
    exact lt_of_not_ge (fun hle => hno ⟨R, hle⟩)
  have hchoose : ∀ R : ℕ, ∃ u v : ℤ × ℤ,
      ∃ h : (R : ℤ) ≤ min (max |u.1| |u.2|) (max |v.1| |v.2|),
        ε < P {ω | ∃ p : grid.Walk u v, IsGeodesic ω p ∧ (0 : ℤ × ℤ) ∈ p.support} := by
    intro R
    rcases lt_iSup_iff.mp (hlarge R) with ⟨u, hu⟩
    rcases lt_iSup_iff.mp hu with ⟨v, hv⟩
    rcases lt_iSup_iff.mp hv with ⟨hR, hprob⟩
    exact ⟨u, v, hR, hprob⟩
  choose u v hR hprob using hchoose
  have hmin : Tendsto
      (fun k : ℕ => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|)) atTop atTop := by
    apply tendsto_atTop_mono (fun k => hR k)
    exact tendsto_natCast_atTop_atTop
  have hseq := tendsto_midpoint_seq P hP u v hmin
  have hsmall : ∀ᶠ k : ℕ in atTop,
      P {ω | ∃ p : grid.Walk (u k) (v k), IsGeodesic ω p ∧ (0 : ℤ × ℤ) ∈ p.support} ≤ ε :=
    ENNReal.tendsto_nhds_zero.mp hseq ε hε
  obtain ⟨k, hk⟩ := (eventually_atTop.1 hsmall)
  exact (not_lt_of_ge (hk k le_rfl)) (hprob k)

end AhlbergHoffman.A2.PartC
