/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL3.Sites
public import AhlbergHoffman.A2.PartA.CompareAuxCone
public import AhlbergHoffman.A2.PartA.CyclicOrderAux
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics
public import AhlbergHoffman.R418.Rayb.Supporting
public import AhlbergHoffman.R418.Deductions.Basic
public import AhlbergHoffman.R418.Cshape.Main

/-!
# Almost surely some boundary index is good

A canonical ray escapes to infinity in the normal direction; its last visit to the level line of the sites is a
site `p_j` and the tail from it is `G(p_j)` (by compatibility of the canonical family), which lies in the half-plane.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartD

open AhlbergHoffman.A2 AhlbergHoffman.A2.PartA

/-- Forward escape of the canonical rays in the normal direction. -/
theorem dl3_ae_escape (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : IsCanonicalFamily P G r)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {n : ℤ × ℤ}
    (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Tendsto (fun k => dl3Level n (G ω x k)) atTop atTop := by
  have hmetric : ∀ᵐ ω ∂P, IsMetricConfig ω := AhlbergHoffman.A2.ae_isMetricConfig P hP
  have hshapeDir := R418.rayb_supporting_direction_ae P μ hμ
  filter_upwards [hmetric, hshapeDir, ae_busemannLinearTo_all_roots hG, hG.1.2.1] with
    ω hω hdir hlin hray x
  obtain ⟨hsupp, hdirs⟩ := hdir hω.1 (G ω x) r (hray x).2 (hlin x)
  have hDirected : R418.IsDirectedIn (contactArc μ r) (G ω x) :=
    R418.Deductions.isDirectedIn_of_dir_subset
      (R418.Deductions.tendsto_cofinite_of_isRay hω.1 (hray x).2) hdirs
  have ht := tendsto_linear_atTop_of_directed (Convex.isCompact_contactArc r)
    (Convex.IsSupporting.contactArc_nonempty hsupp) hDirected
    (R418.linearOfPair (n.1 : ℝ) (n.2 : ℝ)) (fun u hu => by
      simpa only [R418.linearOfPair_apply] using hpos u hu)
  apply (tendsto_intCast_atTop_iff (R := ℝ)).mp
  simpa only [R418.linearOfPair_toPlane, Int.cast_add, Int.cast_mul, dl3Level] using ht

/-- Almost surely some boundary index is good. -/
theorem dl3_ae_exists_good (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : IsCanonicalFamily P G r)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n)
    (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1) (t : ℤ × ℤ) :
    ∀ᵐ ω ∂P, ∃ j : ℤ, ∀ k, G ω (bdrySite n t j) k ∈ fwdHalfPlane n t := by
  have hmetric : ∀ᵐ ω ∂P, IsMetricConfig ω := AhlbergHoffman.A2.ae_isMetricConfig P hP
  filter_upwards [hmetric, dl3_ae_escape P hP hG hμ hpos, hG.1.2.1, hG.1.2.2.2, hG.2] with
    ω hω hesc hray hcoal hlin0
  obtain ⟨B, hB, -⟩ := hlin0
  have hA06 := (coalescing_family_busemann hω hray hcoal hB).2.1
  set s := dl3Level n (bdrySite n t 0) with hs
  have hsge := dl3_level_bdrySite_ge n t hn 0
  set g := G ω (bdrySite n t 0) with hg
  have hg0 : g 0 = bdrySite n t 0 := (hray _).1
  obtain ⟨K, hK⟩ := ((hesc (bdrySite n t 0)).eventually (eventually_gt_atTop s)).exists_forall_of_atTop
  -- last index with level ≤ s
  have hex : ∃ k, dl3Level n (g k) ≤ s ∧ ∀ m, k < m → s < dl3Level n (g m) := by
    classical
    have hne : ∃ k, dl3Level n (g k) ≤ s := ⟨0, by rw [hg0]⟩
    have hbdd : ∀ k, dl3Level n (g k) ≤ s → k < K := by
      intro k hk; by_contra h; push Not at h
      exact absurd (hK k h) (not_lt.2 hk)
    refine ⟨Nat.findGreatest (fun k => dl3Level n (g k) ≤ s) K, ?_, ?_⟩
    · obtain ⟨k, hk⟩ := hne
      exact Nat.findGreatest_spec (P := fun k => dl3Level n (g k) ≤ s) (hbdd k hk).le hk
    · intro m hm
      by_contra hmle
      push Not at hmle
      have hmK : m ≤ K := by
        by_contra h; push Not at h; exact absurd (hK m h.le) (not_lt.2 hmle)
      exact Nat.findGreatest_is_greatest hm hmK hmle |>.elim
  obtain ⟨k0, hk0, hk0'⟩ := hex
  have hadj := (hray (bdrySite n t 0)).2.1
  have hstep := dl3_level_adj_le n hn (show grid.Adj (g k0) (g (k0 + 1)) from hadj k0)
  have hnext := hk0' (k0 + 1) (Nat.lt_succ_self _)
  have hlev : dl3Level n (g k0) = s := by omega
  obtain ⟨j, hj⟩ := dl3_exists_bdrySite n t hn (g k0) (by rw [hlev])
  refine ⟨j, fun k => ?_⟩
  have htail : G ω (bdrySite n t j) = fun i => g (k0 + i) := by
    rw [hj]; funext i; exact hA06 (bdrySite n t 0) k0 i
  rw [htail]
  show g (k0 + k) ∈ fwdHalfPlane n t
  rw [dl3_mem_fwdHalfPlane_iff]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.add_zero, hlev]; exact hsge
  · have := hk0' (k0 + k) (by omega)
    omega

end AhlbergHoffman.A2.PartD
