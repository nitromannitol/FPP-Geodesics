/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL5.RestrictedRay
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL5.PlanarDefs
public import AhlbergHoffman.A2.PartA.CompareAuxMain

/-!
# Rays of the canonical family in the half-plane (DEFL5)

Tails of geodesic rays inside `H` are `T_H`-rays; `T_H`-rays are injective; two `T_H`-rays meeting
infinitely often coalesce (uniqueness of finite `T_H`-geodesics); canonical rays go to `s = +∞`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartD

variable {ω : Config} {H : Set (ℤ × ℤ)}

/-- The tail of a geodesic ray lying in `H` is a `T_H`-ray. -/
theorem isRayIn_tail {g : ℕ → ℤ × ℤ} (hr : IsRay ω g) {N : ℕ} (hH : ∀ k, N ≤ k → g k ∈ H) :
    IsRayIn ω H (fun k => g (N + k)) := by
  obtain ⟨hg, hgeo⟩ := hr
  refine ⟨fun k => hg (N + k), fun k => hH _ (by omega), fun i m => ?_⟩
  have hgeo' := hgeo (N + i) m
  have hseg : ∀ w ∈ (raySegment g hg (N + i) m).support, w ∈ H := by
    intro w hw
    rw [Glue.support_raySegment] at hw
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hw
    exact hH _ (by omega)
  have hle := passageTimeIn_le_walkCost (ω := ω) _ hseg
  have hge := passageTime_le_passageTimeIn ω H (g (N + i)) (g (N + i + m))
  have hc : (walkCost ω (raySegment g hg (N + i) m) : ℝ≥0∞) =
      passageTimeIn ω H (g (N + i)) (g (N + i + m)) := by
    refine le_antisymm ?_ hle
    have : walkCost ω (raySegment g hg (N + i) m) = passageTime ω (g (N + i)) (g (N + i + m)) := hgeo'
    rw [this]
    exact hge
  have hsame : walkCost ω (raySegment (fun k => g (N + k)) (fun k => hg (N + k)) i m) =
      walkCost ω (raySegment g hg (N + i) m) := by
    have h1 := R418.Exist.walkCost_raySegment ω (fun k => g (N + k)) (fun k => hg (N + k)) i m
    have h2 := R418.Exist.walkCost_raySegment ω g hg (N + i) m
    have : (walkCost ω (raySegment (fun k => g (N + k)) (fun k => hg (N + k)) i m) : ℝ) =
        walkCost ω (raySegment g hg (N + i) m) := by
      rw [h1, h2]
      refine Finset.sum_congr rfl fun t _ => ?_
      let W : ℕ → ℝ := fun j => (ω ⟨s(g j, g (j + 1)), hg j⟩ : ℝ)
      show W (N + (i + t)) = W (N + i + t)
      rw [Nat.add_assoc]
    exact_mod_cast this
  show (walkCost ω (raySegment (fun k => g (N + k)) (fun k => hg (N + k)) i m) : ℝ≥0∞) =
    passageTimeIn ω H (g (N + i)) (g (N + (i + m)))
  rw [hsame, hc, Nat.add_assoc]

/-- `T_H`-rays are injective when all weights are positive. -/
theorem IsRayIn.injective (hpos : ∀ e : Edge, 0 < ω e) {f : ℕ → ℤ × ℤ} (h : IsRayIn ω H f) :
    Function.Injective f := by
  obtain ⟨hg, hH, hc⟩ := h
  intro a b hab
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hseg : ∀ w ∈ (raySegment f hg 0 b).support, w ∈ H := by
    intro w hw
    rw [Glue.support_raySegment] at hw
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hw
    exact hH _
  have hpath := isPath_of_walkCost_eq_passageTimeIn hpos hseg (hc 0 b)
  have hnd := hpath.support_nodup
  rw [Glue.support_raySegment, List.nodup_map_iff_inj_on (List.nodup_range)] at hnd
  exact hne (hnd a (by simp; omega) b (by simp) (by simpa using hab))

/-- Two `T_H`-rays with infinitely many common vertices coalesce. -/
theorem coalesce_of_infinite_common (hpos : ∀ e : Edge, 0 < ω e)
    (hne : ∀ (u v : ℤ × ℤ) (p q : grid.Walk u v), p.IsPath → q.IsPath → p ≠ q →
      walkCost ω p ≠ walkCost ω q)
    {f f' : ℕ → ℤ × ℤ} (hf : IsRayIn ω H f) (hf' : IsRayIn ω H f')
    (hinf : ∀ N : ℕ, ∃ i j, N ≤ i ∧ N ≤ j ∧ f i = f' j) : Coalesce f f' := by
  obtain ⟨i0, j0, -, -, h0⟩ := hinf 0
  refine ⟨i0, j0, fun m => ?_⟩
  obtain ⟨i, j, hi, hj, hij⟩ := hinf (i0 + j0 + m)
  have hi0 : i0 ≤ i := by omega
  have hj0 : j0 ≤ j := by omega
  obtain ⟨p, hpH, hpc, hpl, hpv⟩ := hf.exists_walk' i0 (i - i0) (u := f i0) (v := f i) rfl
    (by rw [Nat.add_sub_cancel' hi0])
  obtain ⟨p', hpH', hpc', hpl', hpv'⟩ := hf'.exists_walk' j0 (j - j0) (u := f i0) (v := f i)
    h0.symm (by rw [Nat.add_sub_cancel' hj0]; exact hij.symm)
  have hpp := eq_of_walkCost_eq_passageTimeIn hpos hne hpH hpH' hpc hpc'
  subst hpp
  have h1 := hpv m (by omega)
  have h2 := hpv' m (by omega)
  rw [h1] at h2
  exact h2

/-- Non-coalescing geodesic rays of two configurations agreeing on `H` have eventually disjoint tails
inside `H`. -/
theorem restricted_eventually_disjoint_of_not_coalesce {ω' : Config} (hag : ∀ e ∈ edgesIn H, ω e = ω' e)
    (hpos : ∀ e : Edge, 0 < ω e)
    (hne : ∀ (u v : ℤ × ℤ) (p q : grid.Walk u v), p.IsPath → q.IsPath → p ≠ q →
      walkCost ω p ≠ walkCost ω q)
    {g h : ℕ → ℤ × ℤ} (hg : IsRay ω g) (hh : IsRay ω' h) {Ng Nh : ℕ}
    (hgH : ∀ k, Ng ≤ k → g k ∈ H) (hhH : ∀ k, Nh ≤ k → h k ∈ H) (hnc : ¬ Coalesce g h) :
    ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j → g i ≠ h j := by
  by_contra hcon
  push Not at hcon
  have hg' := isRayIn_tail hg hgH
  have hh' := (isRayIn_tail hh hhH).of_agree (fun e he => (hag e he).symm)
  refine hnc ?_
  have hc := coalesce_of_infinite_common hpos hne hg' hh' (fun N => by
    obtain ⟨i, j, hi, hj, hij⟩ := hcon (N + Ng + Nh)
    exact ⟨i - Ng, j - Nh, by omega, by omega, by
      show g (Ng + (i - Ng)) = h (Nh + (j - Nh))
      rw [Nat.add_sub_cancel' (by omega), Nat.add_sub_cancel' (by omega)]; exact hij⟩)
  obtain ⟨a, b, hab⟩ := hc
  exact ⟨Ng + a, Nh + b, fun m => by
    have := hab m
    simpa [Nat.add_assoc] using this⟩

open AhlbergHoffman.A2.PartA R418 R418.Equal in
/-- Canonical rays go to `s = +∞` for a normal positive on the contact arc. -/
theorem ae_nCoord_tendsto_of_canonical (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : IsCanonicalFamily P G r) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {n : ℤ × ℤ}
    (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1) :
    ∀ᵐ ω ∂P, Tendsto (fun k => nCoord n (G ω 0 k)) atTop atTop := by
  obtain ⟨-, hrays, -, -⟩ := hG.1
  filter_upwards [R418.rayb_supporting_direction_ae P μ hμ, ae_isMetricConfig P hP, hrays,
    hG.2] with ω hdir hω hgeo hlin
  obtain ⟨hsupp, hdirs⟩ := hdir hω.1 (G ω 0) r (hgeo 0).2 hlin
  have hDirected : IsDirectedIn (contactArc μ r) (G ω 0) :=
    Deductions.isDirectedIn_of_dir_subset
      (Deductions.tendsto_cofinite_of_isRay hω.1 (hgeo 0).2) hdirs
  have ht := tendsto_linear_atTop_of_directed (Convex.isCompact_contactArc r)
    (Convex.IsSupporting.contactArc_nonempty hsupp) hDirected
    (linearOfPair (n.1 : ℝ) (n.2 : ℝ)) (fun u hu => by
      simpa only [linearOfPair_apply] using hpos u hu)
  apply (tendsto_intCast_atTop_iff (R := ℝ)).mp
  simpa only [linearOfPair_toPlane, Int.cast_add, Int.cast_mul, nCoord] using ht

end AhlbergHoffman.A2.PartD
