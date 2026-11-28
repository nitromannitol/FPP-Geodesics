/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.PartC.WedgeAux.Coalesce
public import AhlbergHoffman.A2.PartA.NonAlternationAux
public import AhlbergHoffman.Infra.Shape.Radial

/-! # Proof of the sector-avoidance statement from the shortcut statement -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartC

theorem sectorAvoid_norm_sub_le (u z : ℤ × ℤ) :
    ‖toPlane u‖ ≤ ‖toPlane (u - z)‖ + ‖toPlane z‖ := by
  have h : toPlane u = toPlane (u - z) + toPlane z := by
    ext i
    fin_cases i <;> simp [toPlane]
  calc ‖toPlane u‖ = ‖toPlane (u - z) + toPlane z‖ := by rw [← h]
    _ ≤ _ := norm_add_le _ _

theorem ae_sector_avoid_proof (P : Measure Config) [IsProbabilityMeasure P]
    {r s : Plane →L[ℝ] ℝ}
    {Gr Gs Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGr : IsCanonicalFamily P Gr r)
    (hGs : IsCanonicalFamily P Gs s) (hGm : IsCanonicalFamily P Gm (-r))
    (hC12 : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ (hω : IsMetricConfig ω) (hr : Gr ω x ∈ rays ω x)
      (hs : Gs ω x ∈ rays ω x)
      (hm : Gm ω x ∈ rays ω x) (hext : EndsCCW (Gs ω x) (Gm ω x) (Gr ω x)),
      ∃ (z : ℤ × ℤ) (R : ℝ), ∀ v ∈ wedge (Gr ω x) (Gs ω x) (Gm ω x) hω hr hs hm (Or.inr hext),
        R ≤ ‖toPlane (v - x)‖ → (passageTime ω z v : ℝ) < passageTime ω x v) :
    ∀ᵐ ω ∂P, ∃ (hω : IsMetricConfig ω) (hr : Gr ω 0 ∈ rays ω 0) (hs : Gs ω 0 ∈ rays ω 0)
      (hm : Gm ω 0 ∈ rays ω 0) (hext : EndsCCW (Gs ω 0) (Gm ω 0) (Gr ω 0)),
      ∀ K : Finset (ℤ × ℤ), ∃ R : ℝ,
        ∀ u ∈ wedge (Gr ω 0) (Gs ω 0) (Gm ω 0) hω hr hs hm (Or.inr hext),
          ∀ v ∈ wedge (Gr ω 0) (Gs ω 0) (Gm ω 0) hω hr hs hm (Or.inr hext),
            R ≤ ‖toPlane u‖ → R ≤ ‖toPlane v‖ → ∀ z ∈ K, z ∉ geoSet ω u v := by
  filter_upwards [hC12, hGr.1.2.2.2, hGs.1.2.2.2, hGm.1.2.2.2] with ω h12 hcr hcs hcm
  obtain ⟨hω, hr, hs, hm, hext, -⟩ := h12 0
  refine ⟨hω, hr, hs, hm, hext, fun K => ?_⟩
  have hz : ∀ z : ℤ × ℤ, ∃ (S : ℝ) (z' : ℤ × ℤ) (Rz : ℝ), ∀ v ∈ wedge (Gr ω 0) (Gs ω 0) (Gm ω 0)
      hω hr hs hm (Or.inr hext), S ≤ ‖toPlane v‖ → Rz ≤ ‖toPlane (v - z)‖ →
        (passageTime ω z' v : ℝ) < passageTime ω z v := by
    intro z
    obtain ⟨hωz, hrz, hsz, hmz, hextz, z', Rz, hRz⟩ := h12 z
    obtain ⟨S, hS⟩ := exists_radius_mem_wedge_iff_of_coalesce hω hr hs hm hrz hsz hmz hext hextz
      (hcr 0 z) (hcs 0 z)
    exact ⟨S, z', Rz, fun v hv hSv hRv => hRz v ((hS v hSv).1 hv) hRv⟩
  choose S zp Rz hSR using hz
  refine ⟨∑ z ∈ K, (|S z| + |Rz z| + ‖toPlane z‖ + 1), ?_⟩
  intro u hu v hv hRu hRv z hzK hzgeo
  have hterm : |S z| + |Rz z| + ‖toPlane z‖ + 1 ≤ ∑ z ∈ K, (|S z| + |Rz z| + ‖toPlane z‖ + 1) :=
    Finset.single_le_sum (f := fun z => |S z| + |Rz z| + ‖toPlane z‖ + 1)
      (fun z _ => by positivity) hzK
  have hSz := le_abs_self (S z)
  have hRzz := le_abs_self (Rz z)
  have hnz := norm_nonneg (toPlane z)
  have hu1 := hSR z u hu (by linarith [abs_nonneg (Rz z)])
    (by linarith [sectorAvoid_norm_sub_le u z, abs_nonneg (S z)])
  have hv1 := hSR z v hv (by linarith [abs_nonneg (Rz z)])
    (by linarith [sectorAvoid_norm_sub_le v z, abs_nonneg (S z)])
  obtain ⟨p, hp, hzp⟩ := mem_geoSet.mp hzgeo
  have hadd := PartA.passageTime_add_of_mem_support p hp hzp
  have htri : (passageTime ω u v : ℝ) ≤ passageTime ω u (zp z) + passageTime ω (zp z) v := by
    exact_mod_cast Shape.passageTime_triangle ω u (zp z) v
  have s1 : (passageTime ω u (zp z) : ℝ) = passageTime ω (zp z) u := by
    exact_mod_cast Shape.passageTime_symm ω u (zp z)
  have s2 : (passageTime ω z u : ℝ) = passageTime ω u z := by
    exact_mod_cast Shape.passageTime_symm ω z u
  linarith
