/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.Grid
public import AhlbergHoffman.Infra.RayGlue
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess

/-!
# Uniform exact avoidance ((9.3) with `M = 0`): geometry

Source: Part I, Sections 9 and 10.

Pathwise and filter facts used to pass from zero excess through `0` to a geodesic through `0`, and from a
convergent subsequence of directions to the filter of terminals tending to a contact set:

* `exists_isGeodesic_zero_mem_support`: if every pair of sites has a geodesic walk and the excess of passage
  through `0` from `b` to `z` is nonpositive, then some geodesic walk from `b` to `z` visits `0` (the concatenation of
  a geodesic from `b` to `0` and one from `0` to `z`);
* `exists_subseq_tendsto_unitDir`: a sequence of nonzero lattice points has a subsequence whose normalized points
  converge to a unit vector;
* `tendsto_toContact_of_tendsto_unitDir`: an escaping sequence whose normalized points converge to a point of `K`
  tends to `K` in the sense of `toContact`.
-/

@[expose] public section

open Filter Set Topology

namespace AhlbergHoffman.Ordinary.UniformAvoidanceAux

/-- The normalized point of a nonzero lattice point is a unit vector. -/
theorem norm_unitDir_eq_one {z : ℤ × ℤ} (hz : z ≠ 0) : ‖unitDir z‖ = 1 := by
  have h := norm_ne_zero_iff.2 (Shape.toPlane_ne_zero hz)
  rw [unitDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]

/-- Zero excess through `0` gives a geodesic walk through `0`: the concatenation of geodesic walks from `b` to `0`
and from `0` to `z` costs `T(b, 0) + T(0, z) ≤ T(b, z)`. -/
theorem exists_isGeodesic_zero_mem_support {ω : Config}
    (hex : ∀ u v : ℤ × ℤ, ∃ p : grid.Walk u v, IsGeodesic ω p) {b z : ℤ × ℤ}
    (h : passExcess ω 0 b z ≤ 0) :
    ∃ p : grid.Walk b z, IsGeodesic ω p ∧ (0 : ℤ × ℤ) ∈ p.support := by
  obtain ⟨p₁, hp₁⟩ := hex b 0
  obtain ⟨p₂, hp₂⟩ := hex 0 z
  refine ⟨p₁.append p₂, ?_, ?_⟩
  · have hle : passageTime ω b z ≤ walkCost ω (p₁.append p₂) := ciInf_le (OrderBot.bddBelow _) _
    have hge : (walkCost ω (p₁.append p₂) : ℝ) ≤ passageTime ω b z := by
      rw [Glue.walkCost_append, NNReal.coe_add, hp₁, hp₂]
      unfold passExcess at h
      linarith
    exact le_antisymm (by exact_mod_cast hge) hle
  · exact (SimpleGraph.Walk.mem_support_append_iff p₁ p₂).2 (Or.inl p₁.end_mem_support)

/-- A sequence of nonzero lattice points has a subsequence whose normalized points converge to a unit vector. -/
theorem exists_subseq_tendsto_unitDir {z : ℕ → ℤ × ℤ} (hz : ∀ k, z k ≠ 0) :
    ∃ (u : Plane) (φ : ℕ → ℕ), ‖u‖ = 1 ∧ StrictMono φ ∧
      Tendsto (fun k => unitDir (z (φ k))) atTop (𝓝 u) := by
  have hmem : ∀ k, unitDir (z k) ∈ Metric.sphere (0 : Plane) 1 := fun k => by
    rw [mem_sphere_zero_iff_norm]
    exact norm_unitDir_eq_one (hz k)
  obtain ⟨u, hu, φ, hφ, hlim⟩ := (isCompact_sphere (0 : Plane) 1).tendsto_subseq hmem
  exact ⟨u, φ, mem_sphere_zero_iff_norm.1 hu, hφ, hlim⟩

/-- An escaping sequence whose normalized points converge to a point `u` of `K` tends to `K`. -/
theorem tendsto_toContact_of_tendsto_unitDir {K : Set Plane} {u : Plane} (hu : u ∈ K) {z : ℕ → ℤ × ℤ}
    (hesc : Tendsto (fun k => ‖toPlane (z k)‖) atTop atTop)
    (hdir : Tendsto (fun k => unitDir (z k)) atTop (𝓝 u)) : Tendsto z atTop (toContact K) := by
  have hcof : Tendsto z atTop cofinite := by
    refine le_cofinite_iff_compl_singleton_mem.2 fun x => ?_
    rw [mem_map]
    filter_upwards [hesc.eventually_gt_atTop ‖toPlane x‖] with n hn
    rintro (h : z n = x)
    rw [h] at hn
    exact lt_irrefl _ hn
  exact tendsto_inf.2 ⟨hcof, tendsto_comap_iff.2 (hdir.mono_right (nhds_le_nhdsSet hu))⟩

end AhlbergHoffman.Ordinary.UniformAvoidanceAux
