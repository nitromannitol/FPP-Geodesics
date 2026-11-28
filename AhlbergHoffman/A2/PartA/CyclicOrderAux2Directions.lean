/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.DirAux
public import AhlbergHoffman.Infra.Planar.Lattice
import all AhlbergHoffman.A2.PartA.DirAux

/-!
# Compact connected direction sets of proper simple lattice rays
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartA

theorem dir_nonempty_isCompact_isConnected_of_planar_ray {g : ℕ → ℤ × ℤ}
    (hg : Planar.IsRay Planar.squareLattice g) :
    (dir g).Nonempty ∧ IsCompact (dir g) ∧ IsConnected (dir g) := by
  have hesc := hg.tendsto_cofinite
  let f : ℕ → Plane := fun k => unitDir (g k)
  have hunit : ∀ᶠ k in atTop, f k ∈ Metric.sphere (0 : Plane) 1 := by
    filter_upwards [hesc.eventually (eventually_cofinite_ne 0)] with k hk
    exact mem_sphere_zero_iff_norm.mpr (R418.Sector.norm_unitDir hk)
  have hclsub : {u : Plane | MapClusterPt u atTop f} ⊆ Metric.sphere (0 : Plane) 1 :=
    fun u hu => Metric.isClosed_sphere.mem_of_mapClusterPt hu hunit
  have hdir : dir g = {u : Plane | MapClusterPt u atTop f} := by
    ext u
    exact ⟨And.right, fun hu => ⟨mem_sphere_zero_iff_norm.mp (hclsub hu), hu⟩⟩
  have hclosed : IsClosed {u : Plane | MapClusterPt u atTop f} := by
    simpa only [MapClusterPt] using (isClosed_setOfPred_clusterPt (f := map f atTop))
  have hcompact := (isCompact_sphere (0 : Plane) 1).of_isClosed_subset hclosed hclsub
  have hnorm : Tendsto (fun k => ‖toPlane (g k)‖) atTop atTop :=
    Shape.tendsto_norm_toPlane_cofinite.comp hesc
  have hnormNext := hnorm.comp (tendsto_add_atTop_nat 1)
  have hupper : Tendsto (fun k => 2 / ‖toPlane (g (k + 1))‖) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Pi.inv_apply, div_eq_mul_inv, mul_zero]
      using hnormNext.inv_tendsto_atTop.const_mul 2
  have hbound : ∀ᶠ k in atTop, dist (f k) (f (k + 1)) ≤ 2 / ‖toPlane (g (k + 1))‖ := by
    filter_upwards [(hesc.comp (tendsto_add_atTop_nat 1)).eventually (eventually_cofinite_ne 0)]
      with k hk
    have hk' : g (k + 1) ≠ 0 := by simpa only [Function.comp_apply] using hk
    have hstep : ‖toPlane (g k) - toPlane (g (k + 1))‖ = 1 := by
      obtain ⟨d, hd⟩ := Planar.adj_iff_exists_unitVec.mp (hg.adj k)
      have hdiff : g k - g (k + 1) = -Planar.unitVec d := by rw [hd]; abel
      rw [← R418.toPlane_sub, hdiff, R418.toPlane_neg, norm_neg]
      fin_cases d <;> simp [Planar.unitVec, toPlane, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h := R418.Trap.norm_unitDir_sub_le (a := toPlane (g k))
      (Shape.toPlane_ne_zero hk')
    rw [hstep, mul_one] at h
    simpa only [f, unitDir, dist_eq_norm] using h
  have hsmall : Tendsto (fun k => dist (f k) (f (k + 1))) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hbound hupper
  have hconn := clusterSet_isConnected (isCompact_sphere (0 : Plane) 1) hunit hsmall
  rw [hdir]
  exact ⟨hconn.1, hcompact, hconn⟩

end AhlbergHoffman.A2.PartA
