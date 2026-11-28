/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.ConeConfinement.ConfineGeometry

/-!
# Upper and lower cone containment

The boundary curves lie in the convex cone by
the height bound. The connected complement contains the exterior reference
tail, so it lies in the exterior component of the wedge.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace ConeConfinementAux

theorem boundary_mem_Qplus {C : Canon} {J : Chart} {ω : Config} {z w : Vertex} {H : ℝ}
    (hH : coneHeight C J ω z ≤ (H : EReal))
    (hw : w ∈ range (C.G J.ρl ω z) ∪ range (C.G J.ρr ω z)) : w ∈ Qplus z H := by
  have hd : ((sJ * |(w.1 : ℝ) - z.1| - ((w.2 : ℝ) - z.2) : ℝ) : EReal) ≤ H :=
    (iSup_le_iff.mp (iSup_le_iff.mp (max_le_iff.mp hH).1 w)) hw
  have h := EReal.coe_le_coe_iff.mp hd
  rw [mem_Qplus]
  linarith

theorem boundary_mem_Qminus {C : Canon} {J : Chart} {ω : Config} {z w : Vertex} {H : ℝ}
    (hH : coneHeight C J ω z ≤ (H : EReal))
    (hw : w ∈ range (C.G (-J.ρl) ω z) ∪ range (C.G (-J.ρr) ω z)) : w ∈ Qminus z H := by
  have hd : ((sJ * |(w.1 : ℝ) - z.1| + ((w.2 : ℝ) - z.2) : ℝ) : EReal) ≤ H :=
    (iSup_le_iff.mp (iSup_le_iff.mp (max_le_iff.mp hH).2 w)) hw
  have h := EReal.coe_le_coe_iff.mp hd
  rw [mem_Qminus]
  linarith

theorem eventually_notMem_planeCone {S : Set Plane} (hS : IsCompact S) (hne : S.Nonempty)
    {g : Ray} (hg : R418.IsDirectedIn S g) {a : ℝ} (hpos : ∀ u ∈ S, 0 < -a * u 1)
    (z : Vertex) (H : ℝ) : ∀ᶠ k in atTop, toPlane (g k) ∉ planeCone z H a := by
  have ht := PartA.tendsto_linear_atTop_of_directed hS hne hg
    (R418.linearOfPair 0 (-a)) (by simpa only [R418.linearOfPair_apply, zero_mul, zero_add] using hpos)
  filter_upwards [ht.eventually_gt_atTop (H - a * z.2)] with k hk
  simp only [R418.linearOfPair_toPlane, zero_mul, zero_add] at hk
  change ¬ (sJ * |(toPlane (g k)) 0 - z.1| - H ≤ a * ((toPlane (g k)) 1 - z.2))
  simp only [Shape.toPlane_apply_zero, Shape.toPlane_apply_one]
  have hs : 0 ≤ sJ := by norm_num [sJ]
  have hn := mul_nonneg hs (abs_nonneg ((g k).1 - (z.1 : ℝ)))
  nlinarith

end ConeConfinementAux

theorem Route.F236 : Stmt.F236 := by
  intro P _ hP μ hμ Q hQ C hC J hJ
  have hj := hJ.isChartArc
  have hl : J.ρl ∈ J.arc μ := ⟨hj.2.2.2.1, Or.inl rfl⟩
  have hnl := hQ.1 (ConeConfinementAux.neg_mem_slopeNet hQ hj.1)
  have he := (hC _ hnl).1
  filter_upwards [PartA.ae_dir_subset_contactArc P hP μ hμ he] with ω hdir
  intro z H hH hm ha hb hE hext
  have hd := R418.Deductions.isDirectedIn_of_dir_subset
    (R418.Deductions.tendsto_cofinite_of_isRay hm.1 hE.2) (hdir z)
  have hp (u : Plane) (hu : u ∈ contactArc μ (-J.ρl)) : 0 < -(1 : ℝ) * u 1 := by
    have hh := ConeConfinementAux.contact_cone hj.2.2.2.2.2 hl
      (R418.Allrays.neg_mem_contactArc hu)
    have hs : 0 ≤ sJ := by norm_num [sJ]
    have hn := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs) (abs_nonneg ((-u) 0))
    simp only [PiLp.neg_apply] at hh hn
    linarith
  have ht := ConeConfinementAux.eventually_notMem_planeCone
    (Convex.isCompact_contactArc (-J.ρl))
    (Convex.IsSupporting.contactArc_nonempty (R418.Allrays.isSupporting_neg hl.1)) hd hp z H
  have hbound := ConeConfinementAux.wedge_subset_of_convex_complement hm ha hb hE hext
    (ConeConfinementAux.convex_planeCone z H 1)
    (ConeConfinementAux.preconnected_compl_planeCone z H 1 (by norm_num))
    (fun k => (by
      simpa [ConeConfinementAux.planeCone, Qplus, Shape.toPlane_apply_zero,
        Shape.toPlane_apply_one] using ConeConfinementAux.boundary_mem_Qplus hH
          (Or.inr (mem_range_self k))))
    (fun k => (by
      simpa [ConeConfinementAux.planeCone, Qplus, Shape.toPlane_apply_zero,
        Shape.toPlane_apply_one] using ConeConfinementAux.boundary_mem_Qplus hH
          (Or.inl (mem_range_self k)))) ht
  simpa [ConeConfinementAux.planeCone, Qplus, Shape.toPlane_apply_zero,
    Shape.toPlane_apply_one] using hbound

theorem Route.F237 : Stmt.F237 := by
  intro P _ hP μ hμ Q hQ C hC J hJ
  have hj := hJ.isChartArc
  have hl : J.ρl ∈ J.arc μ := ⟨hj.2.2.2.1, Or.inl rfl⟩
  have he := (hC _ (hQ.1 hj.1)).1
  filter_upwards [PartA.ae_dir_subset_contactArc P hP μ hμ he] with ω hdir
  intro z H hH hm ha hb hE hext
  have hd := R418.Deductions.isDirectedIn_of_dir_subset
    (R418.Deductions.tendsto_cofinite_of_isRay hm.1 hE.2) (hdir z)
  have hp (u : Plane) (hu : u ∈ contactArc μ J.ρl) : 0 < -(-1 : ℝ) * u 1 := by
    have hh := ConeConfinementAux.contact_cone hj.2.2.2.2.2 hl hu
    have hs : 0 ≤ sJ := by norm_num [sJ]
    have hn := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs) (abs_nonneg (u 0))
    linarith
  have ht := ConeConfinementAux.eventually_notMem_planeCone
    (Convex.isCompact_contactArc J.ρl) (Convex.IsSupporting.contactArc_nonempty hl.1) hd hp z H
  have hbound := ConeConfinementAux.wedge_subset_of_convex_complement hm ha hb hE hext
    (ConeConfinementAux.convex_planeCone z H (-1))
    (ConeConfinementAux.preconnected_compl_planeCone z H (-1) (by norm_num))
    (fun k => (by
      simpa [ConeConfinementAux.planeCone, Qminus, Shape.toPlane_apply_zero,
        Shape.toPlane_apply_one] using ConeConfinementAux.boundary_mem_Qminus hH
          (Or.inr (mem_range_self k))))
    (fun k => (by
      simpa [ConeConfinementAux.planeCone, Qminus, Shape.toPlane_apply_zero,
        Shape.toPlane_apply_one] using ConeConfinementAux.boundary_mem_Qminus hH
          (Or.inl (mem_range_self k)))) ht
  simpa [ConeConfinementAux.planeCone, Qminus, Shape.toPlane_apply_zero,
    Shape.toPlane_apply_one] using hbound
end AhlbergHoffman.A2.PartF
