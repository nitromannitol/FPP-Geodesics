/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamCovariance.DichotomySetupGaps
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.SelectedBusemann

/-!
# Covariance of the marked cocycles

Family covariance and Busemann uniqueness give
covariance at family values; continuity extends it to the nodes. Constant speed
and affine interpolation extend it across every complementary interval.
The endpoints of the marked parameter interval are an extra statement input for node bounds and endpoints.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamCovarianceAux

/-- Translating a ray translates its uniquely determined Busemann cocycle. -/
theorem rayCocycle_shift {ω : Config} {z : Vertex} {g : Ray}
    (hg : g ∈ rays ω (g 0))
    (hg' : (fun n => g n - z) ∈ rays (latticeShift z ω) ((fun n => g n - z) 0))
    (x y : Vertex) :
    rayCocycle (latticeShift z ω) (fun n => g n - z) hg' x y =
      rayCocycle ω g hg (x + z) (y + z) := by
  have ht := isBusemann_translate (ω := ω) (z := z)
    (isBusemann_rayCocycle (ω := latticeShift z ω) (g := fun n => g n - z) hg')
  simp only [sub_add_cancel] at ht
  have heq := R418.isBusemann_unique ht (isBusemann_rayCocycle hg)
  have hh := congrFun (congrFun heq (x + z)) (y + z)
  simpa only [add_sub_cancel_right] using hh

end VarParamCovarianceAux

open VarParamCovarianceAux in
theorem Route.F723 (hF703 : Stmt.F703) (hF719 : Stmt.F719) (hF721 : Stmt.F721)
    (hF722 : Stmt.F722) (hF502 : Stmt.F502) (hF708 : Stmt.F708) : Stmt.F723 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms X D hD z
  have hdata := hD.at_family.and (hD.continuous_on_nodes.and hD.affine_on_gaps)
  have hdata' := (hP.ergodic.1 z).quasiMeasurePreserving.ae hdata
  filter_upwards [(hF703 P hP hμ hQ hC hJ hO Ms X).2 z,
    hF719 P hP hμ hQ hC hJ hO Ms X D hD z,
    hF721 P hP hμ hQ hC hJ hO Ms X D hD z,
    hF722 P hP hμ hQ hC hJ hO Ms X D hD z,
    hF502 P hP hμ hQ hC hJ hO,
    hF708 P hP hμ hQ hC hJ hO Ms X D hD, hdata, hdata']
    with ω hfamily hbil hvalue hnodes hOcov hlength hd hd'
  intro ρ hρ
  have hρ' := mem_jumpSetIntPlus_shift_of_covariance
    (fun ρ hr x => (hOcov z ρ hr 0 x).1)
    (fun ρ hr x => (hOcov z ρ hr 0 x).2.1)
    (fun ρ hr x y => (hOcov z ρ hr x y).2.2.2.2.1)
    (fun ρ hr x y => (hOcov z ρ hr x y).2.2.2.2.2.1) hρ
  have hb := hbil ρ hρ
  have hL := hlength ρ hρ
  let f := rParam (D.lAt ρ) (D.bAt ρ) ω z
  have hc : 0 < ((2 : ℝ) ^ (z.1.natAbs + z.2.natAbs))⁻¹ := inv_pos.mpr (by positivity)
  have hstrict : StrictMonoOn f (Icc 0 (D.L ω ρ)) := by
    intro a ha b hb' hab
    have hh := (hb.2.2 a ha b hb' hab.le).1
    have hp := mul_pos hc (sub_pos.mpr hab)
    linarith only [hh, hp]
  have hcont : ContinuousOn f (varNodes C J O ω ρ) :=
    (continuousOn_of_increment_bounds hc.le hb.2.2).mono hL.2.1
  have hnode : ∀ t ∈ varNodes C J O ω ρ, ∀ x y,
      D.b (latticeShift z ω) ρ (f t) x y = D.b ω ρ t (x + z) (y + z) := by
    intro t ht x y
    have hbase : EqOn (fun v => D.b (latticeShift z ω) ρ (f v) x y)
        (fun v => D.b ω ρ v (x + z) (y + z)) (varValues C J O ω ρ) := by
      rintro v ⟨hv, g, hg, hvg⟩
      have hvI := hL.2.1 (varValues_subset_varNodes C J O ω ρ ⟨hv, g, hg, hvg⟩)
      have hg' : (fun n => g n - z) ∈ varFamily C J O (latticeShift z ω) ρ := by
        apply (hfamily ρ hρ _).mpr
        simpa only [sub_add_cancel] using hg
      have hv' := hvalue ρ hρ g hg v hv hvg
      dsimp only
      rw [hd'.1 ρ hρ' _ hg' (f v) (hb.2.1.mapsTo hvI) hv', hd.1 ρ hρ g hg v hvI hvg]
      exact rayCocycle_shift hg.1 hg'.1 x y
    have hcont' : ContinuousOn (fun v => D.b (latticeShift z ω) ρ (f v) x y)
        (varNodes C J O ω ρ) :=
      (hd'.2.1 ρ hρ' x y).comp hcont (fun v hv => by
        rw [← hnodes ρ hρ]
        exact mem_image_of_mem f hv)
    exact hbase.of_subset_closure hcont' (hd.2.1 ρ hρ (x + z) (y + z))
      (varValues_subset_varNodes C J O ω ρ) (fun _ h => h) ht
  intro t ht x y
  by_cases htK : t ∈ varNodes C J O ω ρ
  · exact hnode t htK x y
  obtain ⟨hl, hr⟩ := hL.2.2.2.2 t ht
  let l := tMinus C J O ω ρ t hl
  let r := tPlus D C J O ω ρ t hr
  have hlmem := tMinus_mem C J O ω ρ t hl
  have hrmem := tPlus_mem D C J O ω ρ t hr
  have hlt : l < t := lt_of_le_of_ne hlmem.2.2 (fun he => htK (he ▸ hlmem.1))
  have htr : t < r := lt_of_le_of_ne hrmem.2.1 (fun he => htK (he.symm ▸ hrmem.1))
  have hlr : l < r := hlt.trans htr
  have hlI := hL.2.1 hlmem.1
  have hrI := hL.2.1 hrmem.1
  have hgap : Ioo l r ∩ varNodes C J O ω ρ = ∅ := no_node_between_nearest hl hr
  have hgap0 : Ioo l r ⊆ Ioo 0 (D.L ω ρ) \ varNodes C J O ω ρ := by
    intro u hu
    refine ⟨⟨hlI.1.trans_lt hu.1, hu.2.trans_le hrI.2⟩, ?_⟩
    intro huK
    have hh : u ∈ Ioo l r ∩ varNodes C J O ω ρ := ⟨hu, huK⟩
    rw [hgap] at hh
    exact hh
  have haff := hd.2.2 ρ hρ l r (Or.inr hlmem.1) (Or.inr hrmem.1) hlr hgap0
  have hint := Marked.integrableOn_of_bounds (measurable_mShift_fibre (D.bAt ρ) ω z) hb.1
  have hf : f t = (r - t) / (r - l) * f l + (t - l) / (r - l) * f r :=
    rParam_interpolation hint hlI.1 hrI.2 hlr haff ⟨hlt.le, htr.le⟩
  have hfr : f l < f r := hstrict hlI hrI hlr
  have hflK : f l ∈ varNodes C J O (latticeShift z ω) ρ := by
    rw [← hnodes ρ hρ]
    exact mem_image_of_mem f hlmem.1
  have hfrK : f r ∈ varNodes C J O (latticeShift z ω) ρ := by
    rw [← hnodes ρ hρ]
    exact mem_image_of_mem f hrmem.1
  have hgap' := image_gap_of_bijOn hb.2.1 hstrict hL.2.1 (hnodes ρ hρ) hlI hrI hgap
  have hftI : f t ∈ Icc (f l) (f r) :=
    ⟨(hstrict hlI ht hlt).le, (hstrict ht hrI htr).le⟩
  have hfill := hd'.2.2 ρ hρ' (f l) (f r) (Or.inr hflK) (Or.inr hfrK) hfr hgap' (f t) hftI x y
  obtain ⟨hw₁, hw₂⟩ := interpolation_weights hlr hfr hf
  rw [hfill, hw₁, hw₂, hnode l hlmem.1 x y, hnode r hrmem.1 x y]
  exact (haff t ⟨hlt.le, htr.le⟩ (x + z) (y + z)).symm

end AhlbergHoffman.A2.PartF
