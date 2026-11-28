/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Selector.SingleEdgeMeasurableAux
public import AhlbergHoffman.A2.PartD.Route.FlowMeasurableBorel
public import AhlbergHoffman.A2.PartD.Route.DefectBasics

/-! # Borel measurability of the single-edge selector

The measurable cylinder minimum is selected using the planar code. Its slope
is reconstructed from two radial limits of its measurable Busemann function.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace SelectorAux

noncomputable def slopeVersion (g : Config → Ray) (ω : Config) : Slope :=
  R418.linearOfPair
    (limsup (fun n : ℕ => PartD.busemannVersion (fun ω _ => g ω) ω 0 (n • (1, 0)) / n) atTop)
    (limsup (fun n : ℕ => PartD.busemannVersion (fun ω _ => g ω) ω 0 (n • (0, 1)) / n) atTop)

theorem measurable_slopeVersion {g : Config → Ray} (hg : Measurable g) : Measurable (slopeVersion g) := by
  have hb := PartD.measurable_busemannVersion_proof (fun ω _ => g ω)
    (fun _ k => (measurable_pi_apply k).comp hg)
  unfold slopeVersion R418.linearOfPair
  exact ((Measurable.limsup fun n => (hb 0 (n • (1, 0))).div_const _).smul_const _).add
    ((Measurable.limsup fun n => (hb 0 (n • (0, 1))).div_const _).smul_const _)

theorem slopeVersion_eq {g : Config → Ray} {ω : Config} {ρ : Slope}
    (hlin : BusemannLinearTo ω (g ω) ρ) : slopeVersion g ω = ρ := by
  obtain ⟨B, hB, hlin⟩ := hlin
  have hb := PartD.busemannVersion_eq_of_isBusemann (H := fun ω _ => g ω) hB
  have he0 : ‖toPlane ((1, 0) : Vertex)‖ = 1 := by norm_num [toPlane, EuclideanSpace.norm_eq]
  have he1 : ‖toPlane ((0, 1) : Vertex)‖ = 1 := by norm_num [toPlane, EuclideanSpace.norm_eq]
  have h0 := (radial_limit hlin (1, 0) he0).limsup_eq
  have h1 := (radial_limit hlin (0, 1) he1).limsup_eq
  unfold slopeVersion
  simp_rw [hb]
  rw [h0, h1]
  have he0 : toPlane (1, 0) = Convex.e0 := by ext i; fin_cases i <;> simp [toPlane]
  have he1 : toPlane (0, 1) = Convex.e1 := by ext i; fin_cases i <;> simp [toPlane]
  simpa only [he0, he1] using (R418.eq_linearOfPair ρ).symm

theorem gammaMin_eq {C : Canon} {J : Chart} {ω : Config} (hω : IsMetricConfig ω)
    {v : Vertex} {p : List Vertex} {g h : Ray}
    (hg : IsGammaMin C J ω v p g) (hh : IsGammaMin C J ω v p h) : g = h :=
  PartD.eq_of_coalesce_rays_proof hω hg.1.1 hh.1.1
    (PartD.coalesce_of_endsLE_of_endsLE (hg.2 h hh.1) (hh.2 g hg.1))

end SelectorAux

theorem Route.F605 : Stmt.F605 := by
  intro P _ hP μ _ Q hQ C hC J hJ O _ Dom hDom
  have hs := NonCoalescenceAux.rStar_mem_net hQ hJ.1
  have hcs := (hC J.rStar (hQ.1 hs)).1
  obtain ⟨Ω, hΩae, hΩm, hΩ⟩ := ((ae_isMetricConfig P hP).and hcs.1.2.1).exists_measurable_mem
  refine ⟨Ω, hΩm, (mem_ae_iff_prob_eq_one hΩm).mp hΩae, fun v p => ?_⟩
  have hcut : Measurable (fun ω => C.G J.rStar ω v) := (measurable_pi_apply v).comp hcs.1.1
  have hdom : MeasurableSet (Dom v p) := by
    rw [hDom]
    have hne := PartD.flowB_measurableSet_ne_prefix hcut p
    have hnon := PartD.measurableSet_cyl_nonempty_proof v p
    have heq : {ω | 1 ≤ p.length ∧ p ≠ PartD.pathPrefix (C.G J.rStar ω v) p.length ∧
        (PartD.cyl ω v p).Nonempty} = {ω | 1 ≤ p.length} ∩
          ({ω | p ≠ PartD.pathPrefix (C.G J.rStar ω v) p.length} ∩
            {ω | (PartD.cyl ω v p).Nonempty}) := rfl
    rw [heq]
    exact (MeasurableSet.const _).inter (hne.inter hnon)
  refine ⟨hΩm.inter hdom, fun γstar ρstar hstar => ?_⟩
  obtain ⟨g, hgm, hg⟩ := SelectorAux.exists_measurable_cylMin v p
  have hmin : ∀ ω ∈ Ω ∩ Dom v p, IsGammaMin C J ω v p (g ω) := by
    intro ω hω
    have hd : 1 ≤ p.length ∧ p ≠ PartD.pathPrefix (C.G J.rStar ω v) p.length ∧
        (PartD.cyl ω v p).Nonempty := by
      have hd := hω.2
      rw [hDom] at hd
      exact hd
    exact hg ω (hΩ ω hω.1).1 _ ((hΩ ω hω.1).2 v) hd.2.1 hd.2.2
  have hγ : ∀ ω ∈ Ω ∩ Dom v p, g ω = γstar ω := fun ω hω =>
    SelectorAux.gammaMin_eq (hΩ ω hω.1).1 (hmin ω hω) (hstar ω hω).1
  have hρ : ∀ ω ∈ Ω ∩ Dom v p, SelectorAux.slopeVersion g ω = ρstar ω := by
    intro ω hω
    obtain ⟨g', hg', hlin⟩ := (hstar ω hω).2.2.2.2
    have he := SelectorAux.gammaMin_eq (hΩ ω hω.1).1 (hmin ω hω) hg'
    exact SelectorAux.slopeVersion_eq (he.symm ▸ hlin)
  constructor
  · have he : (fun ω : ↥(Ω ∩ Dom v p) => γstar ω) =
        (fun ω : ↥(Ω ∩ Dom v p) => g ω) := funext fun ω => (hγ ω ω.property).symm
    rw [he]
    exact hgm.comp measurable_subtype_coe
  · have he : (fun ω : ↥(Ω ∩ Dom v p) => ρstar ω) =
        (fun ω : ↥(Ω ∩ Dom v p) => SelectorAux.slopeVersion g ω) :=
      funext fun ω => (hρ ω ω.property).symm
    rw [he]
    exact (SelectorAux.measurable_slopeVersion hgm).comp measurable_subtype_coe

end AhlbergHoffman.A2.PartF
