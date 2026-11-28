/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.VarParamCovariance
public import AhlbergHoffman.A2.PartF.Route.VarParam.EndpointValuesCylinders
public import AhlbergHoffman.A2.PartF.Route.AnchoredExcess.BLimitAbove

/-!
# Helpers for the divergence dichotomy

Source lines 736–738: locate a family ray in its end interval, and choose
prefix cylinders strictly inside a prescribed interval of ends.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamCovarianceAux

theorem family_mem_interval {C : Canon} {J : Chart} {O : OneSided} {ω : Config} {ρ : Slope}
    (hp : ∀ x, O.Gp ρ ω x ∈ rays ω x) (hm : ∀ x, O.Gm ρ ω x ∈ rays ω x)
    (hpm : ∀ x, cutLE C J ω x (O.Gp ρ ω x) (O.Gm ρ ω x))
    {g : Ray} (hg : g ∈ varFamily C J O ω ρ) :
    g ∈ endInterval C J O ω (g 0) ρ := by
  rcases hg.2 with ⟨x, rfl | rfl⟩ | ⟨x, p, _, _, _, hext⟩
  · rw [(hp x).1]
    exact ⟨hp x, Or.inl ⟨0, 0, fun _ => rfl⟩, hpm x⟩
  · rw [(hm x).1]
    exact ⟨hm x, hpm x, Or.inl ⟨0, 0, fun _ => rfl⟩⟩
  · have hmem : g ∈ endInterval C J O ω x ρ := hext.elim (fun h => h.1.2) (fun h => h.1.2)
    rwa [hmem.1.1]

theorem family_value_le_length {C : Canon} {J : Chart} {O : OneSided}
    {ω : Config} {ρ : Slope} {g : Ray}
    (hE : Coalesce (C.G J.rStar ω (g 0)) (C.G J.rStar ω 0))
    (hm : Coalesce (O.Gm ρ ω (g 0)) (O.Gm ρ ω 0))
    (hg : g ∈ endInterval C J O ω (g 0) ρ) :
    varValue C J O ω ρ g ≤ varLength C J O ω ρ := by
  have hhi : cutLE C J ω 0 g (O.Gm ρ ω (g 0)) :=
    (PartD.endsLE_congr hE ⟨0, 0, fun _ => rfl⟩ ⟨0, 0, fun _ => rfl⟩).1 hg.2.2
  apply ENNReal.tsum_le_tsum
  intro e
  refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ ENNReal.ofReal (edgeCoeff e) from bot_le)
  unfold edgeVariation
  refine iSup_le fun N => iSup_le fun f => iSup_le fun hf => iSup_le fun ho => ?_
  exact le_iSup_of_le N (le_iSup_of_le f (le_iSup_of_le hf
    (le_iSup_of_le ⟨ho.1, ho.2.1, (ho.2.2.trans hhi).trans (Or.inl hm)⟩ le_rfl)))

theorem interior_family_strict {C : Canon} {J : Chart} {O : OneSided} {ω : Config} {ρ : Slope}
    {g : Ray} {t L : ℝ} (hω : IsMetricConfig ω)
    (hp : ∀ x, O.Gp ρ ω x ∈ rays ω x) (hm : ∀ x, O.Gm ρ ω x ∈ rays ω x)
    (hpm : ∀ x, cutLE C J ω x (O.Gp ρ ω x) (O.Gm ρ ω x))
    (hvalp : varValue C J O ω ρ (O.Gp ρ ω (g 0)) = 0)
    (hvalm : varValue C J O ω ρ (O.Gm ρ ω (g 0)) = ENNReal.ofReal L)
    (hg : g ∈ varFamily C J O ω ρ) (ht : 0 < t) (htL : t < L)
    (hv : varValue C J O ω ρ g = ENNReal.ofReal t) :
    cutLT C J ω (g 0) (O.Gp ρ ω (g 0)) g ∧
      cutLT C J ω (g 0) g (O.Gm ρ ω (g 0)) := by
  have hi := family_mem_interval hp hm hpm hg
  constructor
  · apply VarParamAux.endsLT_of_endsLE_of_not_coalesce hi.2.1
    intro hc
    have he := eq_of_coalesce_of_mem_rays hω (hp (g 0)) hg.1 hc
    have hz : ENNReal.ofReal t = 0 := hv.symm.trans (he ▸ hvalp)
    exact (ne_of_gt ht) (le_antisymm (ENNReal.ofReal_eq_zero.mp hz) ht.le)
  · apply VarParamAux.endsLT_of_endsLE_of_not_coalesce hi.2.2
    intro hc
    have he := eq_of_coalesce_of_mem_rays hω hg.1 (hm (g 0)) hc
    have hv' : ENNReal.ofReal t = ENNReal.ofReal L := hv.symm.trans (he ▸ hvalm)
    have heq := congrArg ENNReal.toReal hv'
    rw [ENNReal.toReal_ofReal ht.le, ENNReal.toReal_ofReal (ht.le.trans htL.le)] at heq
    exact htL.ne heq

theorem exists_cylinder_between {C : Canon} {J : Chart} {ω : Config} {x : Vertex}
    {a b w : Ray} (hω : IsMetricConfig ω) (hE : C.G J.rStar ω x ∈ rays ω x)
    (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) (hw : w ∈ rays ω x)
    (haw : cutLT C J ω x a w) (hwb : cutLT C J ω x w b) :
    ∃ p : List Vertex, 1 ≤ p.length ∧ w ∈ PartD.cyl ω x p ∧
      p ≠ PartD.pathPrefix (C.G J.rStar ω x) p.length ∧
      ∀ v ∈ PartD.cyl ω x p, cutLT C J ω x a v ∧ cutLT C J ω x v b := by
  obtain ⟨kE, hkE⟩ := AnchoredExcessAux.exists_prefix_ne_of_ne hw.1 hE.1
    (AnchoredExcessAux.ne_cut_of_cutLT_right haw)
  obtain ⟨ka, hka⟩ := AnchoredExcessAux.exists_prefix_ne_of_ne hw.1 ha.1
    (AnchoredExcessAux.ne_of_cutLT haw).symm
  obtain ⟨kb, hkb⟩ := AnchoredExcessAux.exists_prefix_ne_of_ne hw.1 hb.1
    (AnchoredExcessAux.ne_of_cutLT hwb)
  let n := kE + ka + kb + 1
  let p := PartD.pathPrefix w n
  have hlen : p.length = n := PartD.length_pathPrefix w n
  have hPE : p ≠ PartD.pathPrefix (C.G J.rStar ω x) p.length := by
    rw [hlen]; exact hkE n (by dsimp [n]; omega)
  have hPa : p ≠ PartD.pathPrefix a p.length := by
    rw [hlen]; exact hka n (by dsimp [n]; omega)
  have hPb : p ≠ PartD.pathPrefix b p.length := by
    rw [hlen]; exact hkb n (by dsimp [n]; omega)
  have hwC : w ∈ PartD.cyl ω x p := PartD.mem_cyl_pathPrefix hw n
  refine ⟨p, by rw [hlen]; dsimp [n]; omega, hwC, hPE, ?_⟩
  intro v hv
  have ho := AnchoredExcessAux.cyl_order_between hω hE ha hb hwC hPE hPa hPb haw hwb v hv
  constructor
  · apply VarParamAux.endsLT_of_endsLE_of_not_coalesce ho.1
    intro hc
    have he := eq_of_coalesce_of_mem_rays hω ha hv.1 hc
    exact PartD.cutCylinder_ne_cut hPa hv he.symm
  · apply VarParamAux.endsLT_of_endsLE_of_not_coalesce ho.2
    intro hc
    have he := eq_of_coalesce_of_mem_rays hω hv.1 hb hc
    exact PartD.cutCylinder_ne_cut hPb hv he

end VarParamCovarianceAux
end AhlbergHoffman.A2.PartF
