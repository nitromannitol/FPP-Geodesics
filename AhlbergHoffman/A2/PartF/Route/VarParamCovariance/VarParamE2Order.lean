/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamCovariance.VarParamE2
public import AhlbergHoffman.A2.PartF.Route.AnchoredExcess.AMinusFourEnd

/-!
# Ordered Busemann defects and passage to the closure

The four-end comparison is used for rays at arbitrary roots, avoiding any
assumption that every end has a representative at the origin.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamCovarianceAux

theorem varValue_mono_cut {C : Canon} {J : Chart} {O : OneSided}
    {ω : Config} {ρ : Slope} {g h : Ray} (hgh : cutLE C J ω 0 g h) :
    varValue C J O ω ρ g ≤ varValue C J O ω ρ h := by
  apply ENNReal.tsum_le_tsum
  intro e
  refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ ENNReal.ofReal (edgeCoeff e) from bot_le)
  unfold edgeVariation
  refine iSup_le fun N => iSup_le fun f => iSup_le fun hf => iSup_le fun ho => ?_
  exact le_iSup_of_le N (le_iSup_of_le f (le_iSup_of_le hf
    (le_iSup_of_le ⟨ho.1, ho.2.1, ho.2.2.trans hgh⟩ le_rfl)))

theorem defect_gt_of_order {ω : Config} {E M g h : Ray} {B BE : Cocycle} {x z : Vertex} {K : ℝ}
    (hω : IsMetricConfig ω) (hE : E ∈ rays ω (E 0)) (hM : M ∈ rays ω (M 0))
    (hg : g ∈ rays ω (g 0)) (hh : h ∈ rays ω (h 0))
    (hBE : IsBusemann ω E BE) (hBM : IsBusemann ω M B)
    (hgh : PartD.EndsLT E g h) (hhM : PartD.EndsLE E h M) (hK : 0 ≤ K)
    (href : K < B x z - BE x z) (hgap : K < B x z - rayCocycle ω h hh x z) :
    K < B x z - rayCocycle ω g hg x z := by
  by_cases hgE : Coalesce g E
  · have he := R418.isBusemann_eq_of_coalesce (isBusemann_rayCocycle hg) hBE hgE
    rwa [he]
  have hghnc : ¬Coalesce g h := by
    intro hc
    exact hgh.not_endsLE (Or.inl (PartA.coalesce_symmetric hc))
  have hhMnc : ¬Coalesce h M := by
    intro hc
    have he := R418.isBusemann_eq_of_coalesce (isBusemann_rayCocycle hh) hBM hc
    rw [he, sub_self] at hgap
    exact (not_lt_of_ge hK) hgap
  have hEgh := NonCoalescenceAux.endsCCW_of_endsLE hgh.endsLE hghnc hgE
  have hEhM := NonCoalescenceAux.endsCCW_of_endsLE hhM hhMnc
    (NonCoalescenceAux.not_coalesce_of_endsLE hgh.endsLE hgE)
  have hEM := PartB.B10.trans hEgh hEhM
  have hghM := PartB.B10.inner hEgh hEhM
  have h1 : PartE.limBusemann ω E x z < PartE.limBusemann ω M x z - K := by
    rw [PartE.limBusemann_eq_of_isBusemann hBE, PartE.limBusemann_eq_of_isBusemann hBM]
    linarith only [href]
  have h3 : PartE.limBusemann ω h x z < PartE.limBusemann ω M x z - K := by
    rw [PartE.limBusemann_eq_of_isBusemann (isBusemann_rayCocycle hh),
      PartE.limBusemann_eq_of_isBusemann hBM]
    linarith only [hgap]
  have hc := PartE.limBusemann_lt_of_endsCCW_four hω hM hE hg hh
    hEM.rotate.rotate hghM.rotate.rotate x z hK h1 h3
  rw [PartE.limBusemann_eq_of_isBusemann (isBusemann_rayCocycle hg),
    PartE.limBusemann_eq_of_isBusemann hBM] at hc
  linarith only [hc]

theorem closure_defect_bound {S : Set ℝ} {b : ℝ → ℝ} {u v A K : ℝ}
    (hu : u ∈ closure S) (hv : v ∈ closure S) (huv : u < v)
    (hb : ContinuousOn b (closure S)) (hgap : K < A - b v)
    (hpair : ∀ s ∈ S, ∀ t ∈ S, s < t → K < A - b t → K < A - b s) :
    K ≤ A - b u := by
  obtain ⟨us, hus, hlimu⟩ := mem_closure_iff_seq_limit.mp hu
  obtain ⟨vs, hvs, hlimv⟩ := mem_closure_iff_seq_limit.mp hv
  have hbu := (hb u hu).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hlimu, Eventually.of_forall (fun n => subset_closure (hus n))⟩)
  have hbv := (hb v hv).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hlimv, Eventually.of_forall (fun n => subset_closure (hvs n))⟩)
  have hmidu : u < (u + v) / 2 := by linarith only [huv]
  have hmidv : (u + v) / 2 < v := by linarith only [huv]
  have hev : ∀ᶠ n in atTop, K ≤ A - b (us n) := by
    filter_upwards [hlimu.eventually_lt_const hmidu, hlimv.eventually_const_lt hmidv,
      (tendsto_const_nhds.sub hbv).eventually_const_lt hgap] with n hn hn' hgap'
    exact (hpair _ (hus n) _ (hvs n) (hn.trans hn') hgap').le
  exact ge_of_tendsto (tendsto_const_nhds.sub hbu) hev

end VarParamCovarianceAux
end AhlbergHoffman.A2.PartF
