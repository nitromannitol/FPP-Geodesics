/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.VarParamCovariance
public import AhlbergHoffman.A2.PartF.Stmt.VarParam
public import AhlbergHoffman.A2.PartF.Stmt.Omega5
public import AhlbergHoffman.A2.PartF.Route.VarParam.EndpointValues
public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.SidesChain

/-!
# Transport of the closed parameter sets

Family values transport by the covariance of the marked variation value and of the variation family;
continuity and compactness transport their closures. The strict extremal order supplies the endpoint
order used to bound every family value by the finite length.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamCovarianceAux

/-- Variation is monotone in its terminal end. -/
theorem varValue_le_of_cutLE {C : Canon} {J : Chart} {O : OneSided} {ω : Config}
    {ρ : Slope} {g h : Ray} (hgh : cutLE C J ω 0 g h) :
    varValue C J O ω ρ g ≤ varValue C J O ω ρ h := by
  apply ENNReal.tsum_le_tsum
  intro e
  gcongr
  unfold edgeVariation
  refine iSup_le fun N => iSup_le fun f => iSup_le fun hf => iSup_le fun hord => ?_
  exact le_iSup_of_le N (le_iSup_of_le f (le_iSup_of_le hf
    (le_iSup_of_le ⟨hord.1, hord.2.1, hord.2.2.trans hgh⟩ le_rfl)))

/-- Every family end is below the upper endpoint, with the cut transported between roots. -/
theorem varFamily_cutLE_upper {C : Canon} {J : Chart} {O : OneSided} {ω : Config}
    {ρ : Slope} (hE : GloballyCoalescent (C.G J.rStar ω))
    (hM : GloballyCoalescent (O.Gm ρ ω))
    (hpm : ∀ x, cutLE C J ω x (O.Gp ρ ω x) (O.Gm ρ ω x))
    {g : Ray} (hg : g ∈ varFamily C J O ω ρ) : cutLE C J ω 0 g (O.Gm ρ ω 0) := by
  rcases hg.2 with ⟨y, rfl | rfl⟩ | ⟨y, p, _, _, _, hext⟩
  · exact (PartD.endsLE_congr (hE y 0) ⟨0, 0, fun _ => rfl⟩ (hM y 0)).mp (hpm y)
  · exact Or.inl (hM y 0)
  · have hmem : g ∈ endInterval C J O ω y ρ := by
      rcases hext with hh | hh <;> exact hh.1.2
    exact (PartD.endsLE_congr (hE y 0) ⟨0, 0, fun _ => rfl⟩ (hM y 0)).mp hmem.2.2

/-- Two-sided increment bounds give continuity on an interval. -/
theorem continuousOn_of_increment_bounds {f : ℝ → ℝ} {L c K : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, s ≤ t →
      c * (t - s) ≤ f t - f s ∧ f t - f s ≤ K * (t - s)) :
    ContinuousOn f (Icc 0 L) := by
  apply LipschitzOnWith.continuousOn (K := Real.toNNReal K)
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  have key : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, s ≤ t →
      dist (f s) (f t) ≤ (Real.toNNReal K : ℝ) * dist s t := by
    intro a ha b hb hab
    obtain ⟨hl, hu⟩ := h a ha b hb hab
    have hm : f a ≤ f b := by linarith only [hl, mul_nonneg hc (sub_nonneg.mpr hab)]
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hm),
      abs_of_nonpos (sub_nonpos.mpr hab)]
    have hK : K ≤ (Real.toNNReal K : ℝ) := Real.le_coe_toNNReal K
    nlinarith only [hu, hK, sub_nonneg.mpr hab]
  rcases le_total s t with hh | hh
  · exact key s hs t ht hh
  · simpa only [dist_comm] using key t ht s hs hh

end VarParamCovarianceAux

open VarParamCovarianceAux in
theorem Route.F722 (hF703 : Stmt.F703) (hF707 : Stmt.F707) (hF708 : Stmt.F708)
    (hF719 : Stmt.F719) (hF721 : Stmt.F721) (hF702 : Stmt.F702) : Stmt.F722 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms X D hD z
  have hrStar := NonCoalescenceAux.rStar_mem_net hQ hJ.1
  filter_upwards [(hF703 P hP hμ hQ hC hJ hO Ms X).2 z,
    hF707 P hP hμ hQ hC hJ hO Ms X,
    hF708 P hP hμ hQ hC hJ hO Ms X D hD,
    hF719 P hP hμ hQ hC hJ hO Ms X D hD z,
    hF721 P hP hμ hQ hC hJ hO Ms X D hD z,
    hF702 P hP hμ hQ hC hJ hO Ms X,
    (hC J.rStar (hQ.1 hrStar)).1.1.2.2.2]
    with ω hcov hfinite hlen hbil hshift horder hE
  intro ρ hρ
  have hL := hlen ρ hρ
  have hB := hbil ρ hρ
  have hcont : ContinuousOn (rParam (D.lAt ρ) (D.bAt ρ) ω z) (varNodes C J O ω ρ) :=
    (continuousOn_of_increment_bounds (inv_nonneg.mpr (pow_nonneg (by norm_num) _))
      hB.2.2).mono hL.2.1
  have hfinite' : ∀ g ∈ varFamily C J O ω ρ, varValue C J O ω ρ g ≠ ⊤ := by
    intro g hg
    exact ne_top_of_le_ne_top (hfinite ρ hρ).1
      (varValue_le_of_cutLE (varFamily_cutLE_upper hE hρ.2.2.2.2
        (fun x => (horder ρ hρ x).endsLE) hg))
  have hvals : rParam (D.lAt ρ) (D.bAt ρ) ω z '' varValues C J O ω ρ =
      varValues C J O (latticeShift z ω) ρ := by
    ext u
    constructor
    · rintro ⟨t, ⟨ht, g, hg, hvg⟩, rfl⟩
      have htK := varValues_subset_varNodes C J O ω ρ ⟨ht, g, hg, hvg⟩
      refine ⟨(hB.2.1.mapsTo (hL.2.1 htK)).1, fun n => g n - z, ?_,
        hshift ρ hρ g hg t ht hvg⟩
      apply (hcov ρ hρ _).mpr
      simpa only [sub_add_cancel] using hg
    · rintro ⟨hu, g, hg, hvg⟩
      have hg' := (hcov ρ hρ g).mp hg
      let t := (varValue C J O ω ρ (fun n => g n + z)).toReal
      have ht : 0 ≤ t := ENNReal.toReal_nonneg
      have htval : varValue C J O ω ρ (fun n => g n + z) = ENNReal.ofReal t :=
        (ENNReal.ofReal_toReal (hfinite' _ hg')).symm
      have htK := varValues_subset_varNodes C J O ω ρ ⟨ht, _, hg', htval⟩
      refine ⟨t, ⟨ht, _, hg', htval⟩, ?_⟩
      have he := hshift ρ hρ _ hg' t ht htval
      simp only [add_sub_cancel_right] at he
      exact (ENNReal.ofReal_eq_ofReal_iff (hB.2.1.mapsTo (hL.2.1 htK)).1 hu).mp
        (he.symm.trans hvg)
  have hcompact : IsCompact (varNodes C J O ω ρ) :=
    isCompact_Icc.of_isClosed_subset (isClosed_varNodes C J O ω ρ) hL.2.1
  apply Subset.antisymm
  · change _ ⊆ closure (varValues C J O (latticeShift z ω) ρ)
    rw [← hvals]
    exact hcont.image_closure
  · change closure (varValues C J O (latticeShift z ω) ρ) ⊆ _
    rw [← hvals]
    exact closure_minimal (image_mono subset_closure)
      (hcompact.image_of_continuousOn hcont).isClosed

end AhlbergHoffman.A2.PartF
