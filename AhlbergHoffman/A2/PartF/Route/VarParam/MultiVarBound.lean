/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.VarParam
public import AhlbergHoffman.A2.PartF.Route.VarParam.MultiVarBoundAnalysis
public import AhlbergHoffman.A2.PartF.Route.VarParam.MultiVarBoundOrder

/-!
# Integral of the marked derivative profile

Coordinate Lipschitz continuity
gives the derivative integrals. Cumulative variation orders the selected values;
closure and affine filling preserve their variation. Disjoint end intervals
then give the sum bound.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamAux

theorem marked_profile_integral {ω : Config} {L : ℝ} {B : ℝ → Cocycle}
    (hL : 0 ≤ L) (hadd : ∀ t ∈ Icc 0 L, Additive (B t))
    (hedge : ∀ e u v, u ∈ Icc 0 L → v ∈ Icc 0 L →
      |edgeValue (B u) e - edgeValue (B v) e| ≤ (edgeCoeff e)⁻¹ * |u - v|)
    (x y : Vertex) :
    (∫ t in (0 : ℝ)..L, Profile (fun _ r => B r) ω t y -
      Profile (fun _ r => B r) ω t x) = B L x y - B 0 x y := by
  have hLip := fun a b => exists_lipschitzOnWith_coordinate hadd hedge a b
  obtain ⟨K, hK⟩ := hLip x y
  obtain ⟨Kx, hKx⟩ := hLip 0 x
  obtain ⟨Ky, hKy⟩ := hLip 0 y
  have hbx : BoundedVariationOn (fun t => B t 0 x) (uIcc 0 L) := by
    rw [uIcc_of_le hL]
    simpa only [inter_self] using hKx.locallyBoundedVariationOn 0 L ⟨le_rfl, hL⟩ ⟨hL, le_rfl⟩
  have hby : BoundedVariationOn (fun t => B t 0 y) (uIcc 0 L) := by
    rw [uIcc_of_le hL]
    simpa only [inter_self] using hKy.locallyBoundedVariationOn 0 L ⟨le_rfl, hL⟩ ⟨hL, le_rfl⟩
  have hae : ∀ᵐ t ∂volume, t ∈ Ioo 0 L →
      Profile (fun _ r => B r) ω t y - Profile (fun _ r => B r) ω t x =
        deriv (fun r => B r x y) t := by
    filter_upwards [hbx.ae_differentiableAt_of_mem_uIcc,
      hby.ae_differentiableAt_of_mem_uIcc] with t hx hy ht
    have htm : t ∈ uIcc 0 L := by
      rw [uIcc_of_le hL]
      exact ⟨ht.1.le, ht.2.le⟩
    have heq : (fun r => B r x y) =ᶠ[𝓝 t] fun r => B r 0 y - B r 0 x := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
      have ha := hadd r hr 0 x y
      linarith only [ha]
    rw [heq.deriv_eq]
    exact ((hy htm).hasDerivAt.sub (hx htm).hasDerivAt).deriv.symm
  have hcongr : (∫ t in (0 : ℝ)..L, Profile (fun _ r => B r) ω t y -
      Profile (fun _ r => B r) ω t x) = ∫ t in (0 : ℝ)..L, deriv (fun r => B r x y) t := by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ L := by
      simpa using (Set.countable_singleton L).ae_notMem (volume : Measure ℝ)
    filter_upwards [hae, hne] with t ht hne htm
    rw [uIoc_of_le hL] at htm
    exact ht ⟨htm.1, lt_of_le_of_ne htm.2 hne⟩
  have hac : AbsolutelyContinuousOnInterval (fun r => B r x y) 0 L := by
    have : LipschitzOnWith K (fun r => B r x y) (uIcc 0 L) := by
      rwa [uIcc_of_le hL]
    exact this.absolutelyContinuousOnInterval
  rw [hcongr, hac.integral_deriv_eq_sub]

end VarParamAux

theorem Route.F718 (hF711 : Stmt.F711) (hF712 : Stmt.F712) : Stmt.F718 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint D hD
  filter_upwards [hD.length, hF711 P hP hμ hQ hC hJ hO Ms Xint D hD,
    hF712 P hP hμ hQ hC hJ hO Ms Xint D hD] with ω hlen hreg hend
  intro ρ hρ x y
  have hh := hreg ρ hρ
  have hi := VarParamAux.marked_profile_integral (ω := ω) (hlen ρ hρ).1
    (fun t ht => (hh t ht).1)
    (fun e u v hu hv => (hh v hv).2.2 u hu e) x y
  change (∫ t in (0 : ℝ)..D.L ω ρ, Profile (fun _ r => D.b ω ρ r) ω t y -
    Profile (fun _ r => D.b ω ρ r) ω t x) = _
  rw [hi, (hend ρ hρ).1, (hend ρ hρ).2]

theorem Route.F717 (hF711 : Stmt.F711) (hF220 : Stmt.F220)
    (hF208 : Stmt.F208) (hF617 : Stmt.F617) : Stmt.F717 := by
  classical
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint D hD
  have hs := (hF208 P hP hμ hQ hJ.isChartArc).1
  have hstar := (hC J.rStar (hQ.1 hs)).1
  filter_upwards [hD.length, hD.at_family, hD.affine_on_gaps,
    hF711 P hP hμ hQ hC hJ hO Ms Xint D hD,
    hF220 P hP hμ hQ hC hJ hO, hF617 P hP hμ hQ hC hJ hO,
    hstar.1.2.1, hstar.1.2.2.2, ae_isMetricConfig P hP]
    with ω hlen hat haff hreg hext hinter hEr hEc hmet
  let : Fact (IsMetricConfig ω) := ⟨hmet⟩
  let : Fact (C.G J.rStar ω 0 ∈ rays ω (C.G J.rStar ω 0 0)) :=
    ⟨VarParamAux.rays_self (hEr 0)⟩
  have hext' : ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      O.Gp ρ ω 0 ∈ labelRays ω 0 ρ ∧ O.Gm ρ ω 0 ∈ labelRays ω 0 ρ ∧
      cutLE C J ω 0 (O.Gp ρ ω 0) (O.Gm ρ ω 0) := by
    intro ρ hρ
    have hh := hext ρ ⟨hρ.1.1, hρ.1.2.1⟩ 0
    exact ⟨hh.1.1, hh.2.1, hh.1.2 _ hh.2.1⟩
  have hinter' : ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      labelRays ω 0 ρ = endInterval C J O ω 0 ρ :=
    fun ρ hρ => hinter ρ hρ.1.1 hρ.1.2.1 0
  intro x y
  refine (ENNReal.tsum_le_tsum fun ρ => ?_).trans
    (VarParamAux.marked_sum_interval_variation_le
      (jumpSetIntPlus P μ J O Ms Xint ω) hext' hinter' x y)
  have hp := VarParamAux.rays_self (hext' ρ ρ.2).1.1
  have hm := VarParamAux.rays_self (hext' ρ ρ.2).2.1.1
  have hbetween : ∀ g ∈ varFamily C J O ω ρ,
      cutLE C J ω 0 (O.Gp ρ ω 0) g ∧ cutLE C J ω 0 g (O.Gm ρ ω 0) :=
    fun g hg => VarParamAux.marked_family_between (g := g)
      (fun v => hEc v 0) ρ.2.2.2.2.1 ρ.2.2.2.2.2 (hext' ρ ρ.2).2.2 hg
  have hbounds := VarParamAux.marked_nodes_bounds
    (hlen ρ ρ.2).1 (hlen ρ ρ.2).2 hp hm hbetween
  have hadd := fun t ht => (hreg ρ ρ.2 t ht).1
  have hedge := fun e u v hu hv => (hreg ρ ρ.2 v hv).2.2 u hu e
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_coordinate hadd hedge x y
  have hbv : BoundedVariationOn (fun t => D.b ω ρ t x y) (Icc 0 (D.L ω ρ)) := by
    simpa only [inter_self] using hK.locallyBoundedVariationOn 0 (D.L ω ρ)
      ⟨le_rfl, (hlen ρ ρ.2).1⟩ ⟨(hlen ρ ρ.2).1, le_rfl⟩
  calc
    _ = eVariationOn (fun t => D.b ω ρ t x y) (Icc 0 (D.L ω ρ)) :=
      VarParamAux.marked_profile_lintegral_eq (ω := ω) (hlen ρ ρ.2).1 hadd hedge x y
    _ ≤ eVariationOn (fun t => D.b ω ρ t x y) (varValues C J O ω ρ) :=
      VarParamAux.marked_affine_variation_le hbounds.1 hbounds.2.1 hbounds.2.2
        (hK.continuousOn.mono hbounds.1) (hbv.mono hbounds.1)
        (fun l r hl hr hlr hgap t ht =>
          haff ρ ρ.2 l r (Or.inr hl) (Or.inr hr) hlr hgap t ht x y)
    _ ≤ _ := VarParamAux.marked_values_variation_le hp hm hbetween
      (fun t ht => hbounds.1 (subset_closure ht)) (hat ρ ρ.2) x y

end AhlbergHoffman.A2.PartF
