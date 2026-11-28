/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.FluxIdentityVelocity
public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.FluxIdentityStationarity
public import AhlbergHoffman.A2.PartF.Stmt.GlobalCoalescence
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
import AhlbergHoffman.A2.PartF.Route.JumpDiverge.TInt
public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.FluxIdentity
import Mathlib.MeasureTheory.Function.L2Space
public import AhlbergHoffman.A2.PartB.CornerFlux.Current
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The marked flux identity

Use the velocity mean identity, the signed cell pairing
formula, the profile endpoint identity, and stationarity of the top horizontal edge.
Transfer the strictly positive flux from the recurrent Palm family to its Borel version.
All results from the rest of the proof are explicit hypotheses.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
open MarkedCrossingAux

theorem Route.F812 (hF810 : Stmt.F810) (hF802 : Stmt.F802)
    (hF803 : Stmt.F803) (hF805 : Stmt.F805) (hF659 : Stmt.F659)
    (hF717 : Stmt.F717) (hF718 : Stmt.F718) (hF801 : Stmt.F801)
    (hF714 : Stmt.F714) (hF742 : Stmt.F742) (hF735 : Stmt.F735)
    (hF534 : Stmt.F534) (hF502 : Stmt.F502) (hF535 : Stmt.F535) : Stmt.F812 := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
    H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb hpos D hD M hM V _ hV
  classical
  have hm := markedKernel_apply_aemeasurable hF534 hF735 hF742
    P hP hμ hQ hC hJ hO Ms Xb hXb.1 D hD
  obtain ⟨hσ, hz⟩ := hF801 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀
    H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  have hcount := ae_countable_marked_slopes hF534 P hP hμ hQ hC hJ hO Ms Xb
  have hgood := (hF714 P hP hμ hQ hC hJ hO Ms Xb D hD).mono
    (fun ω hω ρ hρ => (hω ρ hρ).1)
  have hfull := markedMeasure_eq_current hM hm hσ hcount hgood
  obtain ⟨henv, hbox, hfin⟩ := hF802 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀
    H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  rw [hfull] at henv hfin hV ⊢
  have : IsFiniteMeasure M := ⟨lt_of_le_of_lt hfin (ENNReal.mul_lt_top (by norm_num) hbox)⟩
  have hz1 := (hz 1).1
  rw [hfull] at hz1
  obtain ⟨hSm, _, hSmap, _⟩ := hF805 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀
    H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  rw [hfull] at hSm hSmap
  have hac : M.map (fun ξ : MarkedState D => ξ.ω) ≪ P :=
    (Measure.absolutelyContinuous_of_le henv).trans (withDensity_absolutelyContinuous _ _)
  have hmem : ∀ᵐ ξ ∂M, ξ ∈ markedSigma P μ J O Ms Xb D := by
    rw [← hfull]
    exact ae_restrict_mem₀ hσ
  have htω := hF803 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀
    H₀ hH₀ hA hX hR hQ₀ Xb hXb hD
  have ht : ∀ᵐ ξ ∂M, Cur.TransAt (D.lAt ξ.ρ) (D.bAt ξ.ρ)
      (crossingPredecessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state).q ξ.ω ξ.t := by
    have hh := ae_of_ae_map (measurable_marked_env D).aemeasurable (hac.ae_le htω)
    filter_upwards [hh, hmem] with ξ hξ hσξ
    exact (hξ ξ rfl hσξ).1
  have hcell := integral_cellVerticalDifference_marked hSm hSmap hz1 ht
  have hzInt : Integrable (fun ξ => toPlane (markedZ D ξ 1)) M :=
    Integrable.of_bound ((measurable_of_countable toPlane).comp_aemeasurable hz1).aestronglyMeasurable 1
      (ae_of_all _ markedZ_one_norm_le)
  obtain ⟨W, _, hWI, hW, _, hmean⟩ := hF810 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀
    H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  rw [hfull] at hWI hW hmean
  have hvel := integral_markedVelocity_vertical hWI hW hV hzInt hmean
  have hCurrent := integral_measure_lintegral_ae hm hM hcell.1
  have hCi := ae_integrable_fibre_of_measure_lintegral hm hM hcell.1
  have hbound := hF717 P hP hμ hQ hC hJ hO Ms Xb D hD
  have hid := hF718 P hP hμ hQ hC hJ hO Ms Xb D hD
  have hboundary : ∀ᵐ ω ∂P,
      (∫ ξ, cellVerticalDifference ξ.state ∂markedKernel P μ J O Ms Xb D ω) =
        ∑' ρ : jumpSetIntPlus P μ J O Ms Xb ω,
          ((O.Bm ρ ω (corner 0 0) (corner 0 1) - O.Bp ρ ω (corner 0 0) (corner 0 1)) +
            (O.Bm ρ ω (corner 0 3) (corner 0 2) - O.Bp ρ ω (corner 0 3) (corner 0 2))) := by
    filter_upwards [hD.length, hbound, hid, hCi] with ω hl hb hi hI
    exact integral_markedKernel_cellVerticalDifference (fun ρ hρ => (hl ρ hρ).1) hb hi hI
  obtain ⟨Ω, hΩm, hΩone, _, hS⟩ := hXb.2.2.2.2
  have hΩ : ∀ᵐ ω ∂P, ω ∈ Ω := (mem_ae_iff_prob_eq_one hΩm).mpr hΩone
  let S := fun ω => {ρ | ω ∈ Ω ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω}
  let F := fun ω => ∑' ρ : S ω, (O.Bp ρ ω 0 (1, 0) - O.Bm ρ ω 0 (1, 0))
  let T := fun ω => ∑' ρ : S ω, (O.Bp ρ ω (0, 1) ((1, 0) + (0, 1)) -
    O.Bm ρ ω (0, 1) ((1, 0) + (0, 1)))
  obtain ⟨habs, _, hFI⟩ := hF535 P hP hμ hQ hC hJ hO hS
  have hsum : ∀ᵐ ω ∂P, Summable (fun ρ : S ω => O.Bp ρ ω 0 (1, 0) - O.Bm ρ ω 0 (1, 0)) := by
    filter_upwards [habs] with ω hω
    exact Summable.of_norm (by simpa only [Real.norm_eq_abs] using hω.1)
  have hcov : ∀ᵐ ω ∂P, ∀ ρ ∈ S ω,
      O.Bp ρ (latticeShift (0, 1) ω) 0 (1, 0) = O.Bp ρ ω (0, 1) ((1, 0) + (0, 1)) ∧
      O.Bm ρ (latticeShift (0, 1) ω) 0 (1, 0) = O.Bm ρ ω (0, 1) ((1, 0) + (0, 1)) := by
    filter_upwards [hF502 P hP hμ hQ hC hJ hO] with ω hω
    intro ρ hρ
    have hρJ := hS.1 ω hρ
    have hh := hω (0, 1) ρ ⟨hρJ.1, hρJ.2.1⟩ 0 (1, 0)
    exact ⟨by simpa only [zero_add] using hh.2.2.2.2.1,
      by simpa only [zero_add] using hh.2.2.2.2.2.1⟩
  obtain ⟨hTI, hsumT, hTval⟩ := integral_sum_translated_horizontal P hP S hS.2.1 O.Bp O.Bm
    (0, 1) hcov hFI hsum
  have hlocal : ∀ᵐ ω ∂P,
      (∫ ξ, cellVerticalDifference ξ.state ∂markedKernel P μ J O Ms Xb D ω) = -(F ω + T ω) := by
    filter_upwards [hboundary, hΩ, hsum, hsumT] with ω hb hω hs ht
    rw [hb]
    have heS : S ω = jumpSetIntPlus P μ J O Ms Xb ω := by
      ext ρ
      simp only [S, mem_ofPred_eq, hω, true_and]
    dsimp only [F, T]
    rw [← heS]
    rw [← hs.tsum_add ht, ← tsum_neg]
    apply tsum_congr
    intro ρ
    change (O.Bm ρ ω 0 (1, 0) - O.Bp ρ ω 0 (1, 0)) +
      (O.Bm ρ ω (0, 1) (1, 1) - O.Bp ρ ω (0, 1) (1, 1)) =
      -((O.Bp ρ ω 0 (1, 0) - O.Bm ρ ω 0 (1, 0)) +
        (O.Bp ρ ω (0, 1) (1, 1) - O.Bm ρ ω (0, 1) (1, 1)))
    ring
  have hCval : (∫ ξ, cellVerticalDifference ξ.state ∂M) = -2 * ∫ ω, F ω ∂P := by
    rw [hCurrent.1, integral_congr_ae hlocal, integral_neg, integral_add hFI hTI, hTval]
    ring
  have hF_eq : (fun ω => ∑' ρ : jumpSetIntPlus P μ J O Ms Xb ω,
      (O.Bp ρ ω 0 (1, 0) - O.Bm ρ ω 0 (1, 0))) =ᵐ[P] F := by
    filter_upwards [hΩ] with ω hω
    have heS : S ω = jumpSetIntPlus P μ J O Ms Xb ω := by
      ext ρ
      simp only [S, mem_ofPred_eq, hω, true_and]
    dsimp only [F]
    rw [heS]
  have hflux : (∫ ξ, inner ℝ (V ξ) (toPlane (0, 1)) ∂M) =
      ∫ ω, ∑' ρ : jumpSetIntPlus P μ J O Ms Xb ω,
        (O.Bp ρ ω 0 (1, 0) - O.Bm ρ ω 0 (1, 0)) ∂P := by
    rw [hvel.2, integral_congr_ae hF_eq]
    linarith only [hcell.2, hCval]
  let Xint := palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R
  let Y : Config → Slope → ℤ → Vertex := fun ω ρ =>
    if h : ∃ y, IsIntSiteEnumeration μ C J t₀ (H₀ : ℝ) Xint ω ρ y then h.choose else fun _ => 0
  have hY : IsIntSiteData μ C J t₀ (H₀ : ℝ) Xint Y := by
    intro ω ρ y hy
    change (if h : ∃ y, IsIntSiteEnumeration μ C J t₀ (H₀ : ℝ) Xint ω ρ y then
      h.choose else fun _ => 0) = y
    rw [dite_eq_left (show ∃ y, IsIntSiteEnumeration μ C J t₀ (H₀ : ℝ) Xint ω ρ y from ⟨y, hy⟩)]
    exact JumpDivergeAux.orderedEnumeration_unique (Exists.choose_spec _) hy
  have hposI := (hF659 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    hX hR hQ₀ Xint rfl hY hpos).2.2
  have heflux : (fun ω => ∑' ρ : jumpSetIntPlus P μ J O Ms Xb ω,
      (O.Bp ρ ω 0 (1, 0) - O.Bm ρ ω 0 (1, 0))) =ᵐ[P]
      (fun ω => ∑' ρ : jumpSetIntPlus P μ J O Ms Xint ω,
        (O.Bp ρ ω 0 (1, 0) - O.Bm ρ ω 0 (1, 0))) := by
    filter_upwards [hXb.2.2.2.1] with ω hω
    rw [hω]
  refine ⟨hvel.1, hflux, ?_⟩
  rw [integral_congr_ae heflux]
  exact hposI

end AhlbergHoffman.A2.PartF
