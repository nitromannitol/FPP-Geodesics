/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.VarParam
public import AhlbergHoffman.A2.PartF.Route.VarParamCovariance.DichotomySetupIntegral

/-!
# Composition of marked reparametrizations

At a good time, differentiate cocycle covariance
and reindex the edge sum. Integrate the resulting speed composition by change
of variables. The cocycle properties and the covariance of the one-sided data are extra statement inputs.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamCovarianceAux

/-- An increasing interval bijection sends the upper endpoint to the upper endpoint. -/
theorem upper_endpoint_of_bijOn {f : ℝ → ℝ} {L M : ℝ} (hL : 0 ≤ L)
    (hb : BijOn f (Icc 0 L) (Icc 0 M)) (hm : MonotoneOn f (Icc 0 L)) : f L = M := by
  have hLM := hb.mapsTo ⟨hL, le_rfl⟩
  have hM : 0 ≤ M := (hb.mapsTo ⟨le_rfl, hL⟩).1.trans (hb.mapsTo ⟨le_rfl, hL⟩).2
  obtain ⟨s, hs, he⟩ := hb.surjOn ⟨hM, le_rfl⟩
  exact le_antisymm hLM.2 (he ▸ hm hs ⟨hL, le_rfl⟩ hs.2)

/-- The edge derivative chain rule gives the shifted speed composition at every good time. -/
theorem mShift_comp_of_goodTime {D : MarkedVarData} {ω : Config} {ρ : Slope}
    {z : Vertex} {c t : ℝ} (hc : 0 < c)
    (hb : BijOn (rParam (D.lAt ρ) (D.bAt ρ) ω z)
      (Icc 0 (D.L ω ρ)) (Icc 0 (D.L (latticeShift z ω) ρ)))
    (hl : ∀ s ∈ Icc 0 (D.L ω ρ), ∀ v ∈ Icc 0 (D.L ω ρ), s ≤ v →
      c * (v - s) ≤ rParam (D.lAt ρ) (D.bAt ρ) ω z v - rParam (D.lAt ρ) (D.bAt ρ) ω z s)
    (hcov : ∀ v ∈ Icc 0 (D.L ω ρ), ∀ x y,
      D.b (latticeShift z ω) ρ (rParam (D.lAt ρ) (D.bAt ρ) ω z v) x y =
        D.b ω ρ v (x + z) (y + z))
    (ha : ∀ v ∈ Icc 0 (D.L ω ρ), Additive (D.b ω ρ v))
    (ht : t ∈ D.goodTimes ω ρ) (w : Vertex) :
    mShift (D.bAt ρ) (latticeShift z ω) w (rParam (D.lAt ρ) (D.bAt ρ) ω z t) *
      mShift (D.bAt ρ) ω z t = mShift (D.bAt ρ) ω (z + w) t := by
  have hmpos := mShift_pos_of_goodTime ht z
  have hder : ∀ e : EdgeIndex,
      deriv (fun v => edgeValue (D.b (latticeShift z ω) ρ v) e)
          (rParam (D.lAt ρ) (D.bAt ρ) ω z t) =
        deriv (fun v => edgeValue (D.b ω ρ v) (edgeAdd z e)) t *
          (mShift (D.bAt ρ) ω z t)⁻¹ := by
    intro e
    have hh := (hasDerivAt_shift_coordinate hc hb hl hcov ha ht e.1 (edgeHead e)).deriv
    simpa only [edgeValue, edgeAdd, Cur.edgeHead_shift] using hh
  have hterm : ∀ e : EdgeIndex,
      edgeCoeff (shiftEdge w e) *
        |deriv (fun v => edgeValue (D.b (latticeShift z ω) ρ v) e)
          (rParam (D.lAt ρ) (D.bAt ρ) ω z t)| * mShift (D.bAt ρ) ω z t =
      edgeCoeff (shiftEdge (z + w) (edgeAdd z e)) *
        |deriv (fun v => edgeValue (D.b ω ρ v) (edgeAdd z e)) t| := by
    intro e
    have hs : shiftEdge (z + w) (edgeAdd z e) = shiftEdge w e := by
      simp only [shiftEdge, edgeAdd, Prod.mk.injEq, and_true]
      abel
    rw [hder e, abs_mul, abs_inv, abs_of_pos hmpos, hs]
    field_simp
  change (∑' e : EdgeIndex, edgeCoeff (shiftEdge w e) *
    |deriv (fun v => edgeValue (D.b (latticeShift z ω) ρ v) e)
      (rParam (D.lAt ρ) (D.bAt ρ) ω z t)|) * _ = _
  rw [← tsum_mul_right, tsum_congr hterm]
  exact tsum_edgeAdd z (fun e => edgeCoeff (shiftEdge (z + w) e) *
    |deriv (fun v => edgeValue (D.b ω ρ v) e) t|)

end VarParamCovarianceAux

open VarParamCovarianceAux in
theorem Route.F720 (hF714 : Stmt.F714) (hF719 : Stmt.F719) (hF723 : Stmt.F723)
    (hF711 : Stmt.F711) (hF502 : Stmt.F502) : Stmt.F720 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms X D hD z w
  have hbshift := (hP.ergodic.1 z).quasiMeasurePreserving.ae
    (hF719 P hP hμ hQ hC hJ hO Ms X D hD w)
  filter_upwards [hF714 P hP hμ hQ hC hJ hO Ms X D hD,
    hF719 P hP hμ hQ hC hJ hO Ms X D hD z,
    hF719 P hP hμ hQ hC hJ hO Ms X D hD (z + w), hbshift,
    hF723 P hP hμ hQ hC hJ hO Ms X D hD z,
    hF711 P hP hμ hQ hC hJ hO Ms X D hD,
    hF502 P hP hμ hQ hC hJ hO, hD.length]
    with ω hgood hbil hbil3 hbil' hcov hadd hOcov hlength
  intro ρ hρ t ht
  have hρ' := mem_jumpSetIntPlus_shift_of_covariance
    (fun ρ hr x => (hOcov z ρ hr 0 x).1)
    (fun ρ hr x => (hOcov z ρ hr 0 x).2.1)
    (fun ρ hr x y => (hOcov z ρ hr x y).2.2.2.2.1)
    (fun ρ hr x y => (hOcov z ρ hr x y).2.2.2.2.2.1) hρ
  have hb := hbil ρ hρ
  have hc : 0 < ((2 : ℝ) ^ (z.1.natAbs + z.2.natAbs))⁻¹ := inv_pos.mpr (by positivity)
  have hl := fun s hs v hv hle => (hb.2.2 s hs v hv hle).1
  have hm : MonotoneOn (rParam (D.lAt ρ) (D.bAt ρ) ω z) (Icc 0 (D.L ω ρ)) := by
    intro s hs v hv hle
    have hh := hl s hs v hv hle
    have hnonneg := mul_nonneg hc.le (sub_nonneg.mpr hle)
    linarith only [hh, hnonneg]
  have hlen := upper_endpoint_of_bijOn (hlength ρ hρ).1 hb.2.1 hm
  by_cases hL : 0 < D.L ω ρ
  · have hae : ∀ᵐ v ∂volume.restrict (Ioo 0 (D.L ω ρ)), v ∈ D.goodTimes ω ρ := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      apply ae_iff.mpr
      convert (hgood ρ hρ).1 using 2
      ext v
      simp only [mem_ofPred_eq, Set.mem_sdiff, not_imp]
    have h4 := hae.mono fun v hv => mShift_comp_of_goodTime hc hb.2.1 hl (hcov ρ hρ)
      (fun v hv => (hadd ρ hρ v hv).1) hv w
    exact rParam_comp_of_speed_comp hL hc hb.1 (hbil' ρ hρ').1 (hbil3 ρ hρ).1 hb.2.1 hlen h4 ht
  · have ht0 : t = 0 := by linarith only [ht.1, ht.2, hL]
    subst t
    simp [rParam]

end AhlbergHoffman.A2.PartF
