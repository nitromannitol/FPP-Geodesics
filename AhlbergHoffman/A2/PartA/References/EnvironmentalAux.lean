/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.BasicAux
public import AhlbergHoffman.A2.PartA.References.EnvironmentalAuxMeasurable
public import AhlbergHoffman.A2.PartA.References.EnvironmentalAuxKernel
public import AhlbergHoffman.A2.PartA.Obligations.Compare

/-!
# Environmental families from stationary coalescing arrows

A conditional arrow draw over the environment gives a stationary joining. The comparison lemma (first claim)
identifies its two fields, and measurable selection of countable coordinate atoms then gives the
environmental version.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)
local notation "D" => (Z2 → Z2)

theorem exists_environmental_family_of_stationary_coalescing_arrows
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Config} [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Q : Measure Ω} {τ : Z2 → Ω → Ω} {π : Ω → Config}
    (hE : R418.IsStationaryExtension P Q τ π)
    {d : Ω → Z2 → Z2} (hd : ∀ x, Measurable fun w => d w x)
    (hcov : ∀ᵐ w ∂Q, ∀ z x, d (τ z w) x = d w (x + z))
    (hgeo : ∀ᵐ w ∂Q, ∀ x, arrowPath (d w) x ∈ rays (π w) x)
    (hcoal : ∀ᵐ w ∂Q, ∀ x y, Coalesce (arrowPath (d w) x) (arrowPath (d w) y))
    (r : Plane →L[ℝ] ℝ)
    (hslope : ∀ᵐ w ∂Q, BusemannLinearTo (π w) (arrowPath (d w) 0) r) :
    ∃ G : Config → Z2 → ℕ → Z2, IsCanonicalFamily P G r ∧
      ∀ᵐ w ∂Q, ∀ x, G (π w) x = arrowPath (d w) x := by
  have : IsProbabilityMeasure Q := hE.isProbabilityMeasure
  have hdm : Measurable d := measurable_pi_iff.mpr hd
  let κ : Kernel Config D := condDistrib d π Q
  let η : Kernel Ω D := κ.comap π hE.measurable_factor
  let J : Measure (Ω × D) := Q ⊗ₘ η
  let S : Z2 → Ω × D → Ω × D := fun z v => (τ z v.1, fun x => v.2 (x + z))
  have hfst : MeasurePreserving (Prod.fst : Ω × D → Ω) J Q :=
    ⟨measurable_fst, Measure.fst_compProd Q η⟩
  have hsample : MeasurePreserving (fun v : Ω × D => (π v.1, v.2)) J
      (Q.map fun w => (π w, d w)) := by
    refine ⟨(hE.measurable_factor.comp measurable_fst).prodMk measurable_snd, ?_⟩
    exact (map_compProd_fst Q κ hE.measurable_factor).trans
      (compProd_map_condDistrib hE.measurable_factor.aemeasurable hdm.aemeasurable)
  have hEJ : R418.IsStationaryExtension P J S (fun v => π v.1) := by
    refine ⟨?_, ?_, ?_, hE.measurePreserving_factor.comp hfst, ?_⟩
    · intro z
      have hshift : Measurable fun a : D => fun x => a (x + z) :=
        measurable_pi_iff.mpr fun x => measurable_pi_apply (x + z)
      exact measurePreserving_compProd_of_covariant (hE.measurePreserving_act z) hshift
        (condDistrib_covariant hE.measurable_factor hdm (hE.measurePreserving_act z)
          (Shape.shift z) hshift (hE.factor_act z)
          (hcov.mono fun w hw => funext (hw z)))
    · rintro ⟨w, a⟩
      change (τ 0 w, fun x => a (x + 0)) = (w, a)
      simp only [hE.act_zero, add_zero]
    · intro z q v
      change (τ (z + q) v.1, fun x => v.2 (x + (z + q))) =
        (τ z (τ q v.1), fun x => v.2 (x + z + q))
      rw [hE.act_add]
      simp only [add_assoc]
    · intro z v
      exact hE.factor_act z v.1
  have htransfer {p : Config × D → Prop} (hp : MeasurableSet {v | p v})
      (h : ∀ᵐ w ∂Q, p (π w, d w)) : ∀ᵐ v ∂J, p (π v.1, v.2) :=
    hsample.quasiMeasurePreserving.ae
      ((ae_map_iff (hE.measurable_factor.prodMk hdm).aemeasurable hp).mpr h)
  have hdA (x : Z2) : Measurable fun v : Ω × D => d v.1 x :=
    (hd x).comp measurable_fst
  have hdH (x : Z2) : Measurable fun v : Ω × D => v.2 x :=
    (measurable_pi_apply x).comp measurable_snd
  have hcovA : ∀ᵐ v ∂J, ∀ z x, d (S z v).1 x = d v.1 (x + z) :=
    hfst.quasiMeasurePreserving.ae hcov
  have hcovH : ∀ᵐ v ∂J, ∀ z x, (S z v).2 x = v.2 (x + z) :=
    Eventually.of_forall fun _ _ _ => rfl
  have hgeoH : ∀ᵐ v ∂J, ∀ x, arrowPath v.2 x ∈ rays (π v.1) x :=
    htransfer (measurableSet_arrow_rays measurable_fst
      (fun x => (measurable_pi_apply x).comp measurable_snd)) hgeo
  have hcoalH : ∀ᵐ v ∂J, ∀ x y, Coalesce (arrowPath v.2 x) (arrowPath v.2 y) :=
    htransfer (measurableSet_arrow_coalesces
      (fun x => (measurable_pi_apply x).comp measurable_snd)) hcoal
  have hslopeH : ∀ᵐ v ∂J, BusemannLinearTo (π v.1) (arrowPath v.2 0) r :=
    htransfer (measurableSet_arrow_busemannLinearTo measurable_fst
      (fun x => (measurable_pi_apply x).comp measurable_snd) r) hslope
  have heq := ae_arrowPath_eq_of_slope_eq hP hEJ hdA hdH hcovA hcovH
    (hfst.quasiMeasurePreserving.ae hgeo) hgeoH
    (hfst.quasiMeasurePreserving.ae hcoal) hcoalH r
    (hfst.quasiMeasurePreserving.ae hslope) hslopeH
  have hdraw : ∀ᵐ v ∂J, v.2 = d v.1 := by
    filter_upwards [heq] with v hv
    funext x
    have h := congrFun (hv x) 1
    change x + d v.1 x = x + v.2 x at h
    exact (add_left_cancel h).symm
  obtain ⟨F, hFm, hFeq⟩ := exists_measurable_of_conditional_draw_eq κ
    (Measure.ae_ae_of_ae_compProd hdraw)
  have hFd (x : Z2) : Measurable fun ω => F ω x :=
    (measurable_pi_apply x).comp hFm
  have hdescend {p : Config → Prop} (hp : MeasurableSet {ω | p ω})
      (h : ∀ᵐ w ∂Q, p (π w)) : ∀ᵐ ω ∂P, p ω := by
    rw [← hE.measurePreserving_factor.map_eq]
    exact (ae_map_iff hE.measurable_factor.aemeasurable hp).mpr h
  have hFgeo : ∀ᵐ ω ∂P, ∀ x, arrowPath (F ω) x ∈ rays ω x := by
    apply hdescend (measurableSet_arrow_rays measurable_id hFd)
    filter_upwards [hFeq, hgeo] with w he hg
    simpa only [he, id_eq] using hg
  have hFcoal : ∀ᵐ ω ∂P, ∀ x y, Coalesce (arrowPath (F ω) x) (arrowPath (F ω) y) := by
    apply hdescend (measurableSet_arrow_coalesces hFd)
    filter_upwards [hFeq, hcoal] with w he hc
    simpa only [he] using hc
  have hFslope : ∀ᵐ ω ∂P, BusemannLinearTo ω (arrowPath (F ω) 0) r := by
    apply hdescend (measurableSet_arrow_busemannLinearTo measurable_id hFd r)
    filter_upwards [hFeq, hslope] with w he hs
    simpa only [he, id_eq] using hs
  have hFcov : ∀ᵐ ω ∂P, ∀ z x, F (R418.envAct z ω) x = F ω (x + z) := by
    have hm : MeasurableSet {ω | ∀ z x, F (R418.envAct z ω) x = F ω (x + z)} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun z => MeasurableSet.iInter fun x =>
        measurableSet_eq_fun ((hFd x).comp (Shape.shift z).measurable) (hFd (x + z))
    apply hdescend hm
    filter_upwards [hFeq, hE.ae_forall_act hFeq, hcov] with w he hs hc z x
    rw [← hE.factor_act, hs z, he]
    exact hc z x
  refine ⟨fun ω => arrowPath (F ω), ⟨⟨?_, hFgeo, ?_, hFcoal⟩, hFslope⟩, ?_⟩
  · exact measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun k =>
      measurable_arrowPath hFd x k
  · filter_upwards [hFcov] with ω hw x z
    funext k
    rw [latticeShift_eq_shift]
    exact arrowPath_covariant (hw z) x k
  · filter_upwards [hFeq] with w hw x
    rw [hw]

end AhlbergHoffman.A2.PartA
