/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpDiverge.TInt2Recurrence
public import AhlbergHoffman.A2.PartE.Route.AeInverse

/-!
# First returns under a.e. measurable transformations

The measurable first-return construction is transported across a.e. equality
of transformations and null measurable versions of the return set.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace JumpDivergeAux

/-- Changing a map and a return set on null sets changes its first return only a.e. -/
theorem ae_inducedMap_eq_mk {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → α} (hf : AEMeasurable f ν) (hmap : Measure.map f ν = ν)
    {U V : Set α} (hUV : U =ᵐ[ν] V) :
    PartE.inducedMap f U =ᵐ[ν] PartE.inducedMap (hf.mk f) V := by
  have hmk : MeasurePreserving (hf.mk f) ν ν :=
    ⟨hf.measurable_mk, (Measure.map_congr hf.ae_eq_mk).symm.trans hmap⟩
  have hmem : ∀ᵐ x ∂ν, ∀ n : ℕ, (hf.mk f)^[n] x ∈ U ↔ (hf.mk f)^[n] x ∈ V := by
    apply ae_all_iff.2
    intro n
    exact (hmk.iterate n).quasiMeasurePreserving.ae (hUV.mono fun _ h => Iff.of_eq h)
  filter_upwards [ae_iterate_eq_mk hf hmap, hmem] with x hx hm
  have hr : PartE.returnTime f U x = PartE.returnTime (hf.mk f) V x := by
    unfold PartE.returnTime
    congr 1
    ext n
    simp only [mem_ofPred_eq, hx n, hm n]
  change f^[PartE.returnTime f U x] x = (hf.mk f)^[PartE.returnTime (hf.mk f) V x] x
  rw [hr, hx]

/-- A finite conditional invariant measure gives the unnormalized restricted invariant measure. -/
theorem measurePreserving_restrict_of_cond {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] {f : α → α} {U : Set α}
    (hf : MeasurePreserving f (ν[|U]) (ν[|U])) :
    MeasurePreserving f (ν.restrict U) (ν.restrict U) := by
  by_cases hz : ν U = 0
  · rw [Measure.restrict_eq_zero.2 hz]
    exact ⟨hf.measurable, Measure.map_zero f⟩
  · have hscale : ν U • (ν[|U]) = ν.restrict U := by
      rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hz (measure_ne_top ν U), one_smul]
    simpa only [hscale] using hf.smul_measure (ν U)

/-- First returns preserve the restricted measure for maps that are inverse a.e. -/
theorem aemeasurable_inducedMap_pair {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] {f g : α → α}
    (hf : AEMeasurable f ν) (hg : AEMeasurable g ν)
    (hfm : Measure.map f ν = ν) (hgm : Measure.map g ν = ν)
    (hinv : ∀ᵐ x ∂ν, g (f x) = x ∧ f (g x) = x)
    {U : Set α} (hU : NullMeasurableSet U ν) :
    AEMeasurable (PartE.inducedMap f U) (ν.restrict U) ∧
      Measure.map (PartE.inducedMap f U) (ν.restrict U) = ν.restrict U ∧
    AEMeasurable (PartE.inducedBack g U) (ν.restrict U) ∧
      Measure.map (PartE.inducedBack g U) (ν.restrict U) = ν.restrict U := by
  let f' := hf.mk f
  let g' := hg.mk g
  let V := toMeasurable ν U
  have hV : MeasurableSet V := measurableSet_toMeasurable ν U
  have hUV : U =ᵐ[ν] V := hU.toMeasurable_ae_eq.symm
  have hres : ν.restrict U = ν.restrict V := Measure.restrict_congr_set hUV
  have hf' : MeasurePreserving f' ν ν :=
    ⟨hf.measurable_mk, (Measure.map_congr hf.ae_eq_mk).symm.trans hfm⟩
  have hg' : MeasurePreserving g' ν ν :=
    ⟨hg.measurable_mk, (Measure.map_congr hg.ae_eq_mk).symm.trans hgm⟩
  have hi' : ∀ᵐ x ∂ν, g' (f' x) = x ∧ f' (g' x) = x := by
    filter_upwards [hinv, hf.ae_eq_mk, hg.ae_eq_mk,
      hf'.quasiMeasurePreserving.ae hg.ae_eq_mk,
      hg'.quasiMeasurePreserving.ae hf.ae_eq_mk] with x hi hfx hgx hgf hfg
    change f x = f' x at hfx
    change g x = g' x at hgx
    exact ⟨hgf.symm.trans (by rw [← hfx]; exact hi.1),
      hfg.symm.trans (by rw [← hgx]; exact hi.2)⟩
  obtain ⟨_, _, _, hforward, hback, _⟩ := PartE.inducedMap_spec_of_aeInv hf' hg' hi' hV
  have hforward' := measurePreserving_restrict_of_cond hforward
  have hback' := measurePreserving_restrict_of_cond hback
  rw [← hres] at hforward' hback'
  have he : PartE.inducedMap f U =ᵐ[ν.restrict U] PartE.inducedMap f' V :=
    ae_restrict_of_ae (ae_inducedMap_eq_mk hf hfm hUV)
  have heback : PartE.inducedBack g U =ᵐ[ν.restrict U] PartE.inducedBack g' V :=
    ae_restrict_of_ae (ae_inducedMap_eq_mk hg hgm hUV)
  refine ⟨hforward'.aemeasurable.congr he.symm, ?_, hback'.aemeasurable.congr heback.symm, ?_⟩
  · exact (Measure.map_congr he).trans hforward'.map_eq
  · exact (Measure.map_congr heback).trans hback'.map_eq

end JumpDivergeAux

/-- Both first-return maps preserve the recurrent Palm measure. -/
theorem Route.F547 (hF512 : Stmt.F512) (hF513 : Stmt.F513)
    (hF544 : Stmt.F544) (hF871 : Stmt.F871) (hF506 : Stmt.F506) : Stmt.F547 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ hA X hX R hR Q₀ hQ₀ Y hY
  obtain ⟨hfin, hsupp, _, _, _, _, hac⟩ := hF506 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀
  let := hfin
  have lift_ae {p : Config → Prop} (h : ∀ᵐ ω ∂P, p ω) : ∀ᵐ z ∂Q₀, p z.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hac.ae_le h)
  have hinv : ∀ᵐ z ∂Q₀, R (siteShift X z) = z ∧ siteShift X (R z) = z := by
    filter_upwards [lift_ae hR, (show ∀ᵐ z ∂Q₀, z ∈ palmSpace μ C J t₀ (H₀ : ℝ)
      from ae_iff.2 hsupp)] with z hz hs
    exact hz z.2 hs
  obtain ⟨hT, hRm⟩ := hF512 P hP hμ hQ hC hJ hc H₀ hH₀ hA hX hR hQ₀
  obtain ⟨hTm, hRmap⟩ := hF513 P hP hμ hQ hC hJ hc H₀ hH₀ hA hX hR hQ₀
  have hrec := (hF544 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀).2.1
  obtain ⟨hm, hmap, hbm, hbmap⟩ :=
    JumpDivergeAux.aemeasurable_inducedMap_pair hT hRm hTm hRmap hinv hrec
  have hid := hF871 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hY
  have he : ∀ᵐ z ∂(Q₀.restrict (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R)),
      siteShift Y z = PartE.inducedMap (siteShift X) (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) z ∧
      (latticeShift (Y z.1 z.2 (-1)) z.1, z.2) =
        PartE.inducedBack R (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) z := by
    filter_upwards [ae_restrict_of_ae (lift_ae hid), ae_restrict_mem₀ hrec] with z hz hs
    exact hz z.2 hs
  exact ⟨hid, hm.congr (he.mono fun _ h => h.1.symm),
    (Measure.map_congr (he.mono fun _ h => h.1)).trans hmap,
    hbm.congr (he.mono fun _ h => h.2.symm),
    (Measure.map_congr (he.mono fun _ h => h.2)).trans hbmap⟩

end AhlbergHoffman.A2.PartF
