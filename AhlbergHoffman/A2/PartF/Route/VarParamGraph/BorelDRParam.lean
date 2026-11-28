/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamGraph.BorelDEvent
public import AhlbergHoffman.A2.PartF.Stmt.VarParamCovariance

/-!
# Measurability of `r_{ρ,z}(t)` and of the set of good times

The clamped speed `m_{ρ,z}` is jointly measurable, so its primitive
`r_{ρ,z}(t) = ∫_0^t m_{ρ,z}` is jointly measurable (Tonelli) and continuous in `t` (by the bi-Lipschitz property of the reparametrization). On the open
domain the three conditions defining the good times (differentiability of the coordinates, the
normalization `∑ c_e |∂_t b(e)| = 1`, and `r' = m`) are Borel by rational difference quotients.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace VarParamGraphAux

/-- The shifted speed computed from the clamped cocycles (equal to `mShift` on `(0, L)`). -/
noncomputable def mShiftC (D : MarkedVarData) (z : Vertex) (ω : Config) (ρ : Slope) (L r : ℝ) : ℝ :=
  ∑' e : EdgeIndex, edgeCoeff (shiftEdge z e) *
    |deriv (fun s => D.b ω ρ (clampTo L s) e.1 (edgeHead e)) r|

theorem mShiftC_eq {D : MarkedVarData} {z : Vertex} {ω : Config} {ρ : Slope} {L t : ℝ}
    (ht : t ∈ Ioo 0 L) : mShiftC D z ω ρ L t = mShift (D.bAt ρ) ω z t := by
  unfold mShiftC mShift
  refine tsum_congr fun e => ?_
  rw [deriv_clamp_eq ht (fun s => D.b ω ρ s e.1 (edgeHead e))]
  rfl

/-- On `[0, L]`, `r_{ρ,z}(t)` is the integral of the clamped speed. -/
theorem rParam_eq_integral {D : MarkedVarData} {z : Vertex} {ω : Config} {ρ : Slope} {L t : ℝ}
    (ht : t ∈ Icc 0 L) :
    rParam (D.lAt ρ) (D.bAt ρ) ω z t = ∫ r in Ioc 0 t, mShiftC D z ω ρ L r := by
  unfold rParam
  rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  exact (mShiftC_eq ⟨hr.1, hr.2.trans_le ht.2⟩).symm

/-- A nondecreasing function with a Lipschitz upper bound is continuous. -/
theorem continuousOn_of_two_sided {f : ℝ → ℝ} {a b K : ℝ} (hK : 0 ≤ K)
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → 0 ≤ f t - f s ∧ f t - f s ≤ K * (t - s)) :
    ContinuousOn f (Icc a b) := by
  have hl : LipschitzOnWith K.toNNReal f (Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK]
    rcases le_total x y with hxy | hxy
    · obtain ⟨h1, h2⟩ := h x hx y hy hxy
      rw [abs_sub_comm, abs_of_nonneg h1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
      exact h2
    · obtain ⟨h1, h2⟩ := h y hy x hx hxy
      rw [abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.2 hxy)]
      exact h2
  exact hl.continuousOn

end VarParamGraphAux

theorem Route.F743 (hF711 : Stmt.F711) (hF719 : Stmt.F719) (hF739 : Stmt.F739) : Stmt.F743 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint hXm D hD
  obtain ⟨E, hmE, hfE, -, hS, hgood, hcont, hb⟩ :=
    VarParamGraphAux.exists_marked_dom hF711 hF739
      (fun ω => ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ z : Vertex,
        ContinuousOn (fun t => rParam (D.lAt ρ) (D.bAt ρ) ω z t) (Icc 0 (D.L ω ρ)))
      P hP hμ hQ hC hJ hO Ms Xint hXm D hD (by
        filter_upwards [ae_all_iff.2 fun z => hF719 P hP hμ hQ hC hJ hO Ms Xint D hD z] with
          ω h ρ hρ z
        refine VarParamGraphAux.continuousOn_of_two_sided
          (K := (2 : ℝ) ^ (z.1.natAbs + z.2.natAbs)) (by positivity) fun s hs t ht hst => ?_
        obtain ⟨h1, h2⟩ := (h z ρ hρ).2.2 s hs t ht hst
        exact ⟨le_trans (mul_nonneg (by positivity) (sub_nonneg.2 hst)) h1, h2⟩)
  have hL0 : ∀ ω ∈ E, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, 0 ≤ D.L ω ρ :=
    fun ω hω ρ hρ => (hgood ω hω ρ hρ).1
  have hL := VarParamGraphAux.measurable_length_of_dom hS hL0
  have hd := VarParamGraphAux.measurable_deriv_cocycle hL hgood hb
  have hm (z : Vertex) : Measurable (fun p : VarParamGraphAux.UDom E
      (jumpSetIntPlus P μ J O Ms Xint) × ℝ =>
      VarParamGraphAux.mShiftC D z p.1.1.1 p.1.1.2 (D.L p.1.1.1 p.1.1.2) p.2) := by
    have h : Measurable (fun p : VarParamGraphAux.UDom E (jumpSetIntPlus P μ J O Ms Xint) × ℝ =>
        ∑' e : EdgeIndex, edgeCoeff (shiftEdge z e) *
          |deriv (fun s => D.b p.1.1.1 p.1.1.2 (VarParamGraphAux.clampTo (D.L p.1.1.1 p.1.1.2) s)
            e.1 (edgeHead e)) p.2|) :=
      PartB.CornerFlux.Marked.measurable_tsum_nonneg
        (fun e => (continuous_abs.measurable.comp (hd e.1 (edgeHead e))).const_mul _)
        (fun e a => mul_nonneg (edgeCoeff_pos _).le (abs_nonneg _))
    exact h
  have hr (z : Vertex) : Measurable (fun q : VarParamGraphAux.KDom E
      (jumpSetIntPlus P μ J O Ms Xint) D => rParam (D.lAt q.1.2.1) (D.bAt q.1.2.1) q.1.1 z q.1.2.2) := by
    have h := PartB.CornerFlux.Marked.measurable_setIntegral_Ioc
      (α := VarParamGraphAux.KDom E (jumpSetIntPlus P μ J O Ms Xint) D)
      (G := fun p => VarParamGraphAux.mShiftC D z p.1.1.1 p.1.1.2.1 (D.L p.1.1.1 p.1.1.2.1) p.2)
      (lo := fun _ => (0 : ℝ)) (hi := fun q => q.1.2.2)
      ((hm z).comp ((VarParamGraphAux.measurable_KDom_proj.comp measurable_fst).prodMk
        measurable_snd))
      measurable_const (measurable_snd.comp (measurable_snd.comp measurable_subtype_coe))
    convert h using 1
    funext q
    exact VarParamGraphAux.rParam_eq_integral q.2.2.2
  have hR (z : Vertex) : Measurable (fun p : VarParamGraphAux.UDom E
      (jumpSetIntPlus P μ J O Ms Xint) × ℝ =>
      rParam (D.lAt p.1.1.2) (D.bAt p.1.1.2) p.1.1.1 z
        (VarParamGraphAux.clampTo (D.L p.1.1.1 p.1.1.2) p.2)) :=
    VarParamGraphAux.measurable_clamp_of_KDom hL hL0 (hr z)
      (F := fun u t => rParam (D.lAt u.1.2) (D.bAt u.1.2) u.1.1 z t) fun _ _ _ => rfl
  have hRc (z : Vertex) (u : VarParamGraphAux.UDom E (jumpSetIntPlus P μ J O Ms Xint)) :
      Continuous (fun r => rParam (D.lAt u.1.2) (D.bAt u.1.2) u.1.1 z
        (VarParamGraphAux.clampTo (D.L u.1.1 u.1.2) r)) :=
    VarParamGraphAux.continuous_clamp_comp (hL0 _ u.2.1 _ u.2.2) (hcont _ u.2.1 _ u.2.2 z)
  have hDa (e : EdgeIndex) : MeasurableSet {p : VarParamGraphAux.UDom E
      (jumpSetIntPlus P μ J O Ms Xint) × ℝ | DifferentiableAt ℝ (fun r => D.b p.1.1.1 p.1.1.2
        (VarParamGraphAux.clampTo (D.L p.1.1.1 p.1.1.2) r) e.1 (edgeHead e)) p.2} :=
    VarParamGraphAux.measurableSet_differentiableAt
      (f := fun u r => D.b u.1.1 u.1.2 (VarParamGraphAux.clampTo (D.L u.1.1 u.1.2) r) e.1
        (edgeHead e))
      (VarParamGraphAux.measurable_cocycle_clamp hL hgood hb e.1 (edgeHead e))
      fun u => VarParamGraphAux.continuous_cocycle_clamp hgood u e.1 (edgeHead e)
  have hDb : MeasurableSet {p : VarParamGraphAux.UDom E (jumpSetIntPlus P μ J O Ms Xint) × ℝ |
      VarParamGraphAux.mShiftC D 0 p.1.1.1 p.1.1.2 (D.L p.1.1.1 p.1.1.2) p.2 = 1} :=
    measurableSet_eq_fun (hm 0) measurable_const
  have hDc (z : Vertex) : MeasurableSet {p : VarParamGraphAux.UDom E
      (jumpSetIntPlus P μ J O Ms Xint) × ℝ | HasDerivAt (fun r => rParam (D.lAt p.1.1.2)
        (D.bAt p.1.1.2) p.1.1.1 z (VarParamGraphAux.clampTo (D.L p.1.1.1 p.1.1.2) r))
        (VarParamGraphAux.mShiftC D z p.1.1.1 p.1.1.2 (D.L p.1.1.1 p.1.1.2) p.2) p.2} :=
    VarParamGraphAux.measurableSet_hasDerivAt
      (f := fun u r => rParam (D.lAt u.1.2) (D.bAt u.1.2) u.1.1 z
        (VarParamGraphAux.clampTo (D.L u.1.1 u.1.2) r)) (hR z) (hRc z) (hm z)
  obtain ⟨G, hG, hmemG⟩ : ∃ G : Set (VarParamGraphAux.UDom E (jumpSetIntPlus P μ J O Ms Xint) × ℝ),
      MeasurableSet G ∧ ∀ p, p ∈ G ↔
        ((∀ e : EdgeIndex, DifferentiableAt ℝ (fun r => D.b p.1.1.1 p.1.1.2
          (VarParamGraphAux.clampTo (D.L p.1.1.1 p.1.1.2) r) e.1 (edgeHead e)) p.2) ∧
        VarParamGraphAux.mShiftC D 0 p.1.1.1 p.1.1.2 (D.L p.1.1.1 p.1.1.2) p.2 = 1 ∧
        ∀ z : Vertex, HasDerivAt (fun r => rParam (D.lAt p.1.1.2) (D.bAt p.1.1.2) p.1.1.1 z
          (VarParamGraphAux.clampTo (D.L p.1.1.1 p.1.1.2) r))
          (VarParamGraphAux.mShiftC D z p.1.1.1 p.1.1.2 (D.L p.1.1.1 p.1.1.2) p.2) p.2) :=
    ⟨(⋂ e : EdgeIndex, {p | DifferentiableAt ℝ (fun r => D.b p.1.1.1 p.1.1.2
          (VarParamGraphAux.clampTo (D.L p.1.1.1 p.1.1.2) r) e.1 (edgeHead e)) p.2}) ∩
        {p | VarParamGraphAux.mShiftC D 0 p.1.1.1 p.1.1.2 (D.L p.1.1.1 p.1.1.2) p.2 = 1} ∩
        ⋂ z : Vertex, {p | HasDerivAt (fun r => rParam (D.lAt p.1.1.2) (D.bAt p.1.1.2) p.1.1.1 z
          (VarParamGraphAux.clampTo (D.L p.1.1.1 p.1.1.2) r))
          (VarParamGraphAux.mShiftC D z p.1.1.1 p.1.1.2 (D.L p.1.1.1 p.1.1.2) p.2) p.2},
      ((MeasurableSet.iInter hDa).inter hDb).inter (MeasurableSet.iInter hDc), fun p => by
        simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
        tauto⟩
  have hV := VarParamGraphAux.measurableSet_VDom_set hS hL
  refine ⟨E, hmE, hfE, hS, hV, fun z => hr z, ?_⟩
  have h := VarParamGraphAux.measurableSet_inter_subtype hV
    (R := fun q : Config × Slope × ℝ => q.2.2 ∈ D.goodTimes q.1 q.2.1) (by
      convert hG.preimage VarParamGraphAux.measurable_VDom_proj using 1
      ext a
      have ht : a.1.2.2 ∈ Ioo 0 (D.L a.1.1 a.1.2.1) := ⟨a.2.2.2.1, a.2.2.2.2⟩
      have hsum : VarParamGraphAux.mShiftC D 0 a.1.1 a.1.2.1 (D.L a.1.1 a.1.2.1) a.1.2.2 =
          ∑' e : EdgeIndex, edgeCoeff e *
            |deriv (fun r => edgeValue (D.b a.1.1 a.1.2.1 r) e) a.1.2.2| := by
        rw [VarParamGraphAux.mShiftC_eq ht]
        unfold mShift
        refine tsum_congr fun e => ?_
        have hse : shiftEdge 0 e = e := by simp [shiftEdge]
        rw [hse]
      show a.1.2.2 ∈ D.goodTimes a.1.1 a.1.2.1 ↔ _ ∈ G
      rw [hmemG]
      dsimp only [VarParamGraphAux.VDom.proj]
      constructor
      · rintro ⟨-, h1, h2, h3⟩
        refine ⟨fun e => ?_, hsum.trans h2, fun z => ?_⟩
        · exact (VarParamGraphAux.differentiableAt_clamp_iff ht
            (fun r => D.b a.1.1 a.1.2.1 r e.1 (edgeHead e))).2 (h1 e)
        · rw [VarParamGraphAux.mShiftC_eq ht]
          exact (VarParamGraphAux.hasDerivAt_clamp_iff ht
            (fun r => rParam (D.lAt a.1.2.1) (D.bAt a.1.2.1) a.1.1 z r)).2 (h3 z)
      · rintro ⟨h1, h2, h3⟩
        refine ⟨ht, fun e => ?_, hsum.symm.trans h2, fun z => ?_⟩
        · exact (VarParamGraphAux.differentiableAt_clamp_iff ht
            (fun r => D.b a.1.1 a.1.2.1 r e.1 (edgeHead e))).1 (h1 e)
        · have := h3 z
          rw [VarParamGraphAux.mShiftC_eq ht] at this
          exact (VarParamGraphAux.hasDerivAt_clamp_iff ht
            (fun r => rParam (D.lAt a.1.2.1) (D.bAt a.1.2.1) a.1.1 z r)).1 this)
  convert h using 1
  ext q
  constructor
  · rintro ⟨he, hj, h0, hl, hg⟩
    exact ⟨⟨he, hj, h0, hl⟩, hg⟩
  · rintro ⟨⟨he, hj, h0, hl⟩, hg⟩
    exact ⟨he, hj, h0, hl, hg⟩

end AhlbergHoffman.A2.PartF
