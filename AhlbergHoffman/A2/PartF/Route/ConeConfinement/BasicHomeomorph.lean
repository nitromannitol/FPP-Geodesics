/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.ConeConfinement.BasicOrder
public import AhlbergHoffman.A2.PartC.Barrier.GapEndpoints
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The horizontal coordinate homeomorphism

Parametrize the closed supporting arc by its
normal angle. Its continuous horizontal image is an interval, with endpoints
and bounds supplied by the strict monotonicity of the horizontal chart. Compactness makes the continuous bijection a
homeomorphism.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartA PartC.Barrier PartC.InnerCone

namespace ConeConfinementAux

theorem chart_arc_compact_preconnected {μ : PlaneNorm} {J : Chart}
    (hl : IsSupporting μ J.ρl) (hr : IsSupporting μ J.ρr) :
    IsCompact (J.arc μ) ∧ IsPreconnected (J.arc μ) := by
  by_cases he : J.ρl = J.ρr
  · have heq : J.arc μ = {J.ρl} := by
      ext r
      constructor
      · rintro ⟨-, h | h | h⟩
        · exact h
        · exact h.trans he.symm
        · have hn := (slopeCCW_pairwise_ne h).2.2
          exact False.elim (hn he.symm)
      · intro h
        have heq : r = J.ρl := h
        exact ⟨heq ▸ hl, Or.inl heq⟩
    rw [heq]
    exact ⟨isCompact_singleton, isPreconnected_singleton⟩
  let a : {r : Slope | IsSupporting μ r} := ⟨J.ρr, hr⟩
  let b : {r : Slope | IsSupporting μ r} := ⟨J.ρl, hl⟩
  let f : ℝ → Slope := fun t => (supportArc μ a b t).1
  have hf : Continuous f := continuous_subtype_val.comp (continuous_supportArc μ a b)
  have hab : a ≠ b := fun h => he (congrArg Subtype.val h).symm
  have heq : J.arc μ = f '' Icc 0 1 := by
    apply Subset.antisymm
    · intro r h
      rcases h.2 with hrl | hrr | ho
      · refine ⟨1, by norm_num, ?_⟩
        simpa only [f, supportArc_one] using hrl.symm
      · refine ⟨0, by norm_num, ?_⟩
        simpa only [f, supportArc_zero] using hrr.symm
      · let e := supportingCircle μ
        let c : {r : Slope | IsSupporting μ r} := ⟨r, h.1⟩
        let d := Circle.angleDiff (e a) (e b)
        let q := Circle.angleDiff (e a) (e c)
        have hqd : 0 < q ∧ q < d :=
          argCCW_iff_angleDiff.mp ((supportingCircle_slopeCCW_iff μ a c b).mpr ho)
        have hd : 0 < d := hqd.1.trans hqd.2
        refine ⟨q / d, ⟨(div_pos hqd.1 hd).le, (div_lt_one hd).mpr hqd.2 |>.le⟩, ?_⟩
        change (e.symm (Circle.exp ((q / d) * d) * e a)).1 = r
        rw [div_mul_cancel₀ q hd.ne']
        change (e.symm (Circle.exp (Circle.angleDiff (e a) (e c)) * e a)).1 = r
        rw [Circle.exp_angleDiff_mul, e.symm_apply_apply]
    · rintro r ⟨t, ht, rfl⟩
      by_cases h0 : t = 0
      · subst t
        exact ⟨(supportArc μ a b 0).2, Or.inr (Or.inl (congrArg Subtype.val (supportArc_zero μ a b)))⟩
      by_cases h1 : t = 1
      · subst t
        exact ⟨(supportArc μ a b 1).2, Or.inl (congrArg Subtype.val (supportArc_one μ a b))⟩
      exact ⟨(supportArc μ a b t).2, Or.inr (Or.inr
        (slopeCCW_supportArc μ a b hab ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩))⟩
  rw [heq]
  exact ⟨isCompact_Icc.image hf, isPreconnected_Icc.image f hf.continuousOn⟩

theorem continuous_chart_r : Continuous Chart.r := by
  unfold Chart.r
  fun_prop

theorem chart_r_mem_Icc (hF230 : Stmt.F230) {μ : PlaneNorm} {J : Chart}
    (hl : IsSupporting μ J.ρl) (hr : IsSupporting μ J.ρr) (hc : J.C1 μ)
    {r : Slope} (h : r ∈ J.arc μ) : Chart.r r ∈ Icc (Chart.r J.ρl) (Chart.r J.ρr) := by
  have hla : J.ρl ∈ J.arc μ := ⟨hl, Or.inl rfl⟩
  have hra : J.ρr ∈ J.arc μ := ⟨hr, Or.inr (Or.inl rfl)⟩
  constructor
  · by_cases he : r = J.ρl
    · simp [he]
    · exact (hF230 hc _ hla _ h (Or.inl ⟨rfl, he⟩)).le
  · by_cases he : r = J.ρr
    · simp [he]
    rcases h.2 with heL | heR | ho
    · exact (hF230 hc r h _ hra
        (Or.inl ⟨heL, fun he' => he (heL.trans he'.symm)⟩)).le
    · exact False.elim (he heR)
    · exact (hF230 hc r h _ hra (Or.inr ho)).le

end ConeConfinementAux

theorem Route.F231 (hF230 : Stmt.F230) : Stmt.F231 := by
  intro μ J hl hr hc
  have hla : J.ρl ∈ J.arc μ := ⟨hl, Or.inl rfl⟩
  have hra : J.ρr ∈ J.arc μ := ⟨hr, Or.inr (Or.inl rfl)⟩
  obtain ⟨hcompact, hconn⟩ := ConeConfinementAux.chart_arc_compact_preconnected hl hr
  let f : J.arc μ → Icc (Chart.r J.ρl) (Chart.r J.ρr) := fun r =>
    ⟨Chart.r r.1, ConeConfinementAux.chart_r_mem_Icc hF230 hl hr hc r.2⟩
  have hf : Continuous f :=
    (ConeConfinementAux.continuous_chart_r.comp continuous_subtype_val).subtype_mk _
  have hinj : Function.Injective f := by
    intro r s he
    apply Subtype.ext
    exact ConeConfinementAux.eq_of_chart_r_eq r.2.1 s.2.1
      (fun u hu => ConeConfinementAux.contact_vertical_pos hc r.2 hu)
      (fun u hu => ConeConfinementAux.contact_vertical_pos hc s.2 hu)
      (congrArg Subtype.val he)
  have hsurj : Function.Surjective f := by
    intro y
    have himage := hconn.image Chart.r ConeConfinementAux.continuous_chart_r.continuousOn
    obtain ⟨r, hr, he⟩ := himage.Icc_subset ⟨J.ρl, hla, rfl⟩ ⟨J.ρr, hra, rfl⟩ y.2
    exact ⟨⟨r, hr⟩, Subtype.ext he⟩
  have : CompactSpace (J.arc μ) := isCompact_iff_compactSpace.mp hcompact
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) hf, fun _ => rfl⟩

end AhlbergHoffman.A2.PartF
