/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.LimitsExist
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.FiniteVariation
public import AhlbergHoffman.A2.PartA.Obligations.Variation
public import AhlbergHoffman.A2.PartB.GapSetAux.B10Order

/-!
# One-sided cocycle limits from bounded variation

Parameterize the net by minus its chart
coordinate, apply the cyclic variation inequality, and take one-sided limits.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace OneSidedLimitsAux

 theorem chart_r_injOn_for_limits (hF230 : Stmt.F230) {μ : PlaneNorm} {Q : Set Slope} {J : Chart}
    (hJ : IsChartArc μ Q J) : InjOn Chart.r (J.arc μ) := by
  intro a ha b hb he
  have hl := hJ.2.2.2.1
  have hc := hJ.2.2.2.2.2
  apply PartA.slopeAngle_injective (q := J.ρl) ha.1 hb.1
  rcases lt_trichotomy (PartA.slopeAngle J.ρl a) (PartA.slopeAngle J.ρl b) with h | h | h
  · exact False.elim ((ne_of_lt ((chart_r_lt_iff_angle hF230 hl hc hb ha).mpr h)) he.symm)
  · exact h
  · exact False.elim ((ne_of_lt ((chart_r_lt_iff_angle hF230 hl hc ha hb).mpr h)) he)

 theorem endsCCW_of_cut_chain {E R a b : Ray}
    (hER : PartD.EndsLT E E R) (hRa : PartD.EndsLE E R a) (hab : PartD.EndsLT E a b) :
    EndsCCW E a b := by
  rcases hab with ⟨ha, -⟩ | h
  · exact False.elim (hER.not_endsLE (hRa.trans (Or.inl ha)))
  · exact h

end OneSidedLimitsAux

open OneSidedLimitsAux in
 theorem Route.F216 (hF210 : Stmt.F210) (hF230 : Stmt.F230) : Stmt.F216 := by
  intro P _ hP μ hμ Q hQ C hC J hJ
  classical
  have hB : ∀ᵐ ω ∂P, ∀ q ∈ Q, ∀ x, IsBusemann ω (C.G q ω x) (C.B q ω) :=
    (ae_ball_iff hQ.2.1).mpr fun q hq => (hC q (hQ.1 hq)).2
  filter_upwards [ae_isMetricConfig P hP, ae_canon_rays_net_for_limits hQ hC, hB,
    hF210 P hP hμ hQ hC hJ.isChartArc] with ω hω hg hb hchain
  intro ρ hρ x y
  let U := Q ∩ J.arc μ
  let S := (fun q => -Chart.r q) '' U
  let s (t : ℝ) : Slope := if ht : t ∈ S then ht.choose else 0
  have hs (t : ℝ) (ht : t ∈ S) : s t ∈ U ∧ -Chart.r (s t) = t := by
    simp only [s, dite_eq_left ht]
    exact ht.choose_spec
  have hsq (q : Slope) (hq : q ∈ U) : s (-Chart.r q) = q := by
    have hh := hs (-Chart.r q) (mem_image_of_mem _ hq)
    exact chart_r_injOn_for_limits hF230 hJ.isChartArc hh.1.2 hq.2 (neg_injective hh.2)
  have horder (a : Slope) (ha : a ∈ U) (b : Slope) (hb' : b ∈ U)
      (hab : Chart.r a < Chart.r b) :
      EndsCCW (C.G J.rStar ω 0) (C.G b ω 0) (C.G a ω 0) ∧
      EndsCCW (C.G J.rStar ω 0) (C.G (-b) ω 0) (C.G (-a) ω 0) := by
    have h := hchain 0 a ha b hb' hab
    refine ⟨endsCCW_of_cut_chain h.1 h.2.1 h.2.2.1, ?_⟩
    apply endsCCW_of_cut_chain h.1 ?_ h.2.2.2.2.2.2.1
    exact h.2.1.trans (h.2.2.1.endsLE.trans
      (h.2.2.2.1.trans (h.2.2.2.2.1.endsLE.trans h.2.2.2.2.2.1)))
  have hvar (neg : Bool) :
      BoundedVariationOn (fun t => C.B (if neg then -(s t) else s t) ω x y) S := by
    have hbound := eVariationOn_le_of_finiteCyclicVariation
      (PartA.sum_abs_busemann_sub_le hω)
      (s := S) (g := fun t => C.G (if neg then -(s t) else s t) ω 0)
      (B := fun t => C.B (if neg then -(s t) else s t) ω)
      (fun t ht => by
        have hq : (if neg then -(s t) else s t) ∈ Q := by
          cases neg
          · exact (hs t ht).1.1
          · exact net_neg_closed_for_limits hQ (hs t ht).1.1
        simpa only [(hg _ hq 0).1] using hg _ hq 0)
      (by
        intro a ha b hb' c hc hab hbc
        have hba : Chart.r (s b) < Chart.r (s a) := by
          have hsa := (hs a ha).2
          have hsb := (hs b hb').2
          linarith
        have hcb : Chart.r (s c) < Chart.r (s b) := by
          have hsb := (hs b hb').2
          have hsc := (hs c hc).2
          linarith
        have hab' := horder (s b) (hs b hb').1 (s a) (hs a ha).1 hba
        have hbc' := horder (s c) (hs c hc).1 (s b) (hs b hb').1 hcb
        cases neg
        · exact PartB.B10.inner hab'.1 hbc'.1
        · exact PartB.B10.inner hab'.2 hbc'.2)
      (fun t ht => by
        have hq : (if neg then -(s t) else s t) ∈ Q := by
          cases neg
          · exact (hs t ht).1.1
          · exact net_neg_closed_for_limits hQ (hs t ht).1.1
        exact hb _ hq 0) x y
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  have hUright : ∀ᶠ q in rightFilter μ Q J ρ, q ∈ U ∧ Chart.r ρ < Chart.r q := by
    exact ((eventually_principal.mpr (fun q hq => hq)).filter_mono inf_le_right).and
      ((tendsto_comap.mono_left inf_le_left).eventually self_mem_nhdsWithin)
  have hUleft : ∀ᶠ q in leftFilter μ Q J ρ, q ∈ U ∧ Chart.r q < Chart.r ρ := by
    exact ((eventually_principal.mpr (fun q hq => hq)).filter_mono inf_le_right).and
      ((tendsto_comap.mono_left inf_le_left).eventually self_mem_nhdsWithin)
  have hright (neg : Bool) : ∃ b : ℝ,
      Tendsto (fun q => C.B (if neg then -q else q) ω x y) (rightFilter μ Q J ρ) (𝓝 b) := by
    obtain ⟨b, hb'⟩ := (hvar neg).exists_tendsto_left (-Chart.r ρ)
    refine ⟨b, (hb'.comp (f := fun q : Slope => -Chart.r q) ?_).congr' ?_⟩
    · apply tendsto_nhdsWithin_iff.mpr
      exact ⟨tendsto_chart_r_right.neg, hUright.mono fun q hq =>
        ⟨mem_image_of_mem _ hq.1, neg_lt_neg hq.2⟩⟩
    · exact hUright.mono fun q hq => by simp only [Function.comp_apply, hsq q hq.1]
  have hleft (neg : Bool) : ∃ b : ℝ,
      Tendsto (fun q => C.B (if neg then -q else q) ω x y) (leftFilter μ Q J ρ) (𝓝 b) := by
    obtain ⟨b, hb'⟩ := (hvar neg).exists_tendsto_right (-Chart.r ρ)
    refine ⟨b, (hb'.comp (f := fun q : Slope => -Chart.r q) ?_).congr' ?_⟩
    · apply tendsto_nhdsWithin_iff.mpr
      exact ⟨tendsto_chart_r_left.neg, hUleft.mono fun q hq =>
        ⟨mem_image_of_mem _ hq.1, neg_lt_neg hq.2⟩⟩
    · exact hUleft.mono fun q hq => by simp only [Function.comp_apply, hsq q hq.1]
  exact ⟨fun _ => ⟨hright false, hright true⟩, fun _ => ⟨hleft false, hleft true⟩⟩

end AhlbergHoffman.A2.PartF
