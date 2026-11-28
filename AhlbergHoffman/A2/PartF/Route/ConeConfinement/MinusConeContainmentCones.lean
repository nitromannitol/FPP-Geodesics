/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.ConeConfinement.MinusConeContainment

/-!
# Cone confinement from wedge confinement

The strict endpoint chain
provides the exterior reference ends. Compose ray containment in the wedge
with wedge containment in the cone, on one common event of full probability.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace ConeConfinementAux

/-- Four strictly ordered nonminimal ends supply both exterior references. -/
theorem exterior_ends_of_four_cutLT {E a b c d : Ray}
    (ha : ¬ Coalesce a E) (hab : PartD.EndsLT E a b)
    (hbc : PartD.EndsLT E b c) (hcd : PartD.EndsLT E c d) :
    EndsCCW b d a ∧ EndsCCW d b c := by
  have hb := NonCoalescenceAux.not_coalesce_of_endsLT hab
  have hc := NonCoalescenceAux.not_coalesce_of_endsLT hbc
  have hab' := NonCoalescenceAux.endsCCW_of_endsLT hab ha
  have hbc' := NonCoalescenceAux.endsCCW_of_endsLT hbc hb
  have hcd' := NonCoalescenceAux.endsCCW_of_endsLT hcd hc
  have hbd := NonCoalescenceAux.endsCCW_of_endsLT
    (PartD.EndsLE.trans_endsLT hbc.endsLE hcd) hb
  exact ⟨(PartB.B10.inner hab' hbd).rotate, (PartB.B10.inner hbc' hcd').rotate.rotate⟩

end ConeConfinementAux

theorem Route.F238 (hF234 : Stmt.F234) (hF236 : Stmt.F236)
    (hF210 : Stmt.F210) (hF230 : Stmt.F230) : Stmt.F238 := by
  intro P _ hP μ hμ Q hQ C hC J hJ
  have hj := hJ.isChartArc
  have hl : J.ρl ∈ J.arc μ := ⟨hj.2.2.2.1, Or.inl rfl⟩
  have hr : J.ρr ∈ J.arc μ := ⟨hj.2.2.2.2.1, Or.inr (Or.inl rfl)⟩
  have hlt := hF230 hj.2.2.2.2.2 _ hl _ hr (Or.inl ⟨rfl, hj.2.2.1.symm⟩)
  filter_upwards [hF234 P hP hμ hQ hC hJ, hF236 P hP hμ hQ hC hJ,
    hF210 P hP hμ hQ hC hj, ae_isMetricConfig P hP,
    (hC _ (hQ.1 hj.1)).1.1.2.1,
    (hC _ (hQ.1 hj.2.1)).1.1.2.1,
    (hC _ (hQ.1 (ConeConfinementAux.neg_mem_slopeNet hQ hj.1))).1.1.2.1]
    with ω h234 h236 hchain hm hlray hrray hnlray
  intro z H hH g hg ρ hρ hlin k
  have hc := hchain z _ ⟨hj.1, hl⟩ _ ⟨hj.2.1, hr⟩ hlt
  have ha := NonCoalescenceAux.not_coalesce_of_endsLT hc.1
  have hext := (ConeConfinementAux.exterior_ends_of_four_cutLT ha hc.2.2.1
    hc.2.2.2.2.1 hc.2.2.2.2.2.2.1).1
  exact h236 z H hH hm (hrray z) (hlray z) (hnlray z) (Or.inr hext)
    ((h234 z g hg ρ hρ hlin).2 hm (hrray z) (hlray z) (hnlray z) (Or.inr hext) k)

theorem Route.F239 (hF235 : Stmt.F235) (hF237 : Stmt.F237)
    (hF210 : Stmt.F210) (hF230 : Stmt.F230) : Stmt.F239 := by
  intro P _ hP μ hμ Q hQ C hC J hJ
  have hj := hJ.isChartArc
  have hl : J.ρl ∈ J.arc μ := ⟨hj.2.2.2.1, Or.inl rfl⟩
  have hr : J.ρr ∈ J.arc μ := ⟨hj.2.2.2.2.1, Or.inr (Or.inl rfl)⟩
  have hlt := hF230 hj.2.2.2.2.2 _ hl _ hr (Or.inl ⟨rfl, hj.2.2.1.symm⟩)
  filter_upwards [hF235 P hP hμ hQ hC hJ, hF237 P hP hμ hQ hC hJ,
    hF210 P hP hμ hQ hC hj, ae_isMetricConfig P hP,
    (hC _ (hQ.1 hj.1)).1.1.2.1,
    (hC _ (hQ.1 (ConeConfinementAux.neg_mem_slopeNet hQ hj.2.1))).1.1.2.1,
    (hC _ (hQ.1 (ConeConfinementAux.neg_mem_slopeNet hQ hj.1))).1.1.2.1]
    with ω h235 h237 hchain hm hlray hnrray hnlray
  intro z H hH g hg ρ hρ hneg hlin k
  have hc := hchain z _ ⟨hj.1, hl⟩ _ ⟨hj.2.1, hr⟩ hlt
  have ha := NonCoalescenceAux.not_coalesce_of_endsLT hc.1
  have hext := (ConeConfinementAux.exterior_ends_of_four_cutLT ha hc.2.2.1
    hc.2.2.2.2.1 hc.2.2.2.2.2.2.1).2
  exact h237 z H hH hm (hnrray z) (hnlray z) (hlray z) (Or.inr hext)
    ((h235 z g hg ρ hρ hneg hlin).2 hm (hnrray z) (hnlray z) (hlray z) (Or.inr hext) k)
end AhlbergHoffman.A2.PartF
