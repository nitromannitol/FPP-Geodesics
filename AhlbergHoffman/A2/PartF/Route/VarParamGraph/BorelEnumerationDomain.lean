/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.VarParamGraph
public import AhlbergHoffman.A2.PartF.Route.AnchoredExcessRedraw.TailSharingSelection

/-!
# The Borel domain of the variation parameter

Express all anchoring and coalescence conditions by
countable measurable tests on the product of the full event and the slope domain.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace VarParamGraphAux

/-- Coalescence is a countable coordinate test. -/
theorem measurableSet_coalesce {α : Type*} [MeasurableSpace α]
    {g h : α → Ray} (hg : Measurable g) (hh : Measurable h) :
    MeasurableSet {a | Coalesce (g a) (h a)} := by
  simp only [Coalesce, ofPred_exists, ofPred_forall]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    MeasurableSet.iInter fun k => measurableSet_eq_fun
      ((measurable_pi_apply (i + k)).comp hg) ((measurable_pi_apply (j + k)).comp hh)

end VarParamGraphAux

theorem Route.F735 (hF214 : Stmt.F214) (hF222 : Stmt.F222) (hF213 : Stmt.F213) :
    Stmt.F735 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint hXm
  obtain ⟨E, hE, hEfull, hm⟩ := hF222 P hP hμ hQ hC hJ hO
  have hD := AnchoredExcessRedrawAux.measurableSet_slope_domain hF213 hF214 P hP hμ hQ hJ
  let U := ↥E × ↥(slopeSet P ∩ J.int μ)
  have hne (w : Vertex) : MeasurableSet {p : U | O.Gp p.2 p.1 w ≠ O.Gm p.2 p.1 w} :=
    (measurableSet_eq_fun (hm w w).1 (hm w w).2.1).compl
  have hleft (x : Vertex) : MeasurableSet {p : U | IsAnchoredLeft P μ J O Ms p.1 x p.2} := by
    have heq : {p : U | IsAnchoredLeft P μ J O Ms p.1 x p.2} =
        ⋃ w : Vertex, {p : U | O.Gp p.2 p.1 w ≠ O.Gm p.2 p.1 w ∧
          2 * Ms < O.Bp p.2 p.1 w x - O.Bm p.2 p.1 w x} := by
      ext p
      simp only [mem_iUnion, mem_ofPred_eq, IsAnchoredLeft]
      exact ⟨fun h => h.2.2, fun h => ⟨p.2.property.1, p.2.property.2, h⟩⟩
    rw [heq]
    exact MeasurableSet.iUnion fun w => (hne w).inter
      (measurableSet_lt measurable_const ((hm w x).2.2.1.sub (hm w x).2.2.2.1))
  have hright (x : Vertex) : MeasurableSet {p : U | IsAnchoredRight P μ J O Ms p.1 x p.2} := by
    have heq : {p : U | IsAnchoredRight P μ J O Ms p.1 x p.2} =
        ⋃ w : Vertex, {p : U | O.Gp p.2 p.1 w ≠ O.Gm p.2 p.1 w ∧
          2 * Ms < O.Bp p.2 p.1 x w - O.Bm p.2 p.1 x w} := by
      ext p
      simp only [mem_iUnion, mem_ofPred_eq, IsAnchoredRight]
      exact ⟨fun h => h.2.2, fun h => ⟨p.2.property.1, p.2.property.2, h⟩⟩
    rw [heq]
    exact MeasurableSet.iUnion fun w => (hne w).inter
      (measurableSet_lt measurable_const ((hm x w).2.2.1.sub (hm x w).2.2.2.1))
  have hb : MeasurableSet {p : U | O.Bp p.2 p.1 ≠ O.Bm p.2 p.1} := by
    have heq : {p : U | O.Bp p.2 p.1 ≠ O.Bm p.2 p.1} =
        ⋃ x : Vertex, ⋃ y : Vertex, {p : U | O.Bp p.2 p.1 x y ≠ O.Bm p.2 p.1 x y} := by
      ext p
      simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨fun h => by
          classical
          by_contra hn
          simp only [not_exists, not_not] at hn
          exact h (funext fun x => funext fun y => hn x y),
        fun h he => by obtain ⟨x, y, hn⟩ := h; exact hn (congrFun (congrFun he x) y)⟩
    rw [heq]
    exact MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun y =>
      (measurableSet_eq_fun (hm x y).2.2.1 (hm x y).2.2.2.1).compl
  have hshift : MeasurableSet {p : U | ∃ z : Vertex, (latticeShift z p.1, (p.2 : Slope)) ∈ Xint} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun z => hXm.preimage
      (((measurable_latticeShift z).comp (measurable_subtype_coe.comp measurable_fst)).prodMk
        (measurable_subtype_coe.comp measurable_snd))
  have hcoal (plus : Bool) : MeasurableSet {p : U |
      GloballyCoalescent (if plus then O.Gp p.2 p.1 else O.Gm p.2 p.1)} := by
    cases plus <;> simp only [Bool.false_eq_true, ite_false, ite_true, GloballyCoalescent,
      ofPred_forall]
    · exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun y =>
        VarParamGraphAux.measurableSet_coalesce (hm x x).2.1 (hm y y).2.1
    · exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun y =>
        VarParamGraphAux.measurableSet_coalesce (hm x x).1 (hm y y).1
  have hS : MeasurableSet {p : U | (p.2 : Slope) ∈ jumpSetIntPlus P μ J O Ms Xint p.1} := by
    have heq : {p : U | (p.2 : Slope) ∈ jumpSetIntPlus P μ J O Ms Xint p.1} =
        {p : U | O.Bp p.2 p.1 ≠ O.Bm p.2 p.1} ∩
        {p : U | ∃ z : Vertex, (latticeShift z p.1, (p.2 : Slope)) ∈ Xint} ∩
        (⋂ x : Vertex, {p : U | IsAnchoredLeft P μ J O Ms p.1 x p.2 ∧
          IsAnchoredRight P μ J O Ms p.1 x p.2}) ∩
        {p : U | GloballyCoalescent (O.Gp p.2 p.1)} ∩
        {p : U | GloballyCoalescent (O.Gm p.2 p.1)} := by
      ext p
      simp only [jumpSetIntPlus, jumpSet, IsAnchoredTwoSided, mem_ofPred_eq, mem_inter_iff,
        mem_iInter, p.2.property.1, p.2.property.2, true_and]
      tauto
    rw [heq]
    exact (((hb.inter hshift).inter (MeasurableSet.iInter fun x => (hleft x).inter (hright x))).inter
      (by simpa only [ite_true] using hcoal true)).inter (by simpa using hcoal false)
  refine ⟨E, hE, hEfull, ?_⟩
  have hi := ((MeasurableEmbedding.subtype_coe hE).prodMap
    (MeasurableEmbedding.subtype_coe hD)).measurableSet_image.mpr hS
  convert hi using 1
  ext p
  constructor
  · rintro ⟨he, hj⟩
    exact ⟨(⟨p.1, he⟩, ⟨p.2, hj.1.1, hj.1.2.1⟩), hj, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.1.property, hq⟩

end AhlbergHoffman.A2.PartF
