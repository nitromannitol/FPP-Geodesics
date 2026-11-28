/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamGraph.BorelTPmValues
public import AhlbergHoffman.A2.PartF.Route.VarParamGraph.BorelTPmClosed

/-!
# Borel node sets and adjacent node parameters

Countable measurable family values generate
the closed node sets. Compact interval intersections are countable Borel tests;
their extrema are measurable by their closed sublevel and superlevel sets.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace VarParamGraphAux

theorem measurable_tMinus_on_domain {P : Measure Config} {μ : PlaneNorm}
    {C : Canon} {J : Chart} {O : OneSided} {Ms : ℝ} {Xint : Set (Config × Slope)}
    {E : Set Config} {g : ℕ → Config → Slope → Ray}
    (hvm : ∀ k, Measurable (fun p : {p : Config × Slope // p.1 ∈ E ∧
      p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} => varValue C J O p.1.1 p.1.2 (g k p.1.1 p.1.2)))
    (heq : ∀ p : {p : Config × Slope // p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1},
      varNodes C J O p.1.1 p.1.2 = closure (range (fun k =>
        (varValue C J O p.1.1 p.1.2 (g k p.1.1 p.1.2)).toReal)))
    (hzero : ∀ ω ∈ E, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, 0 ∈ varNodes C J O ω ρ) :
    Measurable (fun q : {q : Config × Slope × ℝ // q.1 ∈ E ∧
      q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
      q.2.2 ∈ Icc 0 (varLength C J O q.1 q.2.1).toReal} =>
      sSup (varNodes C J O q.1.1 q.1.2.1 ∩ Icc 0 q.1.2.2)) := by
  let U := {p : Config × Slope // p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1}
  let H := {q : Config × Slope × ℝ // q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
    q.2.2 ∈ Icc 0 (varLength C J O q.1 q.2.1).toReal}
  let arg : H → U := fun q => ⟨(q.1.1, q.1.2.1), q.2.1, q.2.2.1⟩
  have harg : Measurable arg :=
    ((measurable_fst.comp measurable_subtype_coe).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_subtype_coe))).subtype_mk
  have htime : Measurable (fun q : H => q.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_subtype_coe)
  have hn (q : H) : (closure (range (fun k =>
      (varValue C J O q.1.1 q.1.2.1 (g k q.1.1 q.1.2.1)).toReal)) ∩ Icc 0 q.1.2.2).Nonempty := by
    rw [← heq (arg q)]
    exact ⟨0, hzero _ q.2.1 _ q.2.2.1, le_rfl, q.2.2.2.1⟩
  have hm := measurable_sSup_closure_range_inter_Icc
    (fun k => (hvm k).ennreal_toReal.comp harg) measurable_const htime hn
  convert hm using 1
  funext q
  exact congrArg (fun S : Set ℝ => sSup (S ∩ Icc 0 q.1.2.2)) (heq (arg q))

theorem measurable_tPlus_on_domain {P : Measure Config} {μ : PlaneNorm}
    {C : Canon} {J : Chart} {O : OneSided} {Ms : ℝ} {Xint : Set (Config × Slope)}
    {E : Set Config} {g : ℕ → Config → Slope → Ray}
    (hvm : ∀ k, Measurable (fun p : {p : Config × Slope // p.1 ∈ E ∧
      p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} => varValue C J O p.1.1 p.1.2 (g k p.1.1 p.1.2)))
    (hlm : Measurable (fun p : {p : Config × Slope // p.1 ∈ E ∧
      p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} => (varLength C J O p.1.1 p.1.2).toReal))
    (heq : ∀ p : {p : Config × Slope // p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1},
      varNodes C J O p.1.1 p.1.2 = closure (range (fun k =>
        (varValue C J O p.1.1 p.1.2 (g k p.1.1 p.1.2)).toReal)))
    (hend : ∀ ω ∈ E, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
      (varLength C J O ω ρ).toReal ∈ varNodes C J O ω ρ) :
    Measurable (fun q : {q : Config × Slope × ℝ // q.1 ∈ E ∧
      q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
      q.2.2 ∈ Icc 0 (varLength C J O q.1 q.2.1).toReal} =>
      sInf (varNodes C J O q.1.1 q.1.2.1 ∩ Icc q.1.2.2 (varLength C J O q.1.1 q.1.2.1).toReal)) := by
  let U := {p : Config × Slope // p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1}
  let H := {q : Config × Slope × ℝ // q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
    q.2.2 ∈ Icc 0 (varLength C J O q.1 q.2.1).toReal}
  let arg : H → U := fun q => ⟨(q.1.1, q.1.2.1), q.2.1, q.2.2.1⟩
  have harg : Measurable arg :=
    ((measurable_fst.comp measurable_subtype_coe).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_subtype_coe))).subtype_mk
  have htime : Measurable (fun q : H => q.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_subtype_coe)
  have hn (q : H) : (closure (range (fun k =>
      (varValue C J O q.1.1 q.1.2.1 (g k q.1.1 q.1.2.1)).toReal)) ∩
      Icc q.1.2.2 (varLength C J O q.1.1 q.1.2.1).toReal).Nonempty := by
    rw [← heq (arg q)]
    exact ⟨_, hend _ q.2.1 _ q.2.2.1, q.2.2.2.2, le_rfl⟩
  have hm := measurable_sInf_closure_range_inter_Icc
    (fun k => (hvm k).ennreal_toReal.comp harg) htime (hlm.comp harg) hn
  convert hm using 1
  funext q
  exact congrArg (fun S : Set ℝ =>
    sInf (S ∩ Icc q.1.2.2 (varLength C J O q.1.1 q.1.2.1).toReal)) (heq (arg q))

theorem measurableSet_node_and_interval {P : Measure Config} {μ : PlaneNorm}
    {C : Canon} {J : Chart} {O : OneSided} {Ms : ℝ} {Xint : Set (Config × Slope)}
    {E : Set Config} {g : ℕ → Config → Slope → Ray}
    (hU : MeasurableSet {p : Config × Slope | p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1})
    (hvm : ∀ k, Measurable (fun p : {p : Config × Slope // p.1 ∈ E ∧
      p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} => varValue C J O p.1.1 p.1.2 (g k p.1.1 p.1.2)))
    (hlm : Measurable (fun p : {p : Config × Slope // p.1 ∈ E ∧
      p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} => (varLength C J O p.1.1 p.1.2).toReal))
    (heq : ∀ p : {p : Config × Slope // p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1},
      varNodes C J O p.1.1 p.1.2 = closure (range (fun k =>
        (varValue C J O p.1.1 p.1.2 (g k p.1.1 p.1.2)).toReal))) :
    MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧
      q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧ q.2.2 ∈ varNodes C J O q.1 q.2.1} ∧
    MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧
      q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
      q.2.2 ∈ Icc 0 (varLength C J O q.1 q.2.1).toReal} := by
  have hproj : Measurable (fun q : Config × Slope × ℝ => (q.1, q.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have htime : Measurable (fun q : Config × Slope × ℝ => q.2.2) :=
    measurable_snd.comp measurable_snd
  have hn := measurableSet_generated_graph hU hproj (fun k => (hvm k).ennreal_toReal)
    (K := fun p : Config × Slope => varNodes C J O p.1 p.2) heq htime
  have hi := measurableSet_interval_graph hU hproj
    (L := fun p : Config × Slope => (varLength C J O p.1 p.2).toReal) hlm htime
  exact ⟨hn.congr (Set.ext fun q => and_assoc), hi.congr (Set.ext fun q => and_assoc)⟩

end VarParamGraphAux

theorem Route.F738 (hF707 : Stmt.F707) (hF736 : Stmt.F736) (hF737 : Stmt.F737)
    (hF222 : Stmt.F222) : Stmt.F738 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint hXm
  obtain ⟨E, hmE, hfE, hU, hgood, g, _, hen, hvm, hlm, _⟩ :=
    VarParamGraphAux.exists_borel_variation_values hF736 hF737 hF222
      P hP hμ hQ hC hJ hO Ms Xint hXm (hF707 P hP hμ hQ hC hJ hO Ms Xint)
  let U := {p : Config × Slope // p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1}
  have heq (p : U) : varNodes C J O p.1.1 p.1.2 =
      closure (range (fun k => (varValue C J O p.1.1 p.1.2 (g k p.1.1 p.1.2)).toReal)) :=
    VarParamGraphAux.varNodes_eq_closure_range_toReal (hen _ p.2.1 _ p.2.2)
      (hgood _ p.2.1 _ p.2.2).2.2.1
  obtain ⟨hnodes', hinterval'⟩ := VarParamGraphAux.measurableSet_node_and_interval hU hvm hlm heq
  refine ⟨E, hmE, hfE, hU, hnodes', hinterval', ?_, ?_⟩
  · exact VarParamGraphAux.measurable_tMinus_on_domain hvm
      (fun p => heq p) (fun ω hω ρ hρ => (hgood ω hω ρ hρ).2.2.1)
  · exact VarParamGraphAux.measurable_tPlus_on_domain hvm hlm
      (fun p => heq p) (fun ω hω ρ hρ => (hgood ω hω ρ hρ).2.2.2)

end AhlbergHoffman.A2.PartF
