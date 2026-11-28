/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamGraph.BorelTPmValues
public import AhlbergHoffman.A2.PartF.Route.VarParamGraph.BorelTPmExtension

/-!
# Joint measurability of the marked cocycle

Family values are Borel, the continuous
extension on nodes is a limit of first-close family evaluations, and affine
interpolation between the adjacent nodes is Borel. Infinite family values,
which `toReal` sends to zero, use the prescribed left endpoint cocycle.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamGraphAux

/-- Measurable evaluations at generating parameters; an infinite variation
value is converted to zero and uses the left endpoint prescription. -/
theorem measurable_marked_at_values {α : Type*} [MeasurableSpace α]
    {C : Canon} {J : Chart} {O : OneSided} {D : MarkedVarData}
    {ω : α → Config} {ρ : α → Slope} {g : α → Ray}
    (hω : Measurable ω) (hg : Measurable g)
    (hr : ∀ p, g p ∈ varFamily C J O (ω p) (ρ p))
    (hV : Measurable (fun p => varValue C J O (ω p) (ρ p) (g p)))
    (hB : ∀ x y, Measurable (fun p => O.Bp (ρ p) (ω p) x y))
    (hzero : ∀ p, D.b (ω p) (ρ p) 0 = O.Bp (ρ p) (ω p))
    (hmem : ∀ p, (varValue C J O (ω p) (ρ p) (g p)).toReal ∈ Icc 0 (D.L (ω p) (ρ p)))
    (hat : ∀ p t, t ∈ Icc 0 (D.L (ω p) (ρ p)) →
      varValue C J O (ω p) (ρ p) (g p) = ENNReal.ofReal t →
      D.b (ω p) (ρ p) t = rayCocycle (ω p) (g p) (hr p).1)
    (x y : Vertex) : Measurable (fun p =>
      D.b (ω p) (ρ p) (varValue C J O (ω p) (ρ p) (g p)).toReal x y) := by
  classical
  have hm : Measurable (fun p => if varValue C J O (ω p) (ρ p) (g p) = ⊤ then
      O.Bp (ρ p) (ω p) x y else rayCocycle (ω p) (g p) (hr p).1 x y) := Measurable.ite (measurableSet_eq_fun hV (measurable_const (a := (⊤ : ℝ≥0∞)))) (hB x y)
    (measurable_rayCocycle hω hg (fun p => (hr p).1) x y)
  convert hm using 1
  funext p
  split_ifs with htop
  · rw [htop, ENNReal.toReal_top, hzero p]
  · rw [hat p _ (hmem p) (ENNReal.ofReal_toReal htop).symm]

end VarParamGraphAux

theorem Route.F739 (hF708 : Stmt.F708) (hF712 : Stmt.F712)
    (hF736 : Stmt.F736) (hF737 : Stmt.F737) (hF222 : Stmt.F222) : Stmt.F739 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint hXm D hD
  have hA := (hF708 P hP hμ hQ hC hJ hO Ms Xint D hD).and
    ((hF712 P hP hμ hQ hC hJ hO Ms Xint D hD).and
      (hD.at_family.and (hD.continuous_on_nodes.and hD.affine_on_gaps)))
  obtain ⟨E, hmE, hfE, hU, hgood, g, hgm, hen, hvm, hlm, hBm⟩ :=
    VarParamGraphAux.exists_borel_variation_values hF736 hF737 hF222
      P hP hμ hQ hC hJ hO Ms Xint hXm hA
  let U := {p : Config × Slope // p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1}
  have hlen (p : U) := (hgood _ p.2.1).1 _ p.2.2
  have heq (p : U) : varNodes C J O p.1.1 p.1.2 =
      closure (range (fun k => (varValue C J O p.1.1 p.1.2 (g k p.1.1 p.1.2)).toReal)) :=
    VarParamGraphAux.varNodes_eq_closure_range_toReal (hen _ p.2.1 _ p.2.2) (hlen p).2.2.1
  have hωm : Measurable (fun p : U => p.1.1) := measurable_fst.comp measurable_subtype_coe
  have hbval (k : ℕ) (x y : Vertex) : Measurable (fun p : U =>
      D.b p.1.1 p.1.2 (varValue C J O p.1.1 p.1.2 (g k p.1.1 p.1.2)).toReal x y) := by
    have hr (p : U) : g k p.1.1 p.1.2 ∈ varFamily C J O p.1.1 p.1.2 :=
      (hen _ p.2.1 _ p.2.2).symm ▸ mem_range_self k
    apply VarParamGraphAux.measurable_marked_at_values hωm (hgm k) hr (hvm k) hBm
      (fun p => ((hgood _ p.2.1).2.1 _ p.2.2).1)
    · intro p
      apply (hlen p).2.1
      rw [heq p]
      exact subset_closure (mem_range_self k)
    · intro p t ht hv
      exact (hgood _ p.2.1).2.2.1 _ p.2.2 _ (hr p) t ht hv
  have hLm : Measurable (fun p : U => D.L p.1.1 p.1.2) := by
    convert hlm using 1
    funext p
    exact (hlen p).1
  have hproj : Measurable (fun q : Config × Slope × ℝ => (q.1, q.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have ht : Measurable (fun q : Config × Slope × ℝ => q.2.2) :=
    measurable_snd.comp measurable_snd
  have hinterval := VarParamGraphAux.measurableSet_interval_graph hU hproj
    (L := fun p : Config × Slope => D.L p.1 p.2) hLm ht
  have hinterval' : MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧
      q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧ q.2.2 ∈ Icc 0 (D.L q.1 q.2.1)} :=
    hinterval.congr (Set.ext fun q => and_assoc)
  refine ⟨E, hmE, hfE, hinterval', ?_⟩
  intro x y
  let H := {q : Config × Slope × ℝ // q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
    q.2.2 ∈ Icc 0 (D.L q.1 q.2.1)}
  let arg : H → U := fun q => ⟨(q.1.1, q.1.2.1), q.2.1, q.2.2.1⟩
  have harg : Measurable arg :=
    ((measurable_fst.comp measurable_subtype_coe).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_subtype_coe))).subtype_mk
  have htime : Measurable (fun q : H => q.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_subtype_coe)
  apply VarParamGraphAux.measurable_eval_affine_extension
    (f := fun q : H => fun t => D.b q.1.1 q.1.2.1 t x y)
    (fun k => (hvm k).ennreal_toReal.comp harg) (fun k => (hbval k x y).comp harg)
    (L := fun q : H => D.L q.1.1 q.1.2.1) (t := fun q : H => q.1.2.2)
  · intro q
    dsimp only [Function.comp_def, arg]
    rw [← heq (arg q)]
    exact (hgood _ q.2.1).2.2.2.1 _ q.2.2.1 x y
  · exact hLm.comp harg
  · exact htime
  · intro q
    dsimp only [Function.comp_def, arg]
    rw [← heq (arg q)]
    exact (hlen (arg q)).2.1
  · intro q
    dsimp only [Function.comp_def, arg]
    rw [← heq (arg q)]
    exact (hlen (arg q)).2.2.1
  · intro q
    dsimp only [Function.comp_def, arg]
    rw [← heq (arg q)]
    exact (hlen (arg q)).2.2.2.1
  · exact fun q => q.2.2.2
  · intro q l r hl hr hlr hgap u hu
    dsimp only [Function.comp_def, arg] at hl hr hgap
    rw [← heq (arg q)] at hl hr hgap
    exact (hgood _ q.2.1).2.2.2.2 _ q.2.2.1 l r (Or.inr hl) (Or.inr hr) hlr hgap u hu x y

end AhlbergHoffman.A2.PartF
