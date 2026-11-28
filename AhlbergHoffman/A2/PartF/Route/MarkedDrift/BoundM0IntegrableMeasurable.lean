/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedDrift.BoundM0Measurable
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.BasicMeasurable
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits

/-!
# Borel versions of the two cocycles in the marked drift

Extend the jointly measurable cocycles from their full Borel parameter domains.
Countability of the lattice gives joint versions including the two endpoints.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedDriftAux

theorem exists_measurable_marked_cocycle (hF739 : Stmt.F739)
    {P : Measure Config} [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xb : Set (Config × Slope)) (hXb : MeasurableSet Xb)
    {D : MarkedVarData} (hD : IsMarkedVarParam P μ C J O Ms Xb D) :
    ∃ (E : Set Config) (f : (Config × Slope × ℝ) × (Vertex × Vertex) → ℝ),
      P Eᶜ = 0 ∧ Measurable f ∧ ∀ ω ∈ E, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω,
        ∀ u ∈ Icc 0 (D.L ω ρ), ∀ x y, f ((ω, ρ, u), (x, y)) = D.b ω ρ u x y := by
  obtain ⟨E, _, hz, hS, hj⟩ := hF739 P hP hμ hQ hC hJ hO Ms Xb hXb D hD
  let S : Set (Config × Slope × ℝ) := {q | q.1 ∈ E ∧
    q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xb q.1 ∧ q.2.2 ∈ Icc 0 (D.L q.1 q.2.1)}
  have hext (xy : Vertex × Vertex) : ∃ f : Config × Slope × ℝ → ℝ, Measurable f ∧
      f ∘ Subtype.val = fun q : S => D.b q.1.1 q.1.2.1 q.1.2.2 xy.1 xy.2 :=
    (MeasurableEmbedding.subtype_coe hS).exists_measurable_extend (hj xy.1 xy.2) (fun _ => inferInstance)
  choose f hf he using hext
  refine ⟨E, fun p => f p.2 p.1, hz, measurable_from_prod_countable_left hf, ?_⟩
  intro ω hω ρ hρ u hu x y
  exact congrFun (he (x, y)) ⟨(ω, ρ, u), hω, hρ, hu⟩

theorem exists_measurable_ref_cocycle (hF222 : Stmt.F222)
    {P : Measure Config} [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (ι : Bool) :
    ∃ (E : Set Config) (f : (Config × Slope) × (Vertex × Vertex) → ℝ),
      P Eᶜ = 0 ∧ Measurable f ∧ ∀ ω ∈ E, ∀ ρ ∈ slopeSet P ∩ J.int μ,
        ∀ x y, f ((ω, ρ), (x, y)) = refCocycle O ι ρ ω x y := by
  obtain ⟨E, hE, hz, hj⟩ := hF222 P hP hμ hQ hC hJ hO
  let S := slopeSet P ∩ J.int μ
  have hS : MeasurableSet S := (PartA.isCompact_slopeSet P hP).isClosed.measurableSet.inter
    (OneSidedLimitsAux.measurableSet_chart_int μ J)
  let : StandardBorelSpace E := hE.standardBorel
  let : StandardBorelSpace S := hS.standardBorel
  let p : E × S → Config × Slope := fun z => (z.1.val, z.2.val)
  have hp : Measurable p := (measurable_subtype_coe.comp measurable_fst).prodMk
    (measurable_subtype_coe.comp measurable_snd)
  have hi : Function.Injective p := by
    intro z w h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hmeas (xy : Vertex × Vertex) : Measurable (fun z : E × S =>
      refCocycle O ι z.2.val z.1.val xy.1 xy.2) := by
    cases ι
    · exact (hj xy.1 xy.2).2.2.2.1
    · exact (hj xy.1 xy.2).2.2.1
  have hext (xy : Vertex × Vertex) : ∃ f : Config × Slope → ℝ, Measurable f ∧
      f ∘ p = fun z : E × S => refCocycle O ι z.2.val z.1.val xy.1 xy.2 :=
    (hp.measurableEmbedding hi).exists_measurable_extend (hmeas xy) (fun _ => inferInstance)
  choose f hf he using hext
  refine ⟨E, fun z => f z.2 z.1, hz, measurable_from_prod_countable_left hf, ?_⟩
  intro ω hω ρ hρ x y
  exact congrFun (he (x, y)) (⟨ω, hω⟩, ⟨ρ, hρ⟩)

end MarkedDriftAux
end AhlbergHoffman.A2.PartF
