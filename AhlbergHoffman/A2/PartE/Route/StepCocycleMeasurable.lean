/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.PartE.Infra.FirstReturn.Basic
public import AhlbergHoffman.A2.PartE.Infra.SignedDist
public import AhlbergHoffman.A2.PartE.Route.Bridge
public import AhlbergHoffman.A2.PartE.Route.PlusMeasure
public import AhlbergHoffman.A2.PartE.Route.RecordY0
public import AhlbergHoffman.A2.PartE.Route.SideRayMeasurable
public import AhlbergHoffman.A2.PartE.Route.SigmaMeasure

/-!
# The cross-section, the step cocycle and the record set are Borel

* `stepCocMeas_measurableSet_recurrentPart`: the two-sided recurrent part of a Borel set under Borel maps is Borel
  (a countable intersection of countable unions of preimages);
* `stepCocMeas_measurable_returnIndex`: for fixed `m : ℤ`, `n_m(χ)` is Borel, a finite sum of first return times
  `r_U ∘ T_U^i` (resp. `r_U ∘ T_U^{-i}`), which are Borel for a Borel set `U` and Borel `S`, `S⁻¹`
  (`measurable_firstReturnTime`, `measurable_firstReturnMap` and the bridges to `returnTime`, `inducedMap`, ...);
* `K_U^{(m)} = dist(w_0, w_{n_m})` is Borel by `measurable_signedDist` for the
  arrow field `lineField`, which is Borel in `χ` at every vertex (`G` is Borel in `(ω, u)` and `u_σ` is Borel);
  the vertices `w_0` and `w_{n_m}` are Borel because `w_n` is and `n_m` takes countably many values;
* `measurable_stepCocycle_route`: the three clauses, `Ũ = U ∩ ⋂_{m ≥ 1} {K_U^{(m)} ≥ 1}`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

private theorem stepCocMeas_measurableSet_setOf_frequently {X : Type*} [MeasurableSpace X] {S : ℕ → Set X}
    (hS : ∀ n, MeasurableSet (S n)) : MeasurableSet {x | ∃ᶠ n in atTop, x ∈ S n} := by
  have : {x | ∃ᶠ n in atTop, x ∈ S n} = ⋂ N, ⋃ n, ⋃ (_ : N ≤ n), S n := by
    ext x
    simp [Filter.frequently_atTop]
  rw [this]
  exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hS n

/-- The two-sided recurrent part of a Borel set under Borel maps is Borel. -/
theorem stepCocMeas_measurableSet_recurrentPart {X : Type*} [MeasurableSpace X] {T R : X → X}
    (hT : Measurable T) (hR : Measurable R) {A : Set X} (hA : MeasurableSet A) :
    MeasurableSet (recurrentPart T R A) := by
  have h1 : MeasurableSet {x | ∃ᶠ n in atTop, x ∈ T^[n] ⁻¹' A} :=
    stepCocMeas_measurableSet_setOf_frequently fun n => (hT.iterate n) hA
  have h2 : MeasurableSet {x | ∃ᶠ n in atTop, x ∈ R^[n] ⁻¹' A} :=
    stepCocMeas_measurableSet_setOf_frequently fun n => (hR.iterate n) hA
  exact hA.inter (h1.inter h2)

private theorem stepCocMeas_measurable_returnTime {X : Type*} [MeasurableSpace X] {T : X → X}
    (hT : Measurable T) {U : Set X} (hU : MeasurableSet U) : Measurable (returnTime T U) := by
  have h : returnTime T U = firstReturnTime T U := funext (returnTime_eq_firstReturnTime T U)
  rw [h]
  exact measurable_firstReturnTime hT hU

private theorem stepCocMeas_measurable_inducedMap {X : Type*} [MeasurableSpace X] {T : X → X}
    (hT : Measurable T) {U : Set X} (hU : MeasurableSet U) : Measurable (inducedMap T U) := by
  have h : inducedMap T U = firstReturnMap T U := funext (inducedMap_eq_firstReturnMap T U)
  rw [h]
  exact measurable_firstReturnMap hT hU

/-- For fixed `m : ℤ`, the return time `n_m(x)` is Borel when `U` is Borel and `T`, `R` are Borel. -/
theorem stepCocMeas_measurable_returnIndex {X : Type*} [MeasurableSpace X] {T R : X → X}
    (hT : Measurable T) (hR : Measurable R) {U : Set X} (hU : MeasurableSet U) (m : ℤ) :
    Measurable fun x => returnIndex T R U x m := by
  have hnat : Measurable fun n : ℕ => (n : ℤ) := measurable_of_countable _
  rcases m with k | k
  · show Measurable fun x => ∑ i ∈ Finset.range k,
      (returnTime T U ((inducedMap T U)^[i] x) : ℤ)
    refine Finset.measurable_sum _ fun i _ => ?_
    exact hnat.comp ((stepCocMeas_measurable_returnTime hT hU).comp
      ((stepCocMeas_measurable_inducedMap hT hU).iterate i))
  · show Measurable fun x => -∑ i ∈ Finset.range (k + 1),
      (returnTime T U ((inducedBack R U)^[i + 1] x) : ℤ)
    have hback : Measurable (inducedBack R U) := by
      have h : inducedBack R U = firstReturnMap R U := funext (inducedBack_eq_firstReturnMap R U)
      rw [h]
      exact measurable_firstReturnMap hR hU
    refine (Finset.measurable_sum _ fun i _ => ?_).neg
    exact hnat.comp ((stepCocMeas_measurable_returnTime hT hU).comp (hback.iterate (i + 1)))

private theorem stepCocMeas_measurable_crossIter (D : VarData) (hS : Measurable (crossStep D))
    (hR : Measurable (crossBack D)) (n : ℤ) : Measurable (crossIter D n) := by
  by_cases hn : 0 ≤ n
  · have h : crossIter D n = (crossStep D)^[n.toNat] := funext (crossIter_of_nonneg hn)
    rw [h]
    exact hS.iterate _
  · have h : crossIter D n = (crossBack D)^[(-n).toNat] :=
      funext (crossIter_of_neg (not_le.1 hn))
    rw [h]
    exact hR.iterate _

/-- `ξ ↦ w_{n(ξ)}(ξ)` is Borel for a Borel `ℤ`-valued `n`. -/
private theorem stepCocMeas_measurable_wPos_comp (P : Measure Config) {Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) (σ : Bool) (hS : Measurable (crossStep D))
    (hR : Measurable (crossBack D)) {n : CrossState D → ℤ} (hn : Measurable n) :
    Measurable fun ξ : CrossState D => wPos D G σ ξ (n ξ) := by
  have hF : Measurable fun p : CrossState D × ℤ => wPos D G σ p.1 p.2 :=
    measurable_from_prod_countable_left fun k =>
      recordY0_measurable_wPos P hD hG σ k (stepCocMeas_measurable_crossIter D hS hR k)
  exact (hF.comp (measurable_id.prodMk hn) :)

/-- The arrow field `lineField` is Borel in the state at every vertex. -/
private theorem stepCocMeas_measurable_lineField (P : Measure Config) {Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) (σ : Bool) (v : Vertex) :
    Measurable fun ξ : CrossState D => v + lineField D G σ ξ v := by
  have h1 : Measurable fun ξ : CrossState D => G ξ.ω (sideTime D ξ σ) v :=
    (hG.measurable v).comp ((crossMeas_measurable_ω D).prodMk (sideMeas_measurable_sideTime hD σ))
  exact (measurable_of_countable (fun i : Fin 4 => v + unitStep i)).comp h1

/-- The cross-section `U`, the step cocycle `K_U^{(m)}` (`m ∈ ℤ`) and the
record-return set `Ũ` are Borel (`measurable_stepCocycle`). -/
theorem measurable_stepCocycle_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool) (R₀ : ℕ) :
    MeasurableSet (crossSection D G Gm Ga Gb Ω u σ R₀) ∧
      (∀ m : ℤ, Measurable fun ξ : CrossState D => stepCocycle D G Gm Ga Gb Ω u σ R₀ ξ m) ∧
      MeasurableSet (recordSet D G Gm Ga Gb Ω u σ R₀) := by
  obtain ⟨hS, hR⟩ := measurePreserving_crossStep_plus_route P hP hab hGa hGb hD hΩ hμ hu
  have hS' : Measurable (crossStep D) := hS.measurable
  have hR' : Measurable (crossBack D) := hR.measurable
  have hy0 : Measurable (y0 D G σ) := recordY0_measurable_y0 P hD hG σ
  have hbase : MeasurableSet (baseSet D G Gm Ga Gb Ω u σ R₀) :=
    (sigmaSet_measurable_ae_invariant_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ).1.inter
      (hy0 (MeasurableSet.of_discrete (s := {y : Vertex | y.1.natAbs + y.2.natAbs ≤ R₀})))
  have hU : MeasurableSet (crossSection D G Gm Ga Gb Ω u σ R₀) :=
    stepCocMeas_measurableSet_recurrentPart hS' hR' hbase
  have hK : ∀ m : ℤ, Measurable fun ξ : CrossState D => stepCocycle D G Gm Ga Gb Ω u σ R₀ ξ m := by
    intro m
    have hx : Measurable fun ξ : CrossState D => wPos D G σ ξ 0 :=
      stepCocMeas_measurable_wPos_comp P hD hG σ hS' hR' (n := fun _ => 0) measurable_const
    have hy : Measurable fun ξ : CrossState D => wPos D G σ ξ
        (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m) :=
      stepCocMeas_measurable_wPos_comp P hD hG σ hS' hR'
        (stepCocMeas_measurable_returnIndex hS' hR' hU m)
    have hsd := measurable_signedDist
      (f := fun (ξ : CrossState D) (y : Vertex) => y + lineField D G σ ξ y)
      (stepCocMeas_measurable_lineField P hD hG σ) hx hy
    have e : (fun ξ : CrossState D => stepCocycle D G Gm Ga Gb Ω u σ R₀ ξ m) = fun ξ =>
        signedDist (fun y => y + lineField D G σ ξ y) (wPos D G σ ξ 0)
          (wPos D G σ ξ (returnIndex (crossStep D) (crossBack D)
            (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m)) :=
      funext fun ξ => stepDist_eq_signedDist _ _ _
    rw [e]
    exact hsd
  refine ⟨hU, hK, ?_⟩
  have h : recordSet D G Gm Ga Gb Ω u σ R₀ = crossSection D G Gm Ga Gb Ω u σ R₀ ∩
      ⋂ m : ℕ, ⋂ (_ : 1 ≤ m),
        {ξ : CrossState D | 1 ≤ stepCocycle D G Gm Ga Gb Ω u σ R₀ ξ m} := by
    ext ξ
    simp only [recordSet, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [h]
  exact hU.inter (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const (hK m))

end AhlbergHoffman.A2.PartE
