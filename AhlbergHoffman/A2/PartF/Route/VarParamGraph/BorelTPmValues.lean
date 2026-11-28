/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamGraph.BorelEnumerationVariation
public import AhlbergHoffman.A2.PartF.Stmt.VarParam

/-! # Measurable variation values of an enumerated family -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamGraphAux

/-- Once the family is enumerated measurably, every variation coordinate is
measurable by the same countable-chain formula as the total length. -/
theorem measurable_varValue_of_enumeration {α : Type*} [MeasurableSpace α]
    {C : Canon} {J : Chart} {O : OneSided} {ω : α → Config} {ρ : α → Slope}
    {g : ℕ → α → Ray} (hω : Measurable ω)
    (hcut : Measurable (fun p => C.G J.rStar (ω p) 0))
    (hlo : Measurable (fun p => O.Gp (ρ p) (ω p) 0))
    (hg : ∀ k, Measurable (g k))
    (hen : ∀ p, varFamily C J O (ω p) (ρ p) = range (fun k => g k p))
    {u : α → Ray} (hu : Measurable u) :
    Measurable (fun p => varValue C J O (ω p) (ρ p) (u p)) := by
  have hr (k : ℕ) (p : α) : g k p ∈ rays (ω p) (g k p 0) := by
    have hmem : g k p ∈ varFamily C J O (ω p) (ρ p) := (hen p).symm ▸ mem_range_self k
    exact hmem.1
  have hB (k : ℕ) (x y : Vertex) :
      Measurable (fun p => rayCocycle (ω p) (g k p) (hr k p) x y) :=
    measurable_rayCocycle hω (hg k) (hr k) x y
  have hV (e : EdgeIndex) : Measurable (fun p => edgeVariation C J O (ω p) (ρ p) (u p) e) := by
    have hm := measurable_enumeratedEdgeVariation hcut hlo hu hg hB e
    convert hm using 1
    funext p
    exact edgeVariation_eq_enumerated (hen p) (fun k => hr k p) _ e
  exact Measurable.tsum fun e => measurable_const.mul (hV e)

/-- Converting infinite values to zero leaves the closure unchanged when zero
is already a node. This avoids imposing finiteness on individual family values. -/
theorem varNodes_eq_closure_range_toReal {C : Canon} {J : Chart} {O : OneSided}
    {ω : Config} {ρ : Slope} {g : ℕ → Ray}
    (hen : varFamily C J O ω ρ = range g) (hzero : 0 ∈ varNodes C J O ω ρ) :
    varNodes C J O ω ρ = closure (range (fun k => (varValue C J O ω ρ (g k)).toReal)) := by
  apply le_antisymm
  · apply closure_mono
    rintro t ⟨ht, f, hf, hv⟩
    obtain ⟨k, rfl⟩ := hen ▸ hf
    refine ⟨k, ?_⟩
    change (varValue C J O ω ρ (g k)).toReal = t
    rw [hv, ENNReal.toReal_ofReal ht]
  · apply closure_minimal
    · rintro t ⟨k, rfl⟩
      by_cases htop : varValue C J O ω ρ (g k) = ⊤
      · simpa only [htop, ENNReal.toReal_top] using hzero
      · apply subset_closure
        exact ⟨ENNReal.toReal_nonneg, g k, hen.symm ▸ mem_range_self k,
          (ENNReal.ofReal_toReal htop).symm⟩
    · exact isClosed_closure

/-- A common Borel full domain carrying the family, its variation values, its
length, and any additional almost sure property. -/
theorem exists_borel_variation_values (hF736 : Stmt.F736) (hF737 : Stmt.F737)
    (hF222 : Stmt.F222)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (hXm : MeasurableSet Xint) {A : Config → Prop} (hA : ∀ᵐ ω ∂P, A ω) :
    ∃ E : Set Config, MeasurableSet E ∧ P Eᶜ = 0 ∧
      MeasurableSet {p : Config × Slope | p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} ∧
      (∀ ω ∈ E, A ω) ∧
      ∃ g : ℕ → Config → Slope → Ray,
        (∀ k, Measurable (fun p : {p : Config × Slope // p.1 ∈ E ∧
          p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} => g k p.1.1 p.1.2)) ∧
        (∀ ω ∈ E, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
          varFamily C J O ω ρ = range (fun k => g k ω ρ)) ∧
        (∀ k, Measurable (fun p : {p : Config × Slope // p.1 ∈ E ∧
          p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} => varValue C J O p.1.1 p.1.2 (g k p.1.1 p.1.2))) ∧
        Measurable (fun p : {p : Config × Slope // p.1 ∈ E ∧
          p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} => (varLength C J O p.1.1 p.1.2).toReal) ∧
        (∀ x y, Measurable (fun p : {p : Config × Slope // p.1 ∈ E ∧
          p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} => O.Bp p.1.2 p.1.1 x y)) := by
  obtain ⟨E₀, hm₀, hf₀, hU₀, g, _, _, hgm, hen⟩ :=
    hF736 P hP hμ hQ hC hJ hO Ms Xint hXm
  obtain ⟨E₁, hm₁, hf₁, _, hlm⟩ := hF737 P hP hμ hQ hC hJ hO Ms Xint hXm
  obtain ⟨E₂, hm₂, hf₂, hOm⟩ := hF222 P hP hμ hQ hC hJ hO
  obtain ⟨E₃, hf₃, hm₃, hgood⟩ := hA.exists_measurable_mem
  let E := E₀ ∩ (E₁ ∩ (E₂ ∩ E₃))
  have hmE : MeasurableSet E := hm₀.inter (hm₁.inter (hm₂.inter hm₃))
  have hfE : P Eᶜ = 0 := by
    apply mem_ae_iff.mp
    filter_upwards [mem_ae_iff.mpr hf₀, mem_ae_iff.mpr hf₁, mem_ae_iff.mpr hf₂, hf₃]
      with ω h₀ h₁ h₂ h₃
    exact ⟨h₀, h₁, h₂, h₃⟩
  have hU : MeasurableSet {p : Config × Slope | p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} := by
    convert hU₀.inter ((hm₁.inter (hm₂.inter hm₃)).preimage measurable_fst) using 1
    ext p
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, E]
    tauto
  refine ⟨E, hmE, hfE, hU, fun ω hω => hgood ω hω.2.2.2, g, ?_⟩
  let U := {p : Config × Slope // p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1}
  have hωm : Measurable (fun p : U => p.1.1) := measurable_fst.comp measurable_subtype_coe
  have hρm : Measurable (fun p : U => p.1.2) := measurable_snd.comp measurable_subtype_coe
  let i₀ : U → {p : Config × Slope // p.1 ∈ E₀ ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} :=
    fun p => ⟨p.1, p.2.1.1, p.2.2⟩
  let i₁ : U → {p : Config × Slope // p.1 ∈ E₁ ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} :=
    fun p => ⟨p.1, p.2.1.2.1, p.2.2⟩
  have hi₀ : Measurable i₀ := measurable_subtype_coe.subtype_mk
  have hi₁ : Measurable i₁ := measurable_subtype_coe.subtype_mk
  have hG (k : ℕ) : Measurable (fun p : U => g k p.1.1 p.1.2) :=
    measurable_pi_iff.mpr fun n => (hgm k n).comp hi₀
  let f : U → ↥E₂ × ↥(slopeSet P ∩ J.int μ) := fun p =>
    (⟨p.1.1, p.2.1.2.2.1⟩, ⟨p.1.2, p.2.2.1.1, p.2.2.1.2.1⟩)
  have hfm : Measurable f := hωm.subtype_mk.prodMk hρm.subtype_mk
  have hlo : Measurable (fun p : U => O.Gp p.1.2 p.1.1 0) := (hOm 0 0).1.comp hfm
  have hcut : Measurable (fun p : U => C.G J.rStar p.1.1 0) :=
    ((measurable_pi_apply 0).comp
      (hC _ (hQ.1 (NonCoalescenceAux.rStar_mem_net hQ hJ.1))).1.1.1).comp hωm
  refine ⟨hG, fun ω hω => hen ω hω.1, ?_, (hlm.comp hi₁).ennreal_toReal, ?_⟩
  · intro k
    exact measurable_varValue_of_enumeration hωm hcut hlo hG
      (fun p => hen _ p.2.1.1 _ p.2.2) (hG k)
  · intro x y
    exact (hOm x y).2.2.1.comp hfm

end VarParamGraphAux
end AhlbergHoffman.A2.PartF
