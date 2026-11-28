/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamGraph.BorelEnumerationEvent

/-! # Measurability of variation over a countably enumerated ray family -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamGraphAux

/-- Passage time to a measurably varying vertex. -/
theorem measurable_passageTime_to {α : Type*} [MeasurableSpace α]
    {ω : α → Config} {v : α → Vertex} (hω : Measurable ω) (hv : Measurable v) (x : Vertex) :
    Measurable (fun a => (passageTime (ω a) x (v a) : ℝ)) := by
  have hm : Measurable (fun p : Config × Vertex => (passageTime p.1 x p.2 : ℝ)) :=
    measurable_from_prod_countable_left fun y => Shape.measurable_passageTime_real x y
  exact hm.comp (hω.prodMk hv)

/-- Busemann functions of a measurable family of genuine rays are measurable. -/
theorem measurable_rayCocycle {α : Type*} [MeasurableSpace α]
    {ω : α → Config} {g : α → Ray} (hω : Measurable ω) (hg : Measurable g)
    (hr : ∀ a, g a ∈ rays (ω a) (g a 0)) (x y : Vertex) :
    Measurable (fun a => rayCocycle (ω a) (g a) (hr a) x y) := by
  apply measurable_of_tendsto_metrizable
    (f := fun n a => (passageTime (ω a) x (g a n) : ℝ) - (passageTime (ω a) y (g a n) : ℝ))
  · intro n
    exact (measurable_passageTime_to hω ((measurable_pi_apply n).comp hg) x).sub
      (measurable_passageTime_to hω ((measurable_pi_apply n).comp hg) y)
  · exact tendsto_pi_nhds.mpr fun a => isBusemann_rayCocycle (hr a) x y

/-- The edge variation after replacing the family by a countable enumeration. -/
noncomputable def enumeratedEdgeVariation (E L U : Ray) (g : ℕ → Ray)
    (B : ℕ → Cocycle) (e : EdgeIndex) : ℝ≥0∞ := by
  classical
  exact ⨆ (N : ℕ) (f : Fin (N + 1) → ℕ),
    if PartD.EndsLE E L (g (f 0)) ∧
        (∀ i : Fin N, PartD.EndsLE E (g (f i.castSucc)) (g (f i.succ))) ∧
        PartD.EndsLE E (g (f (Fin.last N))) U then
      ∑ i : Fin N, ENNReal.ofReal |edgeValue (B (f i.succ)) e - edgeValue (B (f i.castSucc)) e|
    else 0

/-- A countable supremum of finite measurable chain variations is measurable. -/
theorem measurable_enumeratedEdgeVariation {α : Type*} [MeasurableSpace α]
    {E L U : α → Ray} {g : ℕ → α → Ray} {B : ℕ → α → Cocycle}
    (hE : Measurable E) (hL : Measurable L) (hU : Measurable U)
    (hg : ∀ k, Measurable (g k)) (hB : ∀ k x y, Measurable (fun a => B k a x y))
    (e : EdgeIndex) :
    Measurable (fun a => enumeratedEdgeVariation (E a) (L a) (U a)
      (fun k => g k a) (fun k => B k a) e) := by
  classical
  unfold enumeratedEdgeVariation
  apply Measurable.iSup
  intro N
  apply Measurable.iSup
  intro f
  apply Measurable.ite
  · simp only [ofPred_and, ofPred_forall]
    exact (measurableSet_endsLE hE hL (hg (f 0))).inter
      ((MeasurableSet.iInter fun i : Fin N =>
        measurableSet_endsLE hE (hg (f i.castSucc)) (hg (f i.succ))).inter
        (measurableSet_endsLE hE (hg (f (Fin.last N))) hU))
  · apply Finset.measurable_sum
    intro i hi
    exact (continuous_abs.measurable.comp ((hB (f i.succ) e.1 (edgeHead e)).sub
      (hB (f i.castSucc) e.1 (edgeHead e)))).ennreal_ofReal
  · exact measurable_const

/-- Enumeration changes only the indices in the supremum defining variation. -/
theorem edgeVariation_eq_enumerated {C : Canon} {J : Chart} {O : OneSided} {ω : Config}
    {ρ : Slope} {g : ℕ → Ray} (hen : varFamily C J O ω ρ = range g)
    (hr : ∀ k, g k ∈ rays ω (g k 0)) (u : Ray) (e : EdgeIndex) :
    edgeVariation C J O ω ρ u e = enumeratedEdgeVariation (C.G J.rStar ω 0)
      (O.Gp ρ ω 0) u g (fun k => rayCocycle ω (g k) (hr k)) e := by
  classical
  unfold edgeVariation enumeratedEdgeVariation
  apply le_antisymm
  · refine iSup_le fun N => iSup_le fun f => iSup_le fun hf => iSup_le fun ho => ?_
    have hex (i : Fin (N + 1)) : ∃ k, g k = f i := by
      have hi : f i ∈ range g := hen ▸ hf i
      exact hi
    choose k hk using hex
    have heq : (fun i => g (k i)) = f := funext hk
    refine le_iSup_of_le N (le_iSup_of_le k ?_)
    have horder : PartD.EndsLE (C.G J.rStar ω 0) (O.Gp ρ ω 0) (g (k 0)) ∧
        (∀ i : Fin N, PartD.EndsLE (C.G J.rStar ω 0) (g (k i.castSucc)) (g (k i.succ))) ∧
        PartD.EndsLE (C.G J.rStar ω 0) (g (k (Fin.last N))) u := by
      simpa only [hk, cutLE] using ho
    rw [ite_eq_left horder]
    apply le_of_eq
    subst f
    rfl
  · refine iSup_le fun N => iSup_le fun f => ?_
    split_ifs with ho
    · have hf : ∀ i : Fin (N + 1), g (f i) ∈ varFamily C J O ω ρ :=
        fun i => hen.symm ▸ mem_range_self (f i)
      exact le_iSup_of_le N (le_iSup_of_le (fun i => g (f i))
        (le_iSup_of_le hf (le_iSup_of_le ho le_rfl)))
    · exact bot_le

end VarParamGraphAux
theorem Route.F737 (hF736 : Stmt.F736) (hF222 : Stmt.F222) : Stmt.F737 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint hXm
  obtain ⟨E₀, hm₀, hf₀, hU₀, g, y, hroot, hgm, hen⟩ :=
    hF736 P hP hμ hQ hC hJ hO Ms Xint hXm
  obtain ⟨E₁, hm₁, hf₁, hOm⟩ := hF222 P hP hμ hQ hC hJ hO
  let E := E₀ ∩ E₁
  have hmE : MeasurableSet E := hm₀.inter hm₁
  have hfE : P Eᶜ = 0 := by
    apply mem_ae_iff.mp
    filter_upwards [mem_ae_iff.mpr hf₀, mem_ae_iff.mpr hf₁] with ω h₀ h₁
    exact ⟨h₀, h₁⟩
  have hU : MeasurableSet {p : Config × Slope | p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} := by
    convert hU₀.inter (hm₁.preimage measurable_fst) using 1
    ext p
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, E]
    tauto
  refine ⟨E, hmE, hfE, hU, ?_⟩
  let U := {p : Config × Slope // p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1}
  have hωm : Measurable (fun p : U => p.1.1) := measurable_fst.comp measurable_subtype_coe
  have hρm : Measurable (fun p : U => p.1.2) := measurable_snd.comp measurable_subtype_coe
  let inc : U → {p : Config × Slope // p.1 ∈ E₀ ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} :=
    fun p => ⟨p.1, p.2.1.1, p.2.2⟩
  have hinc : Measurable inc := measurable_subtype_coe.subtype_mk
  have hG (k : ℕ) : Measurable (fun p : U => g k p.1.1 p.1.2) :=
    measurable_pi_iff.mpr fun n => (hgm k n).comp hinc
  let f : U → ↥E₁ × ↥(slopeSet P ∩ J.int μ) := fun p =>
    (⟨p.1.1, p.2.1.2⟩, ⟨p.1.2, p.2.2.1.1, p.2.2.1.2.1⟩)
  have hfm : Measurable f := hωm.subtype_mk.prodMk hρm.subtype_mk
  have hL : Measurable (fun p : U => O.Gp p.1.2 p.1.1 0) := (hOm 0 0).1.comp hfm
  have hR : Measurable (fun p : U => O.Gm p.1.2 p.1.1 0) := (hOm 0 0).2.1.comp hfm
  have hcut : Measurable (fun p : U => C.G J.rStar p.1.1 0) :=
    ((measurable_pi_apply 0).comp
      (hC _ (hQ.1 (NonCoalescenceAux.rStar_mem_net hQ hJ.1))).1.1.1).comp hωm
  have hr (k : ℕ) (p : U) : g k p.1.1 p.1.2 ∈ rays p.1.1 (g k p.1.1 p.1.2 0) := by
    have he := hen p.1.1 p.2.1.1 p.1.2 p.2.2
    have hmem : g k p.1.1 p.1.2 ∈ varFamily C J O p.1.1 p.1.2 := he.symm ▸ mem_range_self k
    exact hmem.1
  have hB (k : ℕ) (x z : Vertex) :
      Measurable (fun p : U => rayCocycle p.1.1 (g k p.1.1 p.1.2) (hr k p) x z) :=
    VarParamGraphAux.measurable_rayCocycle hωm (hG k) (hr k) x z
  have hV (e : EdgeIndex) : Measurable (fun p : U =>
      edgeVariation C J O p.1.1 p.1.2 (O.Gm p.1.2 p.1.1 0) e) := by
    have hm := VarParamGraphAux.measurable_enumeratedEdgeVariation hcut hL hR hG hB e
    convert hm using 1
    funext p
    exact VarParamGraphAux.edgeVariation_eq_enumerated
      (hen p.1.1 p.2.1.1 p.1.2 p.2.2) (fun k => hr k p) _ e
  unfold varLength varValue
  exact Measurable.tsum fun e => measurable_const.mul (hV e)

end AhlbergHoffman.A2.PartF
