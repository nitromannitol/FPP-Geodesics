/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamGraph.BorelEnumerationEvent
public import AhlbergHoffman.A2.PartF.Stmt.VarParam
public import AhlbergHoffman.A2.PartF.Stmt.VarParamCovariance

/-!
# Common measurability tools for the marked variation parametrization

Shrinking the full Borel event, restricting measurable maps to smaller subtype domains, and the
measurability of the divergence events along a measurably varying ray.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace VarParamGraphAux

/-- A countable family of full events has a full measurable subevent satisfying the pointwise
conclusion. -/
theorem exists_measurable_full_subset {P : Measure Config} {S : Config → Prop}
    (h : ∀ᵐ ω ∂P, S ω) :
    ∃ E : Set Config, MeasurableSet E ∧ P Eᶜ = 0 ∧ ∀ ω ∈ E, S ω := by
  obtain ⟨E, hE, hm, hS⟩ := h.exists_measurable_mem
  exact ⟨E, hm, mem_ae_iff.mp hE, hS⟩

/-- The complement of an intersection of two full sets is null. -/
theorem compl_inter_null {P : Measure Config} {E₁ E₂ : Set Config} (h₁ : P E₁ᶜ = 0)
    (h₂ : P E₂ᶜ = 0) : P (E₁ ∩ E₂)ᶜ = 0 := by
  rw [compl_inter]
  exact measure_union_null h₁ h₂

/-- Shrinking the Borel event keeps a Borel domain. -/
theorem measurableSet_dom_mono {β : Type*} [MeasurableSpace β] {E₀ E : Set Config}
    {R : Config × β → Prop} (hE : MeasurableSet E) (hsub : E ⊆ E₀)
    (h : MeasurableSet {a : Config × β | a.1 ∈ E₀ ∧ R a}) :
    MeasurableSet {a : Config × β | a.1 ∈ E ∧ R a} := by
  have : {a : Config × β | a.1 ∈ E ∧ R a} =
      {a : Config × β | a.1 ∈ E₀ ∧ R a} ∩ (Prod.fst ⁻¹' E) := by
    ext a
    exact ⟨fun ha => ⟨⟨hsub ha.1, ha.2⟩, ha.1⟩, fun ha => ⟨ha.2, ha.1.2⟩⟩
  rw [this]
  exact h.inter (hE.preimage measurable_fst)

/-- Restricting a measurable map to a smaller subtype domain. -/
theorem measurable_subtype_mono {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {p q : α → Prop} (hpq : ∀ a, q a → p a) {f : α → β}
    (hf : Measurable (fun a : {a // p a} => f a.1)) :
    Measurable (fun a : {a // q a} => f a.1) :=
  hf.comp (measurable_subtype_coe.subtype_mk (h := fun a => hpq a.1 a.2))

/-- A measurable set of a measurable subtype, viewed in the ambient space. -/
theorem measurableSet_of_subtype {α : Type*} [MeasurableSpace α] {p : α → Prop}
    (hp : MeasurableSet {a | p a}) {S : Set {a // p a}} (hS : MeasurableSet S) :
    MeasurableSet {a | ∃ h : p a, (⟨a, h⟩ : {a // p a}) ∈ S} := by
  have hi := (MeasurableEmbedding.subtype_coe hp).measurableSet_image.mpr hS
  convert hi using 1
  ext a
  constructor
  · rintro ⟨h, hs⟩
    exact ⟨⟨a, h⟩, hs, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b.2, hb⟩

/-- A real sequence tends to `+∞` iff it eventually exceeds every natural number. -/
theorem tendsto_atTop_iff_nat {f : ℕ → ℝ} :
    Tendsto f atTop atTop ↔ ∀ M : ℕ, ∃ N : ℕ, ∀ m, N ≤ m → (M : ℝ) ≤ f m := by
  rw [tendsto_atTop_atTop]
  constructor
  · intro h M
    exact h M
  · intro h b
    obtain ⟨M, hM⟩ := exists_nat_ge b
    obtain ⟨N, hN⟩ := h M
    exact ⟨N, fun m hm => hM.trans (hN m hm)⟩

/-- Divergence along a measurably varying ray of a measurably varying function is a Borel event. -/
theorem measurableSet_divergesAlong {α : Type*} [MeasurableSpace α] {γ : α → Ray}
    {F : α → Vertex → ℝ} (hγ : Measurable γ) (hF : ∀ z, Measurable (fun a => F a z)) :
    MeasurableSet {a | divergesAlong (γ a) (F a)} := by
  have hm (m : ℕ) : Measurable (fun a => F a (γ a m)) := by
    have h1 : Measurable (fun p : α × Vertex => F p.1 p.2) :=
      measurable_from_prod_countable_left fun z => hF z
    exact h1.comp (measurable_id.prodMk ((measurable_pi_apply m).comp hγ))
  have : {a | divergesAlong (γ a) (F a)} =
      ⋂ M : ℕ, ⋃ N : ℕ, ⋂ m : ℕ, {a | N ≤ m → (M : ℝ) ≤ F a (γ a m)} := by
    ext a
    simp only [mem_ofPred_eq, divergesAlong, tendsto_atTop_iff_nat, mem_iInter, mem_iUnion]
  rw [this]
  refine MeasurableSet.iInter fun M => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun m => ?_
  by_cases h : N ≤ m
  · have : {a | N ≤ m → (M : ℝ) ≤ F a (γ a m)} = {a | (M : ℝ) ≤ F a (γ a m)} := by
      ext a
      exact ⟨fun H => H h, fun H _ => H⟩
    rw [this]
    exact measurableSet_le measurable_const (hm m)
  · have : {a | N ≤ m → (M : ℝ) ≤ F a (γ a m)} = univ := by
      ext a
      simp only [mem_ofPred_eq, h, false_imp_iff, mem_univ]
    rw [this]
    exact MeasurableSet.univ

end VarParamGraphAux

end AhlbergHoffman.A2.PartF
