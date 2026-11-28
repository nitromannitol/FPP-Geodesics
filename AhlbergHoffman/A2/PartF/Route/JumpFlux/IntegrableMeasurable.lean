/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.JumpFlux
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits

/-!
# Measurability of the flux `ξ`

Part (2) of the summability of the flux. On the Borel full event of the
Borel enumeration, `ξ(ω) = ∑_m 1_{dom_m}(ω) 1_{ρ_m(ω) ∈ 𝒥'(ω)} (B_{ρ_m(ω)+} - B_{ρ_m(ω)-})(0, e₁)`,
a countable sum of Borel functions (by the joint Borelness of the cocycles), which is a limit of Borel partial sums
where the sum is absolutely summable.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace JumpFluxAux

/-- A jump subfamily lies in `D ∩ int J`. -/
theorem mem_slopeSet_inter_int_of_mem {P : Measure Config} {μ : PlaneNorm} {J : Chart} {O : OneSided}
    {J' : Config → Set Slope} (hJ' : IsJumpSubfamily P μ J O J') {ω : Config} {ρ : Slope}
    (h : ρ ∈ J' ω) : ρ ∈ slopeSet P ∩ J.int μ :=
  jumpSet_subset P μ J O ω (hJ'.1 ω h)

/-- The partial sums of the enumerated flux are Borel. -/
theorem measurable_enumeratedFlux {P : Measure Config} {μ : PlaneNorm} {J : Chart} {O : OneSided}
    {J' : Config → Set Slope} (hJ' : IsJumpSubfamily P μ J O J') (ρm : ℕ → Config → Slope)
    (hρm : ∀ m, Measurable (ρm m)) (E : Set Config) (hE : MeasurableSet E) (x y : Vertex)
    (hB : Measurable (fun p : ↥E × ↥(slopeSet P ∩ J.int μ) =>
      O.Bp (p.2 : Slope) (p.1 : Config) x y - O.Bm (p.2 : Slope) (p.1 : Config) x y)) (m : ℕ)
    (dom : Set Config) (hdom : MeasurableSet dom) :
    Measurable ((E ∩ dom ∩ {ω | ρm m ω ∈ J' ω}).indicator
      (fun ω => O.Bp (ρm m ω) ω x y - O.Bm (ρm m ω) ω x y)) := by
  classical
  have hS : MeasurableSet (E ∩ dom ∩ {ω | ρm m ω ∈ J' ω}) :=
    (hE.inter hdom).inter (hJ'.2.2.preimage (measurable_id.prodMk (hρm m)))
  have hf : Measurable (fun ω : ↥(E ∩ dom ∩ {ω | ρm m ω ∈ J' ω}) =>
      O.Bp (ρm m ω) ω x y - O.Bm (ρm m ω) ω x y) := by
    have hmem : ∀ ω : ↥(E ∩ dom ∩ {ω | ρm m ω ∈ J' ω}), ρm m ω ∈ slopeSet P ∩ J.int μ :=
      fun ω => mem_slopeSet_inter_int_of_mem hJ' ω.2.2
    have h1 : Measurable (fun ω : ↥(E ∩ dom ∩ {ω | ρm m ω ∈ J' ω}) =>
        ((⟨ω.1, ω.2.1.1⟩ : ↥E), (⟨ρm m ω, hmem ω⟩ : ↥(slopeSet P ∩ J.int μ)))) :=
      Measurable.prodMk (Measurable.subtype_mk measurable_subtype_coe)
        (Measurable.subtype_mk ((hρm m).comp measurable_subtype_coe))
    exact hB.comp h1
  have hg : Measurable (fun _ : ↥(E ∩ dom ∩ {ω | ρm m ω ∈ J' ω})ᶜ => (0 : ℝ)) := measurable_const
  have := Measurable.dite hf hg hS
  convert this using 1
  ext ω
  by_cases h : ω ∈ E ∩ dom ∩ {ω | ρm m ω ∈ J' ω}
  · simp only [h, dite_true, Set.indicator_of_mem]
  · simp only [h, dite_false, Set.indicator_of_notMem, not_false_eq_true]

/-- The sum over a jump subfamily is the sum over the enumeration restricted to the members
of the subfamily (the enumeration has no repetition and covers `𝒥(ω)`). -/
theorem tsum_jumps_eq_tsum_enumeration {P : Measure Config} {μ : PlaneNorm} {J : Chart}
    {O : OneSided} {J' : Config → Set Slope} (hJ' : IsJumpSubfamily P μ J O J')
    (ρm : ℕ → Config → Slope) (dom : ℕ → Set Config) (ω : Config)
    (hen : jumpSet P μ J O ω = {s | ∃ m, ω ∈ dom m ∧ ρm m ω = s})
    (hnd : ∀ m n, ω ∈ dom m → ω ∈ dom n → ρm m ω = ρm n ω → m = n) (f : Slope → ℝ) :
    (Summable (fun ρ : ↥(J' ω) => f ρ) ↔
      Summable (fun m : ℕ => {m | ω ∈ dom m ∧ ρm m ω ∈ J' ω}.indicator
        (fun m => f (ρm m ω)) m)) ∧
    ∑' ρ : ↥(J' ω), f ρ =
      ∑' m : ℕ, {m | ω ∈ dom m ∧ ρm m ω ∈ J' ω}.indicator (fun m => f (ρm m ω)) m := by
  set T : Set ℕ := {m | ω ∈ dom m ∧ ρm m ω ∈ J' ω} with hT
  let g : ↥T → ↥(J' ω) := fun m => ⟨ρm m ω, m.2.2⟩
  have hg : Function.Bijective g := by
    constructor
    · intro m n h
      exact Subtype.ext (hnd m n m.2.1 n.2.1 (congrArg Subtype.val h))
    · intro ρ
      obtain ⟨m, hm, hmρ⟩ : ρ.1 ∈ {s | ∃ m, ω ∈ dom m ∧ ρm m ω = s} :=
        hen ▸ hJ'.1 ω ρ.2
      exact ⟨⟨m, hm, hmρ ▸ ρ.2⟩, Subtype.ext hmρ⟩
  let e : ↥T ≃ ↥(J' ω) := Equiv.ofBijective g hg
  have h1 : ∑' m : ↥T, f (ρm m ω) = ∑' ρ : ↥(J' ω), f ρ := Equiv.tsum_eq e (fun ρ => f ρ)
  have h2 : Summable (fun m : ↥T => f (ρm m ω)) ↔ Summable (fun ρ : ↥(J' ω) => f ρ) :=
    Equiv.summable_iff e (f := fun ρ : ↥(J' ω) => f ρ)
  refine ⟨?_, ?_⟩
  · rw [← h2]
    exact summable_subtype_iff_indicator (f := fun m => f (ρm m ω)) (s := T)
  · rw [← h1]
    exact tsum_subtype T (fun m => f (ρm m ω))

/-- The flux `ξ(ω) = ∑_{ρ ∈ 𝒥'(ω)} (B_{ρ+} - B_{ρ-})(x, y)` is almost everywhere measurable, given
the Borel enumeration of the jumps, the joint Borelness of `B_{ρ±}` and almost sure summability. -/
theorem aemeasurable_flux {P : Measure Config} {μ : PlaneNorm} {J : Chart} {O : OneSided}
    {J' : Config → Set Slope} (hJ' : IsJumpSubfamily P μ J O J') (Ω₂ : Set Config)
    (dom : ℕ → Set Config) (ρm : ℕ → Config → Slope) (hΩ₂ae : ∀ᵐ ω ∂P, ω ∈ Ω₂)
    (hdom : ∀ m, MeasurableSet (dom m)) (hρm : ∀ m, Measurable (ρm m))
    (henum : ∀ ω ∈ Ω₂, jumpSet P μ J O ω = {s | ∃ m, ω ∈ dom m ∧ ρm m ω = s} ∧
      ∀ m n, ω ∈ dom m → ω ∈ dom n → ρm m ω = ρm n ω → m = n)
    (E : Set Config) (hE : MeasurableSet E) (hEae : ∀ᵐ ω ∂P, ω ∈ E) (x y : Vertex)
    (hB : Measurable (fun p : ↥E × ↥(slopeSet P ∩ J.int μ) =>
      O.Bp (p.2 : Slope) (p.1 : Config) x y - O.Bm (p.2 : Slope) (p.1 : Config) x y))
    (hsum : ∀ᵐ ω ∂P, Summable (fun ρ : ↥(J' ω) => O.Bp ρ ω x y - O.Bm ρ ω x y)) :
    AEMeasurable (fun ω => ∑' ρ : ↥(J' ω), (O.Bp ρ ω x y - O.Bm ρ ω x y)) P := by
  classical
  set G : ℕ → Config → ℝ := fun m => (E ∩ dom m ∩ {ω | ρm m ω ∈ J' ω}).indicator
    (fun ω => O.Bp (ρm m ω) ω x y - O.Bm (ρm m ω) ω x y) with hG
  have hGm : ∀ m, Measurable (G m) := fun m =>
    measurable_enumeratedFlux hJ' ρm hρm E hE x y hB m (dom m) (hdom m)
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun n ω => ∑ m ∈ Finset.range n, G m ω)
    (fun n => (Finset.measurable_sum _ (fun m _ => hGm m)).aemeasurable) ?_
  filter_upwards [hΩ₂ae, hEae, hsum] with ω hω hωE hs
  obtain ⟨hen, hnd⟩ := henum ω hω
  have hc := tsum_jumps_eq_tsum_enumeration hJ' ρm dom ω hen hnd
    (fun ρ => O.Bp ρ ω x y - O.Bm ρ ω x y)
  have hGeq : ∀ m, G m ω = {m | ω ∈ dom m ∧ ρm m ω ∈ J' ω}.indicator
      (fun m => O.Bp (ρm m ω) ω x y - O.Bm (ρm m ω) ω x y) m := by
    intro m
    by_cases hm : m ∈ {m | ω ∈ dom m ∧ ρm m ω ∈ J' ω}
    · rw [Set.indicator_of_mem hm, hG]
      have hmem : ω ∈ E ∩ dom m ∩ {ω | ρm m ω ∈ J' ω} := ⟨⟨hωE, hm.1⟩, hm.2⟩
      exact Set.indicator_of_mem hmem _
    · rw [Set.indicator_of_notMem hm, hG]
      refine Set.indicator_of_notMem ?_ _
      rintro ⟨⟨-, h1⟩, h2⟩
      exact hm ⟨h1, h2⟩
  have hsumG : Summable (fun m => G m ω) := by
    simp_rw [hGeq]
    exact hc.1.1 hs
  have h := hsumG.hasSum.tendsto_sum_nat
  rw [show (∑' m, G m ω) = ∑' ρ : ↥(J' ω), (O.Bp ρ ω x y - O.Bm ρ ω x y) by
    simp_rw [hGeq]
    exact hc.2.symm] at h
  exact h

end JumpFluxAux

end AhlbergHoffman.A2.PartF
