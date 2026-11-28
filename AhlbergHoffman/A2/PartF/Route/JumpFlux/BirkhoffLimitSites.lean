/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.BasicMeasurable
public import AhlbergHoffman.A2.PartF.Route.Telescoping.Basic

/-! # Measurable representatives for the next Palm site -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace JumpFluxAux

/-- A Borel relation with at most one value has a measurable extension of its section. -/
theorem measurable_section_of_unique {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace α] [StandardBorelSpace β] [Nonempty β]
    {D : Set (α × β)} (hD : MeasurableSet D)
    (hu : ∀ x y z, (x, y) ∈ D → (x, z) ∈ D → y = z) :
    ∃ f : α → β, Measurable f ∧ ∀ x y, (x, y) ∈ D → f x = y := by
  let : StandardBorelSpace D := hD.standardBorel
  let p : D → α := fun z => z.val.1
  have hp : Measurable p := measurable_fst.comp measurable_subtype_coe
  have hi : Function.Injective p := by
    intro z w h
    apply Subtype.ext
    exact Prod.ext h (hu z.val.1 z.val.2 w.val.2 z.property (by
      change z.val.1 = w.val.1 at h
      rw [h]
      exact w.property))
  obtain ⟨f, hf, he⟩ := (hp.measurableEmbedding hi).exists_measurable_extend
    (g := fun z : D => z.val.2) (measurable_snd.comp measurable_subtype_coe)
    (fun _ => inferInstance)
  exact ⟨f, hf, fun x y h => congrFun he ⟨(x, y), h⟩⟩

/-- The successor is the least site with positive first coordinate. -/
theorem successor_minimal {S : Set Vertex} {x : ℤ → Vertex}
    (hx : IsOrderedEnumeration S x) :
    x 1 ∈ S ∧ 0 < (x 1).1 ∧ ∀ y ∈ S, 0 < y.1 → (x 1).1 ≤ y.1 := by
  have hm := strictMono_int_of_lt_succ hx.2.1
  refine ⟨hx.2.2 ▸ mem_range_self 1, ?_, ?_⟩
  · have h := hm (show (0 : ℤ) < 1 by omega)
    simpa only [hx.1, Prod.fst_zero] using h
  · intro y hy hp
    obtain ⟨m, rfl⟩ := hx.2.2.symm ▸ hy
    have h0 : (x 0).1 < (x m).1 := by simpa only [hx.1, Prod.fst_zero] using hp
    exact hm.monotone (by have := hm.lt_iff_lt.mp h0; omega)

section
variable {P : Measure Config} [IsProbabilityMeasure P] (hP : AssumptionA2 P)
  {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
  {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
  {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (hH₀ : 1 ≤ H₀)
  (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
  {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
  {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)

include hP hμ hQ hC hJ hc hH₀ hA hX hQ₀ in
/-- The next site agrees with a Borel function on the Palm space almost everywhere. -/
theorem exists_measurable_next_site (hF500 : Stmt.F500) (hF503 : Stmt.F503)
    (hF506 : Stmt.F506) (hF508 : Stmt.F508) :
    ∃ x : Config × Slope → Vertex, Measurable x ∧
      ∀ᵐ z ∂Q₀, z ∈ palmSpace μ C J t₀ (H₀ : ℝ) → x z = X z.1 z.2 1 := by
  classical
  obtain ⟨E, _, hEae, hB⟩ := hF503 P hP hμ hQ hC hJ hc H₀ hH₀
  let B := {z : Config × Slope | z.1 ∈ E ∧ z ∈ palmSpace μ C J t₀ (H₀ : ℝ)}
  let D (y : Vertex) : Set (Config × Slope) :=
    {z | y ∈ horizLattice (H₀ : ℝ) ∧ (latticeShift y z.1, z.2) ∈ B}
  have hDm (y : Vertex) : MeasurableSet (D y) := by
    by_cases hy : y ∈ horizLattice (H₀ : ℝ)
    · change MeasurableSet {z : Config × Slope | y ∈ horizLattice (H₀ : ℝ) ∧ (latticeShift y z.1, z.2) ∈ B}
      simp only [hy, true_and]
      exact hB.preimage (((hP.ergodic.1 y).measurable.comp measurable_fst).prodMk measurable_snd)
    · simp only [D, hy, false_and, Set.ofPred_false]
      exact MeasurableSet.empty
  let N : Set ((Config × Slope) × Vertex) := {p |
    p.1 ∈ D p.2 ∧ 0 < p.2.1 ∧ ∀ y : Vertex, p.1 ∈ D y → 0 < y.1 → p.2.1 ≤ y.1}
  have hNm : MeasurableSet N := by
    have hgraph : MeasurableSet {p : (Config × Slope) × Vertex | p.1 ∈ D p.2} := by
      have he : {p : (Config × Slope) × Vertex | p.1 ∈ D p.2} =
          ⋃ y : Vertex, (D y) ×ˢ {y} := by ext p; simp
      rw [he]
      exact MeasurableSet.iUnion fun y => (hDm y).prod (measurableSet_singleton y)
    refine hgraph.inter ((measurableSet_lt measurable_const
      (measurable_fst.comp measurable_snd)).inter ?_)
    change MeasurableSet {p : (Config × Slope) × Vertex | ∀ y : Vertex, p.1 ∈ D y → 0 < y.1 → p.2.1 ≤ y.1}
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun y => ?_
    by_cases hy : 0 < y.1
    · simp only [hy, true_implies]
      convert ((hDm y).preimage measurable_fst).compl.union
          (measurableSet_le (measurable_fst.comp measurable_snd) (measurable_const (a := y.1))) using 1
      ext p
      simp only [mem_union, mem_compl_iff, mem_preimage, mem_ofPred_eq, Function.comp_apply, imp_iff_not_or]
    · simp only [hy, false_implies, implies_true, Set.ofPred_true]
      exact MeasurableSet.univ
  have hu : ∀ z y w, (z, y) ∈ N → (z, w) ∈ N → y = w := by
    intro z y w hy hw
    have h1 := hy.2.2 w hw.1 hw.2.1
    have h2 := hw.2.2 y hy.1 hy.2.1
    have he := le_antisymm h1 h2
    obtain ⟨i, hi⟩ := hy.1.1
    obtain ⟨j, hj⟩ := hw.1.1
    apply Prod.ext he
    exact (congrArg Prod.snd hi).trans (congrArg Prod.snd hj).symm
  obtain ⟨x, hxm, hx⟩ := measurable_section_of_unique hNm hu
  refine ⟨x, hxm, ?_⟩
  have hac := (hF506 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀).2.2.2.2.2.2
  have transfer : ∀ {Ψ : Config → Prop}, (∀ᵐ ω ∂P, Ψ ω) → ∀ᵐ z ∂Q₀, Ψ z.1 :=
    fun h => ae_of_ae_map measurable_fst.aemeasurable (hac.ae_le h)
  have hall : ∀ᵐ ω ∂P, ∀ y : Vertex, latticeShift y ω ∈ E :=
    ae_all_iff.mpr fun y => (hP.ergodic.1 y).quasiMeasurePreserving.ae hEae
  obtain ⟨hheavy, hcov⟩ := hF500 P hP hμ hQ hC hJ (t₀ := t₀)
  filter_upwards [transfer hall, transfer hcov,
    transfer (hF508 P hP hμ hQ hC hJ hc H₀ hH₀ hX)] with z hE hcov henum hz
  have hD (y : Vertex) : z ∈ D y ↔ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) 0 z.2 z.1 := by
    change (y ∈ horizLattice (H₀ : ℝ) ∧ latticeShift y z.1 ∈ E ∧
      z.2 ∈ J.int μ ∧ latticeShift y z.1 ∈ heavyEventA μ C J t₀ (H₀ : ℝ) 0 ∧
      z.2 ∈ heavyBigeoSlopes μ J t₀ (latticeShift y z.1) 0) ↔ _
    rw [hheavy z.1 y, ← (hcov (H₀ : ℝ) y).1]
    simp only [horizontalSet, sub_zero, mem_ofPred_eq, hE y, hz.1, true_and]
  obtain ⟨hsite, hp, hmin⟩ := successor_minimal (henum z.2 hz)
  apply hx z (X z.1 z.2 1)
  exact ⟨(hD _).mpr hsite, hp, fun y hy hpos => hmin y ((hD y).mp hy) hpos⟩
end
end JumpFluxAux
end AhlbergHoffman.A2.PartF
