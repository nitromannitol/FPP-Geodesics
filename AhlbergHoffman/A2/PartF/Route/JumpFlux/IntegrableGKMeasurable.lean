/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpFlux.IntegrableGKSites
public import AhlbergHoffman.A2.PartF.Route.JumpFlux.IntegrableMeasurable

/-!
# A Borel version of the summand of `g_K`

The function
`gKpalm z = ∑_y 1_{x₁(z) = y} 1_{z.2 ∈ 𝒥'(z.1)} ((B_{ρ+} - B_{ρ-})(0, y) ∧ K) 1_{y₁ ≤ K}` is Borel (by the joint Borelness
of `B_{ρ±}` and the Borel partition `firstSiteSet`), bounded by `K`, and equal to the summand of `g_K`
at the points `(ω, ρ) ∈ 𝒳` with `ω` good.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace JumpFluxAux

/-- An indicator is Borel if the function is Borel on the (Borel) set. -/
theorem measurable_indicator_of_restrict {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Zero β] {s : Set α} (hs : MeasurableSet s) {f : α → β}
    (hf : Measurable (fun x : ↥s => f x)) : Measurable (s.indicator f) := by
  classical
  have := Measurable.dite hf (measurable_const (a := (0 : β)) : Measurable
    (fun _ : ↥sᶜ => (0 : β))) hs
  convert this using 1
  ext x
  by_cases h : x ∈ s
  · simp only [h, dite_true, Set.indicator_of_mem]
  · simp only [h, dite_false, Set.indicator_of_notMem, not_false_eq_true]

variable {P : Measure Config} {μ : PlaneNorm} {C : Canon} {J : Chart} {t₀ H : ℝ} {O : OneSided}

/-- The Borel version of the summand of `g_K`. -/
noncomputable def gKpalm (μ : PlaneNorm) (C : Canon) (J : Chart) (t₀ H : ℝ) (O : OneSided)
    (Ω₂ E : Set Config) (J' : Config → Set Slope) (K : ℕ) (z : Config × Slope) : ℝ≥0∞ :=
  ∑' y : Vertex, (firstSiteSet μ C J t₀ H Ω₂ y ∩ {z | z.1 ∈ E} ∩ {z | z.2 ∈ J' z.1}).indicator
    (fun z => ENNReal.ofReal (if y.1 ≤ (K : ℤ) then
      min (O.Bp z.2 z.1 0 y - O.Bm z.2 z.1 0 y) (K : ℝ) else 0)) z

/-- `gKpalm` is Borel. -/
theorem measurable_gKpalm {Ω₂ E : Set Config} {J' : Config → Set Slope}
    (hJ' : IsJumpSubfamily P μ J O J') (hG : MeasurableSet (palmGood μ C J t₀ H Ω₂))
    (hθ : ∀ y : Vertex, Measurable (latticeShift y)) (hE : MeasurableSet E) (K : ℕ)
    (hB : ∀ y : Vertex, Measurable (fun p : ↥E × ↥(slopeSet P ∩ J.int μ) =>
      O.Bp (p.2 : Slope) (p.1 : Config) 0 y - O.Bm (p.2 : Slope) (p.1 : Config) 0 y)) :
    Measurable (gKpalm μ C J t₀ H O Ω₂ E J' K) := by
  refine Measurable.tsum fun y => ?_
  have hW : MeasurableSet (firstSiteSet μ C J t₀ H Ω₂ y ∩ {z | z.1 ∈ E} ∩ {z | z.2 ∈ J' z.1}) :=
    ((measurableSet_firstSiteSet hG hθ y).inter (measurable_fst hE)).inter hJ'.2.2
  refine measurable_indicator_of_restrict hW ?_
  have hmem : ∀ z : ↥(firstSiteSet μ C J t₀ H Ω₂ y ∩ {z | z.1 ∈ E} ∩ {z | z.2 ∈ J' z.1}),
      z.1.2 ∈ slopeSet P ∩ J.int μ := fun z => mem_slopeSet_inter_int_of_mem hJ' z.2.2
  have h1 : Measurable (fun z : ↥(firstSiteSet μ C J t₀ H Ω₂ y ∩ {z | z.1 ∈ E} ∩
      {z | z.2 ∈ J' z.1}) => ((⟨z.1.1, z.2.1.2⟩ : ↥E), (⟨z.1.2, hmem z⟩ : ↥(slopeSet P ∩ J.int μ)))) :=
    Measurable.prodMk
      (Measurable.subtype_mk (measurable_fst.comp measurable_subtype_coe))
      (Measurable.subtype_mk (measurable_snd.comp measurable_subtype_coe))
  have h2 := (hB y).comp h1
  by_cases hy : y.1 ≤ (K : ℤ)
  · simp only [hy, ite_true]
    exact (h2.min measurable_const).ennreal_ofReal
  · simp only [hy, ite_false]
    exact measurable_const

/-- `gKpalm` is bounded by `K`. -/
theorem gKpalm_le (Ω₂ E : Set Config) (J' : Config → Set Slope) (K : ℕ) (z : Config × Slope) :
    gKpalm μ C J t₀ H O Ω₂ E J' K z ≤ ENNReal.ofReal (K : ℝ) := by
  classical
  unfold gKpalm
  by_cases h : ∃ y, z ∈ firstSiteSet μ C J t₀ H Ω₂ y ∩ {z | z.1 ∈ E} ∩ {z | z.2 ∈ J' z.1}
  · obtain ⟨y, hy⟩ := h
    rw [tsum_eq_single y (fun y' hy' => Set.indicator_of_notMem
      (fun h' => hy' (firstSiteSet_unique h'.1.1 hy.1.1)) _), Set.indicator_of_mem hy]
    refine ENNReal.ofReal_le_ofReal ?_
    split_ifs
    · exact min_le_right _ _
    · positivity
  · rw [ENNReal.tsum_eq_zero.2 fun y => Set.indicator_of_notMem (fun h' => h ⟨y, h'⟩) _]
    exact zero_le

/-- At a point `(ω, ρ) ∈ 𝒳` with `ω` good, `gKpalm` is the summand of `g_K`. -/
theorem gKpalm_eq_of_good {Ω₂ E : Set Config} {J' : Config → Set Slope} (K : ℕ)
    {X : Config → Slope → ℤ → Vertex} {ω : Config} {ρ : Slope}
    (hΩ : ∀ y : Vertex, latticeShift y ω ∈ Ω₂) (hωE : ω ∈ E)
    (hz : (ω, ρ) ∈ palmSpace μ C J t₀ H)
    (hA : ∀ y : Vertex, ω ∈ heavyEventA μ C J t₀ H y ↔ latticeShift y ω ∈ heavyEventA μ C J t₀ H 0)
    (hheavy : ∀ y : Vertex, heavyBigeoSlopes μ J t₀ (latticeShift y ω) 0 =
      heavyBigeoSlopes μ J t₀ ω y)
    (hen : IsSiteEnumeration μ C J t₀ H ω ρ (X ω ρ)) :
    gKpalm μ C J t₀ H O Ω₂ E J' K (ω, ρ) = (J' ω).indicator (fun ρ => ENNReal.ofReal
      (if (X ω ρ 1).1 ≤ (K : ℤ) then
        min (O.Bp ρ ω 0 (X ω ρ 1) - O.Bm ρ ω 0 (X ω ρ 1)) (K : ℝ) else 0)) ρ := by
  classical
  unfold gKpalm
  by_cases hρ : ρ ∈ J' ω
  · rw [Set.indicator_of_mem hρ]
    have hmem : (ω, ρ) ∈ firstSiteSet μ C J t₀ H Ω₂ (X ω ρ 1) ∩ {z | z.1 ∈ E} ∩
        {z | z.2 ∈ J' z.1} :=
      ⟨⟨(firstSiteSet_iff hΩ hz hA hheavy hen _).2 rfl, hωE⟩, hρ⟩
    rw [tsum_eq_single (X ω ρ 1) (fun y hy => Set.indicator_of_notMem
      (fun h' => hy ((firstSiteSet_iff hΩ hz hA hheavy hen y).1 h'.1.1)) _),
      Set.indicator_of_mem hmem]
  · rw [Set.indicator_of_notMem hρ]
    exact ENNReal.tsum_eq_zero.2 fun y => Set.indicator_of_notMem (fun h' => hρ h'.2) _

end JumpFluxAux

end AhlbergHoffman.A2.PartF
