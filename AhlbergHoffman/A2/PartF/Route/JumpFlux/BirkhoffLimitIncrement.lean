/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpFlux.BirkhoffLimitSites
public import AhlbergHoffman.A2.PartF.Stmt.ConeMonotone

/-! # Measurability and nonnegativity of the jump between Palm sites -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace JumpFluxAux

/-- Extend the jointly Borel jump from its full event and slope domain. -/
theorem exists_measurable_jump (hF222 : Stmt.F222)
    {P : Measure Config} [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∃ (E : Set Config) (f : (Config × Slope) × Vertex → ℝ), MeasurableSet E ∧
      (∀ᵐ ω ∂P, ω ∈ E) ∧ Measurable f ∧ ∀ ω ∈ E, ∀ ρ ∈ slopeSet P ∩ J.int μ,
        ∀ y, f ((ω, ρ), y) = O.Bp ρ ω 0 y - O.Bm ρ ω 0 y := by
  obtain ⟨E, hE, hE0, hj⟩ := hF222 P hP hμ hQ hC hJ hO
  let S := slopeSet P ∩ J.int μ
  have hS : MeasurableSet S := (PartA.isCompact_slopeSet P hP).isClosed.measurableSet.inter
    (OneSidedLimitsAux.measurableSet_chart_int μ J)
  let : StandardBorelSpace E := hE.standardBorel
  let : StandardBorelSpace S := hS.standardBorel
  let p : E × S → Config × Slope := fun z => (z.1.val, z.2.val)
  have hp : Measurable p :=
    (measurable_subtype_coe.comp measurable_fst).prodMk
      (measurable_subtype_coe.comp measurable_snd)
  have hi : Function.Injective p := by
    intro z w h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hext (y : Vertex) : ∃ f : Config × Slope → ℝ, Measurable f ∧
      f ∘ p = fun z : E × S => O.Bp z.2.val z.1.val 0 y - O.Bm z.2.val z.1.val 0 y :=
    (hp.measurableEmbedding hi).exists_measurable_extend ((hj 0 y).2.2.1.sub (hj 0 y).2.2.2.1)
      (fun _ => inferInstance)
  choose f hf he using hext
  refine ⟨E, fun z => f z.2 z.1, hE, ae_iff.mpr hE0,
    measurable_from_prod_countable_left hf, ?_⟩
  intro ω hω ρ hρ y
  exact congrFun (he y) (⟨ω, hω⟩, ⟨ρ, hρ⟩)

/-- Nonnegativity at consecutive horizontal sites follows from the jump lower defect. -/
theorem jump_at_next_site_nonneg (hF258 : Stmt.F258) (hF508 : Stmt.F508)
    {P : Measure Config} [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) {X : Config → Slope → ℤ → Vertex}
    (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, (ω, ρ) ∈ palmSpace μ C J t₀ (H₀ : ℝ) →
      0 ≤ O.Bp ρ ω 0 (X ω ρ 1) - O.Bm ρ ω 0 (X ω ρ 1) := by
  filter_upwards [hF258 P hP hμ hQ hC hJ hO,
    hF508 P hP hμ hQ hC hJ hc H₀ hH₀ hX] with ω h258 h508 ρ hρ hz
  obtain ⟨hmem, hpos, _⟩ := successor_minimal (h508 ρ hz)
  obtain ⟨hlat, hA, _⟩ := hmem
  rw [sub_zero] at hlat
  obtain ⟨k, hk⟩ := hlat
  have he : (0 : ℤ) < ell (H₀ : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by omega) (TelescopingAux.two_le_ell (H₀ : ℝ)))
  have hx1 : (X ω ρ 1).1 = (ell (H₀ : ℝ) : ℤ) * k := congrArg Prod.fst hk
  have hkpos : 1 ≤ k := by rw [hx1] at hpos; nlinarith
  have hsep : (ell (H₀ : ℝ) : ℤ) ≤ (X ω ρ 1).1 - (0 : Vertex).1 := by
    simp only [Prod.fst_zero, sub_zero, hx1]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hkpos he.le
  have hself (x : Vertex) : x ∈ boxK 1 x := by
    simp only [mem_boxK, mem_cubeK, sub_self, Prod.fst_zero, Prod.snd_zero, Int.cast_zero]
    norm_num
  obtain ⟨z₁, z₂, _, _, hb, hn⟩ := h258 (H₀ : ℝ) (by exact_mod_cast hH₀) 0 (X ω ρ 1)
    (by simpa only [Prod.snd_zero] using congrArg Prod.snd hk) hsep (hz.2.1.1 0 (hself 0)) (hA.1 _ (hself _)) ρ hρ
  exact hn.trans hb

end JumpFluxAux
end AhlbergHoffman.A2.PartF
