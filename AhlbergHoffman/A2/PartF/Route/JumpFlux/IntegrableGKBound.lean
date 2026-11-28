/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpFlux.IntegrableFluxSummand
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem

/-!
# The pointwise bounds on `g_K`

The summand of `g_K` at a heavy slope of `A_{H₀}(0)` lies in
`[0, K]` (by the jump lower defect for the sites `0`, `x₁`), so `0 ≤ g_K ≤ K |𝒥'(ω) ∩ Sbi^heavy(0; ω)|`, and every
heavy slope is counted in some `N_{e₀}(H₀; ω)`, `e₀ ∋ 0`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace JumpFluxAux

variable {P : Measure Config} {μ : PlaneNorm} {C : Canon} {J : Chart} {t₀ : ℝ} {O : OneSided}
  {X : Config → Slope → ℤ → Vertex}

/-- The summand of `g_K` at a heavy slope lies in `[0, K]`. -/
theorem gKsummand_mem_Icc {H₀ : ℝ} (hH₀ : 1 ≤ H₀) (K : ℕ) {ω : Config} {ρ : Slope}
    (hsite : (ω, ρ) ∈ palmSpace μ C J t₀ H₀ → IsSiteEnumeration μ C J t₀ H₀ ω ρ (X ω ρ))
    (hρH : ρ ∈ heavyBigeoSlopes μ J t₀ ω 0)
    (hnn : ∀ H : ℝ, 1 ≤ H → ∀ x y : Vertex, y.2 = x.2 → (ell H : ℤ) ≤ y.1 - x.1 →
      coneHeight C J ω x ≤ (H : EReal) → coneHeight C J ω y ≤ (H : EReal) →
        0 ≤ O.Bp ρ ω x y - O.Bm ρ ω x y) :
    0 ≤ gKsummand μ C J t₀ H₀ O X K ω ρ ∧ gKsummand μ C J t₀ H₀ O X K ω ρ ≤ K := by
  by_cases hAω : ω ∈ heavyEventA μ C J t₀ H₀ 0
  · have hpalm : (ω, ρ) ∈ palmSpace μ C J t₀ H₀ := ⟨hρH.1, hAω, hρH⟩
    have hen := hsite hpalm
    have h0S : (0 : Vertex) ∈ horizontalSet μ C J t₀ H₀ 0 ρ ω :=
      hen.2.2 ▸ ⟨0, hen.1⟩
    have h1S : X ω ρ 1 ∈ horizontalSet μ C J t₀ H₀ 0 ρ ω := hen.2.2 ▸ mem_range_self 1
    have hlt : (0 : Vertex).1 < (X ω ρ 1).1 := by
      have := hen.2.1 0
      rwa [hen.1] at this
    have hnn' := nonneg_increment_of_sites hnn hH₀ (horizontalSet μ C J t₀ H₀ 0 ρ ω)
      (fun y hy => mem_horizLattice_of_mem_horizontalSet hy)
      (fun y hy => coneHeight_le_of_mem_horizontalSet hy) h0S h1S hlt
    simp only [gKsummand, Set.indicator_of_mem hAω, one_mul]
    split_ifs
    · exact ⟨le_min hnn' (by positivity), min_le_right _ _⟩
    · exact ⟨le_refl _, by positivity⟩
  · simp only [gKsummand, Set.indicator_of_notMem hAω, zero_mul]
    exact ⟨le_refl _, by positivity⟩

/-- A nonnegative family bounded by `K` has `[0, ∞]`-sum at most `K` times the cardinality. -/
theorem ofReal_tsum_le_encard_mul {α : Type*} (T : Set α) (s : ↥T → ℝ) (K : ℕ)
    (h0 : ∀ ρ, 0 ≤ s ρ) (hK : ∀ ρ, s ρ ≤ K) :
    ENNReal.ofReal (∑' ρ, s ρ) ≤ (K : ℝ≥0∞) * (T.encard : ℝ≥0∞) := by
  calc ENNReal.ofReal (∑' ρ, s ρ) ≤ ∑' ρ, ENNReal.ofReal (s ρ) := by
        by_cases hs : Summable s
        · exact (ENNReal.ofReal_tsum_of_nonneg h0 hs).le
        · rw [tsum_eq_zero_of_not_summable hs]
          simp
    _ ≤ ∑' _ρ : ↥T, (K : ℝ≥0∞) := ENNReal.tsum_le_tsum fun ρ =>
        (ENNReal.ofReal_le_ofReal (hK ρ)).trans (by rw [ENNReal.ofReal_natCast])
    _ = (T.encard : ℝ≥0∞) * K := ENNReal.tsum_set_const T K
    _ = (K : ℝ≥0∞) * (T.encard : ℝ≥0∞) := mul_comm _ _

/-- The cardinality of a union is at most the sum of the cardinalities. -/
theorem encard_iUnion_le_tsum {α ι : Type*} (s : ι → Set α) :
    (((⋃ i, s i).encard : ℕ∞) : ℝ≥0∞) ≤ ∑' i, (((s i).encard : ℕ∞) : ℝ≥0∞) := by
  classical
  have h : ∀ t : Set α, (((t.encard : ℕ∞)) : ℝ≥0∞) =
      ∑' x : α, t.indicator (fun _ => (1 : ℝ≥0∞)) x := fun t => by
    rw [← tsum_subtype t (fun _ => (1 : ℝ≥0∞)), ENNReal.tsum_set_const, mul_one]
  simp_rw [h]
  rw [← ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ ⋃ i, s i
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    rw [Set.indicator_of_mem hx]
    calc (1 : ℝ≥0∞) = (s i).indicator (fun _ => (1 : ℝ≥0∞)) x := (Set.indicator_of_mem hi (fun _ => (1 : ℝ≥0∞))).symm
      _ ≤ ∑' i, (s i).indicator (fun _ => (1 : ℝ≥0∞)) x :=
        ENNReal.le_tsum (f := fun i => (s i).indicator (fun _ => (1 : ℝ≥0∞)) x) i
  · rw [Set.indicator_of_notMem hx]
    exact zero_le

/-- Every heavy slope is counted in some `N_{e₀}(H₀; ω)`, `e₀ ∋ 0`: on `A_{H₀}(0)` the number of heavy
slopes is at most `∑_{e₀ ∋ 0} N_{e₀}(H₀; ω)`. -/
theorem encard_heavy_le {H₀ : ℝ} {ω : Config} (hA : ω ∈ heavyEventA μ C J t₀ H₀ 0) :
    ((heavyBigeoSlopes μ J t₀ ω 0).encard : ℝ≥0∞) ≤
      ∑' e₀ : {e : Edge // (0 : Vertex) ∈ (e : Sym2 Vertex)}, heavyEdgeCount μ C J t₀ H₀ e₀ ω := by
  classical
  set sE : {e : Edge // (0 : Vertex) ∈ (e : Sym2 Vertex)} → Set Slope := fun e₀ =>
    {ρ | t₀ < (ω e₀ : ℝ) ∧ ρ ∈ slopesThroughEdge μ J ω e₀} with hsE
  have hsub : heavyBigeoSlopes μ J t₀ ω 0 ⊆ ⋃ e₀, sE e₀ := by
    rintro ρ ⟨hρ, e, h0e, hte, q, hq, hlin, hue⟩
    exact Set.mem_iUnion.2 ⟨⟨e, h0e⟩, hte, hρ, q, hq.2.1, hq.2.2.1, hue, hlin⟩
  have hN : ∀ e₀ : {e : Edge // (0 : Vertex) ∈ (e : Sym2 Vertex)},
      heavyEdgeCount μ C J t₀ H₀ e₀ ω = (((sE e₀).encard : ℕ∞) : ℝ≥0∞) := by
    intro e₀
    unfold heavyEdgeCount
    by_cases ht : t₀ < (ω e₀ : ℝ)
    · have hmem : ω ∈ heavyConeEvent C J t₀ H₀ e₀ := ⟨ht, hA.1⟩
      rw [Set.indicator_of_mem hmem]
      have : sE e₀ = slopesThroughEdge μ J ω e₀ := by
        ext ρ
        exact ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩
      rw [this]
    · have hmem : ω ∉ heavyConeEvent C J t₀ H₀ e₀ := fun h => ht h.1
      rw [Set.indicator_of_notMem hmem]
      have : sE e₀ = ∅ := by
        ext ρ
        exact ⟨fun h => absurd h.1 ht, fun h => h.elim⟩
      rw [this]
      simp
  calc ((heavyBigeoSlopes μ J t₀ ω 0).encard : ℝ≥0∞) ≤ (((⋃ e₀, sE e₀).encard : ℕ∞) : ℝ≥0∞) :=
        ENat.toENNReal_le.2 (Set.encard_le_encard hsub)
    _ ≤ ∑' e₀, (((sE e₀).encard : ℕ∞) : ℝ≥0∞) := encard_iUnion_le_tsum sE
    _ = _ := tsum_congr fun e₀ => (hN e₀).symm

end JumpFluxAux

end AhlbergHoffman.A2.PartF
