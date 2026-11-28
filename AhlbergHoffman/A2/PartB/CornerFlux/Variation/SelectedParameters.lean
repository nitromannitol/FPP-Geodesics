/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Ranked
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Endpoints

/-! # Strict interior placement and order of the selected variation parameters -/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- The countable formula gives positive total length and places every
selected interior end strictly inside it. These are consequences of the
canonical unique-tight-successor bridge, rather than assumptions. -/
theorem selected_variation_parameters {P : Measure Config}
    {Ga Gb : Config → Vertex → Ray} (hfacts : GapFacts P Ga Gb)
    {ω : Config} (hω : IsMetricConfig ω)
    (hGa : ∀ x, Ga ω x ∈ rays ω x) (hGb : ∀ x, Gb ω x ∈ rays ω x)
    (hca : ∀ x y, Coalesce (Ga ω x) (Ga ω y))
    (hcb : ∀ x y, Coalesce (Gb ω x) (Gb ω y)) {σ : ℕ → Ray}
    (hσ : ∀ n, Interior Ga Gb ω (σ n 0) (σ n))
    (hpos : ∀ n, 0 < endRank (Ga ω 0) σ (σ n)) {C : ℕ → Cocycle}
    (hC : ∀ n, IsBusemann ω (σ n) (C n)) {Ba Bb : Cocycle}
    (hBa : IsBusemann ω (Ga ω 0) Ba) (hBb : IsBusemann ω (Gb ω 0) Bb)
    (hsum : Summable (fun e : EdgeIndex =>
      edgeCoeff e * (passageTime ω e.1 (edgeHead e) : ℝ))) :
    let q := withEndpoints 0 2 (fun n => endRank (Ga ω 0) σ (σ n))
    let D := withEndpoints Ba Bb C
    let v := indexedVariationParam q D 0
    0 < v 2 ∧ (∀ n, v (endRank (Ga ω 0) σ (σ n)) ∈ Ioo 0 (v 2)) ∧
      ∀ i j, v (endRank (Ga ω 0) σ (σ i)) < v (endRank (Ga ω 0) σ (σ j)) →
        EndsCCW (Ga ω 0) (σ i) (σ j) := by
  let q := withEndpoints 0 2 (fun n => endRank (Ga ω 0) σ (σ n))
  let D := withEndpoints Ba Bb C
  obtain ⟨B, hB, hBd, hvar⟩ := exists_ranked_cocycle hω (hfacts.variation ω hω)
    (by simpa only [(hGa 0).1] using hGa 0) (by simpa only [(hGb 0).1] using hGb 0)
    (fun n => (hσ n).1) (fun n => interior_global_order hca hcb (hσ n)) hpos hC hBa hBb
  let s := Set.range q
  let M : EdgeIndex → ℝ := fun e => 4 * (passageTime ω e.1 (edgeHead e) : ℝ)
  have hM (e : EdgeIndex) : 0 ≤ M e := mul_nonneg (by norm_num) (NNReal.coe_nonneg _)
  have hbound (e : EdgeIndex) : eVariationOn (fun r => edgeValue (B r) e) s ≤
      ENNReal.ofReal (M e) := hvar e.1 (edgeHead e)
  have hsumM : Summable (fun e => edgeCoeff e * M e) := by
    convert hsum.mul_left 4 using 1
    ext e
    dsimp only [M]
    ring
  have h0 : (0 : ℝ) ∈ s := ⟨0, rfl⟩
  have h2 : (2 : ℝ) ∈ s := ⟨1, rfl⟩
  have hn (n : ℕ) : endRank (Ga ω 0) σ (σ n) ∈ s := ⟨n + 2, rfl⟩
  have hmono := monotoneOn_variationParam hM hbound hsumM h0
  have hv (t : ℝ) (ht : 0 ≤ t) : indexedVariationParam q D 0 t = variationParam B s 0 t :=
    indexedVariationParam_eq_variationParam hB ht
  have hB0 : B 0 = Ba := hB 0
  have hB2 : B 2 = Bb := hB 1
  have hBn (n : ℕ) : B (endRank (Ga ω 0) σ (σ n)) = C n := hB (n + 2)
  have hnot (n : ℕ) := not_endpoint_busemann_of_interior hfacts hω hGa hGb hca hcb hBa hBb (hσ n)
  have hstrict (n : ℕ) :
      indexedVariationParam q D 0 (endRank (Ga ω 0) σ (σ n)) ∈
        Ioo 0 (indexedVariationParam q D 0 2) := by
    rw [hv _ (hpos n).le, hv _ (by norm_num)]
    have hlo := hmono h0 (hn n) (hpos n).le
    rw [variationParam_self] at hlo
    have hhi := hmono (hn n) h2 (endRank_le_two _ _ _)
    constructor
    · apply lt_of_le_of_ne hlo
      intro he
      have heq := eq_cocycle_of_variationParam_eq hM hbound hsumM
        (fun t ht => (hBd t ht).1) h0 (hn n) h0 (by rw [variationParam_self]; exact he.symm)
      rw [hBn n, hB0] at heq
      exact (hnot n).1 (heq ▸ hC n)
    · apply lt_of_le_of_ne hhi
      intro he
      have heq := eq_cocycle_of_variationParam_eq hM hbound hsumM
        (fun t ht => (hBd t ht).1) h0 (hn n) h2 he
      rw [hBn n, hB2] at heq
      exact (hnot n).2 (heq ▸ hC n)
  refine ⟨(hstrict 0).1.trans (hstrict 0).2, hstrict, ?_⟩
  intro i j hij
  have hinner := fun n => interior_global_order hca hcb (hσ n)
  have hnc (n : ℕ) : ¬ Coalesce (Ga ω 0) (σ n) := by
    intro hc
    exact PartA.not_coalesce_of_endsCCW (Glue.isRay_planar hω.1 (hσ n).1.2)
      (Glue.isRay_planar hω.1 (hGa 0).2) (hinner n).rotate (PartA.coalesce_symmetric hc)
  apply (endRank_lt_iff_endsCCW hω (by simpa only [(hGa 0).1] using hGa 0)
    (fun n => (hσ n).1) hnc i j).mp
  by_contra h
  have hle := hmono (hn j) (hn i) (le_of_not_gt h)
  rw [hv _ (hpos i).le, hv _ (hpos j).le] at hij
  exact (not_lt_of_ge hle) hij

end AhlbergHoffman.A2.PartB.CornerFlux
