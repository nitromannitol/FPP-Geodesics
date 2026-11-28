/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.CovExtend

/-! # Deterministic covariance of ranked variation paths

Two ranked variation paths whose tables correspond order-compatibly under translation are
related by the shifted variation parameter. -/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- The shifted parameter at a node is the parameter of the corresponding node. -/
theorem rParam_node_eq
    {ω : Config} {Ga Gb : Config → Vertex → Ray} {L : ℝ} {B : Config → ℝ → Cocycle}
    {τf : ℕ → ℝ} {σ : ℕ → Ray} {Ba Bb : Cocycle}
    (hVP : VariationPath ω Ga Gb L (B ω) (fun n => τf (n + 2)) σ Ba Bb)
    (hsum : Summable (fun e : EdgeIndex => edgeCoeff e * (passageTime ω e.1 (edgeHead e) : ℝ)))
    (z : Vertex) {q q' : ℕ → ℝ} {D D' : ℕ → Cocycle} {τf' : ℕ → ℝ}
    (hτ : ∀ n, τf n = indexedVariationParam q D 0 (q n))
    (hτ' : ∀ n, τf' n = indexedVariationParam q' D' 0 (q' n))
    (hB : ∀ n, B ω (τf n) = D n) (hI : ∀ n, τf n ∈ Icc 0 L)
    (hmono : ∀ i j, q i ≤ q j → τf i ≤ τf j)
    (hq0 : ∀ i, 0 ≤ q i) (hq0' : ∀ i, 0 ≤ q' i)
    {M : ℕ → ℕ → Prop} (hM1 : ∀ n', ∃ n, M n' n) (hM2 : ∀ n, ∃ n', M n' n)
    (hlt : ∀ i' i j' j, M i' i → M j' j → (q' i' < q' j' ↔ q i < q j))
    (hD : ∀ n' n, M n' n → D' n' = shiftCocycle z (D n))
    {n' n : ℕ} (hnn : M n' n) :
    rParam (fun _ => L) B ω z (τf n) = τf' n' := by
  rw [rParam_eq_tsum hVP hsum z (hI n), hτ']
  have h1 (e : EdgeIndex) : indexedVariation q' (fun k => edgeValue (D' k) e) 0 (q' n') =
      indexedVariation q (fun k => edgeValue (D k) (edgeAdd z e)) 0 (q n) := by
    refine indexedVariation_eq_of_match hM1 hM2 hlt ?_ hq0 hq0' hnn
    intro a b hab
    rw [hD a b hab, edgeValue_shiftCocycle]
  unfold indexedVariationParam
  simp only [h1]
  rw [← tsum_edgeAdd z]
  apply tsum_congr
  intro e
  rw [shiftEdge_edgeAdd, integral_abs_deriv_eq_indexedVariation hVP hsum hτ hB hI hmono n
    (edgeAdd z e)]

/-- Covariance of a ranked variation path under a lattice translation, together with the
endpoint, monotonicity and image identities of the change of parameter. -/
theorem covariance_of_match
    {ω ω' : Config} {Ga Gb : Config → Vertex → Ray} {L L' : ℝ} {B : Config → ℝ → Cocycle}
    {B' : ℝ → Cocycle} {τf τf' : ℕ → ℝ} {σ σ' : ℕ → Ray} {Ba Bb Ba' Bb' : Cocycle}
    (hVP : VariationPath ω Ga Gb L (B ω) (fun n => τf (n + 2)) σ Ba Bb)
    (hVP' : VariationPath ω' Ga Gb L' B' (fun n => τf' (n + 2)) σ' Ba' Bb')
    (hsum : Summable (fun e : EdgeIndex => edgeCoeff e * (passageTime ω e.1 (edgeHead e) : ℝ)))
    (z : Vertex) {q q' : ℕ → ℝ} {D D' : ℕ → Cocycle}
    (hτ : ∀ n, τf n = indexedVariationParam q D 0 (q n))
    (hτ' : ∀ n, τf' n = indexedVariationParam q' D' 0 (q' n))
    (hB : ∀ n, B ω (τf n) = D n) (hB' : ∀ n, B' (τf' n) = D' n)
    (hI : ∀ n, τf n ∈ Icc 0 L) (h1 : τf 1 = L) (h1' : τf' 1 = L')
    (hmono : ∀ i j, q i ≤ q j → τf i ≤ τf j)
    (hq0 : ∀ i, 0 ≤ q i) (hq0' : ∀ i, 0 ≤ q' i)
    {M : ℕ → ℕ → Prop} (hM1 : ∀ n', ∃ n, M n' n) (hM2 : ∀ n, ∃ n', M n' n)
    (hlt : ∀ i' i j' j, M i' i → M j' j → (q' i' < q' j' ↔ q i < q j))
    (hD : ∀ n' n, M n' n → D' n' = shiftCocycle z (D n))
    (hMsel : ∀ n' n, M n' n → (2 ≤ n' ↔ 2 ≤ n)) (hM11 : M 1 1) :
    (∀ t ∈ Icc 0 L, B' (rParam (fun _ => L) B ω z t) = shiftCocycle z (B ω t)) ∧
    rParam (fun _ => L) B ω z 0 = 0 ∧ rParam (fun _ => L) B ω z L = L' ∧
    MonotoneOn (rParam (fun _ => L) B ω z) (Icc 0 L) ∧
    rParam (fun _ => L) B ω z '' Icc 0 L = Icc 0 L' := by
  have hL0 : (0 : ℝ) ≤ L := hVP.length_pos.le
  have hmo := monotoneOn_rParam hVP hsum z
  have hco := continuousOn_rParam hVP hsum z
  have hρ0 : rParam (fun _ => L) B ω z 0 = 0 := rParam_zero _ _ _ _
  have hρL : rParam (fun _ => L) B ω z L = L' := by
    have := rParam_node_eq hVP hsum z hτ hτ' hB hI hmono hq0 hq0' hM1 hM2 hlt hD hM11
    rwa [h1, h1'] at this
  refine ⟨?_, hρ0, hρL, hmo, ?_⟩
  · refine eq_shift_of_nodes z hVP hVP' hco hmo hρ0 hρL
      (fun s u hs hu hsu hgap r hr => rParam_gap hVP hsum z hs hu hsu hgap hr) ?_ ?_
    · intro n
      obtain ⟨m, hm⟩ := hM2 (n + 2)
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by have := (hMsel _ _ hm).mpr (by omega); omega⟩
      refine ⟨k, rParam_node_eq hVP hsum z hτ hτ' hB hI hmono hq0 hq0' hM1 hM2 hlt hD hm, ?_⟩
      rw [hB', hD _ _ hm, hB]
    · intro n'
      obtain ⟨m, hm⟩ := hM1 (n' + 2)
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by have := (hMsel _ _ hm).mp (by omega); omega⟩
      exact ⟨k, rParam_node_eq hVP hsum z hτ hτ' hB hI hmono hq0 hq0' hM1 hM2 hlt hD hm⟩
  · apply subset_antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨hρ0 ▸ hmo ⟨le_rfl, hL0⟩ ht ht.1, hρL ▸ hmo ht ⟨hL0, le_rfl⟩ ht.2⟩
    · intro v hv
      have := intermediate_value_Icc hL0 hco
      rw [hρ0, hρL] at this
      exact this hv

end AhlbergHoffman.A2.PartB.CornerFlux
