/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpSel.Borel

/-!
# Counting the jump-selected output edges

A finite family is covered by the last-visit prefixes of the finitely many
slopes supplied by JumpIsolation. Each prefix contributes at most 2 L n edges.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace JumpSelAux

/-- A fixed slope contributes at most the length of its unique last-visit prefix. -/
theorem jump_output_fixed_slope_card {O : OneSided} {ω : Config} {x : Vertex}
    {σ : Slope} {L : ℝ} {n : ℕ} (hL : 0 ≤ L) (F : Finset Edge)
    (hF : ∀ e ∈ F, AnchoredExcessRedrawAux.outputCondition O x L n e ω σ) :
    (F.card : ℝ) ≤ 2 * L * n := by
  classical
  by_cases hne : F.Nonempty
  · obtain ⟨e, he⟩ := hne
    obtain ⟨j, hj, hjL, _⟩ := hF e he
    have hp : ∀ f ∈ F, ω ∈ PartB.Transfer.prefixEdgeEvent (fun _ => O.Gp σ ω x) j f := by
      intro f hf
      obtain ⟨k, hk, _, i, hik, hi⟩ := hF f hf
      have hkj : k = j := by
        by_contra hn
        rcases lt_or_gt_of_ne hn with hlt | hgt
        · exact (not_lt_of_ge hj.1) (hk.2 j hlt)
        · exact (not_lt_of_ge hk.1) (hj.2 k hgt)
      subst k
      exact ⟨i, hik, hi⟩
    have hc := PartB.Transfer.card_le_of_prefixEdgeEvent (fun _ => O.Gp σ ω x) j ω F hp
    exact (by exact_mod_cast hc : (F.card : ℝ) ≤ j).trans hjL
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Deterministic count from the finite set of slopes with a jump above κ. -/
theorem jump_output_card_of_finite {P : Measure Config} {μ : PlaneNorm} {J : Chart}
    {O : OneSided} {ω : Config} {a b x : Vertex} {r₁ r₂ : ℚ} {κ L₀ L : ℝ} {n : ℕ}
    (hκ : 0 < κ) (hL₀ : 0 ≤ L₀) (hL : 0 ≤ L)
    (hfin : {σ | σ ∈ slopeSet P ∩ J.int μ ∧ κ < |O.Bp σ ω a b - O.Bm σ ω a b|}.Finite)
    (hcount : ({σ | σ ∈ slopeSet P ∩ J.int μ ∧ κ < |O.Bp σ ω a b - O.Bm σ ω a b|}.ncard : ℝ) * κ ≤
      4 * (passageTime ω a b : ℝ))
    (F : Finset Edge)
    (hF : ∀ e ∈ F, ω ∈ jumpOutput P μ J O a b x r₁ r₂ κ L₀ L n e) :
    (F.card : ℝ) * κ ≤ 4 * L₀ * (2 * L * n) := by
  classical
  by_cases hne : F.Nonempty
  · let S := hfin.toFinset
    let G (σ : Slope) := F.filter (fun e => AnchoredExcessRedrawAux.outputCondition O x L n e ω σ)
    have hcover : F ⊆ S.biUnion G := by
      intro e he
      obtain ⟨_, σ, hσ, _, _, hj, ho⟩ := hF e he
      exact Finset.mem_biUnion.mpr ⟨σ, hfin.mem_toFinset.mpr ⟨hσ, hj⟩,
        Finset.mem_filter.mpr ⟨he, ho⟩⟩
    have hcard : (F.card : ℝ) ≤ (S.card : ℝ) * (2 * L * n) := calc
      (F.card : ℝ) ≤ ((S.biUnion G).card : ℝ) := by exact_mod_cast Finset.card_le_card hcover
      _ ≤ ∑ σ ∈ S, ((G σ).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ σ ∈ S, (2 * L * n) := Finset.sum_le_sum fun σ _ =>
        jump_output_fixed_slope_card hL (G σ) (fun e he => (Finset.mem_filter.mp he).2)
      _ = (S.card : ℝ) * (2 * L * n) := by simp
    obtain ⟨e, he⟩ := hne
    have hT := (hF e he).1
    have hS : (S.card : ℝ) * κ ≤ 4 * L₀ := by
      have heq : S.card = {σ | σ ∈ slopeSet P ∩ J.int μ ∧
          κ < |O.Bp σ ω a b - O.Bm σ ω a b|}.ncard := (Set.ncard_eq_toFinset_card _ hfin).symm
      rw [heq]
      exact hcount.trans (by linarith)
    calc
      (F.card : ℝ) * κ ≤ ((S.card : ℝ) * (2 * L * n)) * κ := mul_le_mul_of_nonneg_right hcard hκ.le
      _ = ((S.card : ℝ) * κ) * (2 * L * n) := by ring
      _ ≤ (4 * L₀) * (2 * L * n) := mul_le_mul_of_nonneg_right hS (by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity

end JumpSelAux
end AhlbergHoffman.A2.PartF
