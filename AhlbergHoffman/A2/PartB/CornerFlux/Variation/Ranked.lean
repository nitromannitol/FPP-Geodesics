/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Rank
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Sampled
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Order
public import AhlbergHoffman.R418.Rayb.Cocycle

/-! # The real ordered cocycle table with its two canonical endpoints -/

@[expose] public section

open Set
open scoped ENNReal

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- Insert two specified endpoint values before a countable family. -/
def withEndpoints {α : Type*} (a b : α) (f : ℕ → α) : ℕ → α
  | 0 => a
  | 1 => b
  | n + 2 => f n

theorem withEndpoints_consistent {q : ℕ → ℝ} {C : ℕ → Cocycle}
    (hq : ∀ n, q n ∈ Ioo 0 2) (hC : ∀ i j, q i = q j → C i = C j)
    (Ba Bb : Cocycle) : ∀ i j,
      withEndpoints 0 2 q i = withEndpoints 0 2 q j →
        withEndpoints Ba Bb C i = withEndpoints Ba Bb C j := by
  intro i j he
  rcases i with _ | (_ | i) <;> rcases j with _ | (_ | j) <;>
    simp only [withEndpoints] at he ⊢
  all_goals first
    | rfl
    | exact hC _ _ he
    | (exfalso; linarith only [he])
    | (exfalso; linarith only [he, (hq i).1, (hq i).2])
    | (exfalso; linarith only [he, (hq j).1, (hq j).2])

theorem withEndpoints_cyclic_order {E H : Ray} {σ : ℕ → Ray} {q : ℕ → ℝ}
    (hq : ∀ n, q n ∈ Ioo 0 2) (hσ : ∀ n, EndsCCW E (σ n) H)
    (horder : ∀ i j, q i < q j → EndsCCW E (σ i) (σ j)) :
    ∀ i j k, withEndpoints 0 2 q i < withEndpoints 0 2 q j →
      withEndpoints 0 2 q j < withEndpoints 0 2 q k →
        EndsCCW (withEndpoints E H σ i) (withEndpoints E H σ j)
          (withEndpoints E H σ k) := by
  have hb (i : ℕ) : withEndpoints 0 2 q i ∈ Icc 0 2 := by
    rcases i with _ | (_ | i) <;> simp only [withEndpoints, mem_Icc]
    · norm_num
    · norm_num
    · exact ⟨(hq i).1.le, (hq i).2.le⟩
  intro i j k hij hjk
  rcases j with _ | (_ | j)
  · exact ((not_lt_of_ge (hb i).1) hij).elim
  · exact ((not_lt_of_ge (hb k).2) hjk).elim
  · simp only [withEndpoints] at hij hjk ⊢
    rcases i with _ | (_ | i)
    · rcases k with _ | (_ | k)
      · exact ((not_lt_of_ge (hq j).1.le) hjk).elim
      · exact hσ j
      · exact horder j k hjk
    · exact ((not_lt_of_ge (hq j).2.le) hij).elim
    · rcases k with _ | (_ | k)
      · exact ((not_lt_of_ge (hq j).1.le) hjk).elim
      · exact Transfer.endsCCW_trans_at_cut (horder i j hij) (hσ j)
      · exact Transfer.endsCCW_trans_at_cut (horder i j hij) (horder j k hjk)

/-- Genuine selected Busemann fields, indexed by their real ranks and with the
two boundary fields included, form a consistent table with the full circular variation bound. -/
theorem exists_ranked_cocycle {ω : Config} (hω : IsMetricConfig ω)
    (hvar : FiniteCyclicVariation ω) {E H : Ray} {σ : ℕ → Ray}
    (hE : E ∈ rays ω (E 0)) (hH : H ∈ rays ω (H 0))
    (hσ : ∀ n, σ n ∈ rays ω (σ n 0)) (hinside : ∀ n, EndsCCW E (σ n) H)
    (hpos : ∀ n, 0 < endRank E σ (σ n)) {C : ℕ → Cocycle}
    (hC : ∀ n, IsBusemann ω (σ n) (C n)) {Ba Bb : Cocycle}
    (hBa : IsBusemann ω E Ba) (hBb : IsBusemann ω H Bb) :
    ∃ B : ℝ → Cocycle,
      (∀ n, B (withEndpoints 0 2 (fun i => endRank E σ (σ i)) n) = withEndpoints Ba Bb C n) ∧
      (∀ t ∈ Set.range (withEndpoints 0 2 (fun i => endRank E σ (σ i))),
        Additive (B t) ∧ IsDominated ω (B t)) ∧
      ∀ x y, eVariationOn (fun t => B t x y)
        (Set.range (withEndpoints 0 2 (fun i => endRank E σ (σ i)))) ≤
          ENNReal.ofReal (4 * (passageTime ω x y : ℝ)) := by
  have hnc (n : ℕ) : ¬ Coalesce E (σ n) := by
    intro hc
    exact PartA.not_coalesce_of_endsCCW (Glue.isRay_planar hω.1 (hσ n).2)
      (Glue.isRay_planar hω.1 hE.2) (hinside n).rotate (PartA.coalesce_symmetric hc)
  have hq (n : ℕ) : endRank E σ (σ n) ∈ Ioo 0 2 :=
    ⟨hpos n, endRank_selected_lt_two E σ n⟩
  have hc (i j : ℕ) (h : endRank E σ (σ i) = endRank E σ (σ j)) : C i = C j :=
    R418.isBusemann_eq_of_coalesce (hC i) (hC j)
      ((endRank_eq_iff_coalesce hω hE hσ hnc i j).mp h)
  apply exists_sampled_cocycle hvar
    (g := withEndpoints E H σ)
  · intro n
    rcases n with _ | (_ | n) <;> simp only [withEndpoints]
    · exact hE
    · exact hH
    · exact hσ n
  · intro n
    rcases n with _ | (_ | n) <;> simp only [withEndpoints]
    · exact hBa
    · exact hBb
    · exact hC n
  · exact withEndpoints_consistent hq hc Ba Bb
  · exact withEndpoints_cyclic_order hq hinside
      (fun i j hij => (endRank_lt_iff_endsCCW hω hE hσ hnc i j).mp hij)

end AhlbergHoffman.A2.PartB.CornerFlux
