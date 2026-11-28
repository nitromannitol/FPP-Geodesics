/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.EscapeHitAux
public import AhlbergHoffman.Infra.RayGlue
public import Mathlib.Order.Filter.Basic

/-!
# Helpers for `ae_exists_oneblock_extension`

Part IV, Section 2.1. Pathwise part of the extension step of `lem:oneblock`:

* `oneblockExtensionLevel`: the event `J_h` of the level-`h` extension (a feasible prescription together with
  the block test of bound `h δ` on `q^σ[k, m]`);
* `oneblockExtension_blockTest_zero`: on a bigeodesic every interval of indices passes the block test with
  `M = 0` (the segment is a geodesic);
* `oneblockExtension_blockTest_mono`: the block test is monotone in `M`;
* `oneblockExtension_mem_level_zero`: a feasible prescription lies in `J_0`;
* `oneblockExtension_of_level_chain`: if `J_h ⊆ J_{h+1}` for all `h`, a feasible prescription extends by the
  block of bound `k`.
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- The event `J_h` of the level-`h` extension of the prescription `(o, S, Bs)` with sign `pos`, target `k`
and level step `δ`. -/
@[expose] def oneblockExtensionLevel (o : ℤ × ℤ) (S : Finset (ℤ × (ℤ × ℤ))) (Bs : List (ℤ × ℤ × ℕ))
    (pos : Bool) (k : ℕ) (δ : ℝ) (h : ℕ) : Set Config :=
  {ω | ∃ m : ℕ, k ≤ m ∧ ∃ q : ℤ → ℤ × ℤ,
    ∃ hq : (∀ j : ℤ, grid.Adj (q j) (q (j + 1))),
    q 0 = o ∧ Function.Injective q ∧ IsBigeodesic ω q ∧ (∀ c ∈ S, q c.1 = c.2) ∧
      (∀ b ∈ Bs, BlockTest ω q hq b.1 b.2.1 (b.2.2 : ℝ)) ∧
      BlockTest ω q hq (if pos then (k : ℤ) else -(m : ℤ)) (if pos then (m : ℤ) else -(k : ℤ))
        ((h : ℝ) * δ)}

/-- On a bigeodesic, every vertex interval `q[a, b]`, `a ≤ b`, passes the block test with `M = 0`: the segment of
`q` from `i` to `j` is a geodesic, so it costs at most any walk between its endpoints. -/
theorem oneblockExtension_blockTest_zero (ω : Config) (q : ℤ → ℤ × ℤ)
    (hq : ∀ k, grid.Adj (q k) (q (k + 1))) (hbi : IsBigeodesic ω q) (a b : ℤ) (hab : a ≤ b) :
    BlockTest ω q hq a b 0 := by
  intro i j hi hj P _
  have hij : i ≤ j := by omega
  rw [escapeHit_lineSegmentCost_eq ω q hq hbi i j hij, add_zero]
  exact_mod_cast AhlbergHoffman.Glue.passageTime_le ω P

/-- The block test is monotone in the bound `M`. -/
theorem oneblockExtension_blockTest_mono {ω : Config} {q : ℤ → ℤ × ℤ}
    {hq : ∀ k, grid.Adj (q k) (q (k + 1))} {a b : ℤ} {M M' : ℝ} (hM : M ≤ M')
    (h : BlockTest ω q hq a b M') : BlockTest ω q hq a b M :=
  fun i j hi hj P hP => (add_le_add_right hM _).trans (h i j hi hj P hP)

/-- A feasible prescription lies in `J_0`: take `m = k` and the same line, the block test of bound `0` holds by
`oneblockExtension_blockTest_zero`. -/
theorem oneblockExtension_mem_level_zero (ω : Config) (o : ℤ × ℤ) (S : Finset (ℤ × (ℤ × ℤ)))
    (Bs : List (ℤ × ℤ × ℕ)) (pos : Bool) (k : ℕ) (δ : ℝ)
    (hfeas : ∃ q : ℤ → ℤ × ℤ, ∃ hq : (∀ j : ℤ, grid.Adj (q j) (q (j + 1))),
        q 0 = o ∧ Function.Injective q ∧ IsBigeodesic ω q ∧ (∀ c ∈ S, q c.1 = c.2) ∧
          ∀ b ∈ Bs, BlockTest ω q hq b.1 b.2.1 (b.2.2 : ℝ)) :
    ω ∈ oneblockExtensionLevel o S Bs pos k δ 0 := by
  obtain ⟨q, hq, h0, hinj, hbi, hS, hB⟩ := hfeas
  refine ⟨k, le_rfl, q, hq, h0, hinj, hbi, hS, hB, ?_⟩
  rw [Nat.cast_zero, zero_mul]
  exact oneblockExtension_blockTest_zero ω q hq hbi _ _ (by cases pos <;> simp)

/-- If `J_h ⊆ J_{h+1}` for all `h`, a feasible prescription extends by the block of bound `k`: it lies in `J_0`,
hence in every `J_h`, and for `h δ ≥ k` the block test of bound `h δ` implies that of bound `k`. -/
theorem oneblockExtension_of_level_chain (ω : Config) (o : ℤ × ℤ) (S : Finset (ℤ × (ℤ × ℤ)))
    (Bs : List (ℤ × ℤ × ℕ)) (pos : Bool) (k : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hstep : ∀ h : ℕ, ω ∈ oneblockExtensionLevel o S Bs pos k δ h →
      ω ∈ oneblockExtensionLevel o S Bs pos k δ (h + 1))
    (hfeas : ∃ q : ℤ → ℤ × ℤ, ∃ hq : (∀ j : ℤ, grid.Adj (q j) (q (j + 1))),
        q 0 = o ∧ Function.Injective q ∧ IsBigeodesic ω q ∧ (∀ c ∈ S, q c.1 = c.2) ∧
          ∀ b ∈ Bs, BlockTest ω q hq b.1 b.2.1 (b.2.2 : ℝ)) :
    ∃ m : ℕ, k ≤ m ∧ ∃ q : ℤ → ℤ × ℤ, ∃ hq : (∀ j : ℤ, grid.Adj (q j) (q (j + 1))),
      q 0 = o ∧ Function.Injective q ∧ IsBigeodesic ω q ∧ (∀ c ∈ S, q c.1 = c.2) ∧
        (∀ b ∈ Bs, BlockTest ω q hq b.1 b.2.1 (b.2.2 : ℝ)) ∧
        BlockTest ω q hq (if pos then (k : ℤ) else -(m : ℤ)) (if pos then (m : ℤ) else -(k : ℤ))
          (k : ℝ) := by
  have hall : ∀ h : ℕ, ω ∈ oneblockExtensionLevel o S Bs pos k δ h := by
    intro h
    induction h with
    | zero => exact oneblockExtension_mem_level_zero ω o S Bs pos k δ hfeas
    | succ h ih => exact hstep h ih
  obtain ⟨h, hh⟩ := exists_nat_ge ((k : ℝ) / δ)
  have hkh : (k : ℝ) ≤ (h : ℝ) * δ := (div_le_iff₀ hδ).1 hh
  obtain ⟨m, hkm, q, hq, h0, hinj, hbi, hS, hB, hT⟩ := hall h
  exact ⟨m, hkm, q, hq, h0, hinj, hbi, hS, hB, oneblockExtension_blockTest_mono hkh hT⟩

end AhlbergHoffman.A2.EndBoundary
