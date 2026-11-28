/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Crossing
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.NormExcessAuxTail
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.NormExcessAuxAssembly

/-!
# The mean norm excess of the end vectors

Source: Part I, Section 3 (choice of M and D; the mean norm excess mu(V) - F(V) of the end vectors).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The mean norm excess of the end vectors** (Part I, Section 3). Let `a` be the right derivative `a₊` (`σ = 1`) or
the left derivative `a₋` (`σ = -1`) of the section `t ↦ μ(1, b + t)`, `F = linZ μ(u) a b` and `q < 1`. There are `M, D`
such that, for all large `s`, the excess `μ(V) - F(V)` of the end vectors `V` with `x(V) = D s` and
`r(V) = σ M s ± (l h + R s + 1)` (`h = ⌈(2R + 4) s⌉`; the two sign choices are the vectors `p - A` and `B' - q` of the
strip number `l`) is bounded by numbers `0 ≤ ν_l ≤ C₂ (l + 1) s` (linear in `l`: the linear bound `μ - F ≤ (μ(e₂) + |a|)|r|`) with `∑_{l<L} q^l ν_l ≤ ε s` for every `L`. -/
theorem exists_normExcess_bound (μ : PlaneNorm) (b : ℝ) (_hb : |b| ≤ 1) (a σ : ℝ)
    (hσ : (σ = 1 ∧ a = R413.aRight μ.1 b) ∨ (σ = -1 ∧ a = R413.aLeft μ.1 b)) (R ε q : ℝ) (hR : 0 < R)
    (hε : 0 < ε) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ M D : ℕ, 0 < D ∧ ∃ C₂ : ℝ, ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∃ ν : ℕ → ℝ,
      (∀ l : ℕ, 0 ≤ ν l ∧ ν l ≤ C₂ * (l + 1) * s) ∧
      (∀ (l : ℕ) (V : ℤ × ℤ), V.1 = ((D * s : ℕ) : ℤ) →
        (|R413.rc b V - (σ * M * s + ((l * ⌈(2 * R + 4) * s⌉₊ : ℕ) : ℝ))| ≤ R * s + 1 ∨
          |R413.rc b V - (σ * M * s - ((l * ⌈(2 * R + 4) * s⌉₊ : ℕ) : ℝ))| ≤ R * s + 1) →
        μ.1 (toPlane V) - R413.linZ (μ.1 (R413.dirVec b)) a b V ≤ ν l) ∧
      ∀ L : ℕ, ∑ l ∈ Finset.range L, q ^ l * ν l ≤ ε * s := by
  have hσ' : σ = 1 ∨ σ = -1 := by rcases hσ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  -- the constant `C` of the linear bound and its coefficient `K` on the far strips
  set C : ℝ := μ.1 AhlbergHoffman.Convex.e1 + |a| with hC
  have hC0 : 0 ≤ C := add_nonneg (apply_nonneg _ _) (abs_nonneg _)
  set K : ℝ := C * (2 * (2 * R + 5)) with hK
  have hK0 : 0 ≤ K := by positivity
  -- the number `G` of near strips, from the geometric tail
  obtain ⟨G, hG⟩ := NormExcessAux.exists_tail_le hq0 hq1 (c := ε / (2 * (K + 1))) (by positivity)
  set M : ℕ := ⌈(2 * R + 5) * G + R + 1⌉₊ with hMdef
  have hM1 : (2 * R + 5) * G + R + 1 ≤ M := Nat.le_ceil _
  have hM2 : (M : ℝ) < (2 * R + 5) * G + R + 1 + 1 := Nat.ceil_lt_add_one (by positivity)
  set ε₁ : ℝ := ε / (2 * (G + 1)) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  set ε' : ℝ := ε₁ / (2 * (M + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hδ'⟩ := R413.sub_suppFun_le_of_slope (μ := μ.1) b hε'0
  set D : ℕ := ⌈2 * M / δ⌉₊ + 1 with hD
  have hD0 : 0 < D := Nat.succ_pos _
  have hD1 : 2 * (M : ℝ) ≤ δ * D := by
    have h1 := Nat.le_ceil (2 * (M : ℝ) / δ)
    have h2 : 2 * (M : ℝ) / δ ≤ D := by rw [hD]; push_cast; linarith
    have h3 := (div_le_iff₀ hδ).1 h2
    linarith
  have hε2 : ε' * (2 * M) ≤ ε₁ := by
    rw [hε', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ ε₁ := hε₁0.le
    nlinarith
  refine ⟨M, D, hD0, ε₁ + K, 1, fun s hs => ?_⟩
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  refine ⟨fun l => if l < G then ε₁ * s else K * (l + 1) * s, fun l => ?_, ?_,
    fun L => NormExcessAux.sum_weighted_le hq0 hq1 hε hK0 hε₁ hG L⟩
  · have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have h1 : 0 ≤ ε₁ * s := by positivity
    have h2 : 0 ≤ K * (l + 1) * s := by positivity
    have h3 : ε₁ * s ≤ (ε₁ + K) * (l + 1) * s := by nlinarith [mul_nonneg hK0 hl]
    have h4 : K * (l + 1) * s ≤ (ε₁ + K) * (l + 1) * s := by nlinarith [mul_nonneg hε₁0.le hl]
    by_cases hlG : l < G
    · simp only [hlG, ite_true]
      exact ⟨h1, h3⟩
    · simp only [hlG, ite_false]
      exact ⟨h2, h4⟩
  · intro l V hV hstrip
    by_cases hlG : l < G
    · simp only [hlG, ite_true]
      refine (NormExcessAux.excess_le_near hR hσ hε'0.le hδ' hs hlG hM1 hD0 hD1 hV hstrip).trans ?_
      exact mul_le_mul_of_nonneg_right hε2 hs0
    · simp only [hlG, ite_false]
      exact NormExcessAux.excess_le_far hR hσ' hs (not_lt.1 hlG) hM2 hD0 hV hstrip

end AhlbergHoffman.Ordinary
