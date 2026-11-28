/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Contour.Local
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lines with a linear asymptotic velocity

A two-sided line with `ℓ n = n • (a, b) + o(|n|)` stays in a thin cone around the line through
the origin with direction `(a, b)`, up to a bounded error.
-/

@[expose] public section

open Filter

namespace AhlbergHoffman.A2.PartB.CornerFlux.Separation

open AhlbergHoffman.A2.PartB.CornerFlux

/-- The sum of the absolute values of the coordinates. -/
def nrm (z : Vertex) : ℝ := |(z.1 : ℝ)| + |(z.2 : ℝ)|

/-- The cross product of the velocity `(a, b)` with the point `z`: positive on its left. -/
def psi (a b : ℝ) (z : Vertex) : ℝ := a * z.2 - b * z.1

/-- Two-sided linear asymptotics of a line. -/
def Asym (ℓ : ℤ → Vertex) (a b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℤ, (N : ℝ) ≤ |(n : ℝ)| →
    |((ℓ n).1 : ℝ) - n * a| ≤ ε * |(n : ℝ)| ∧ |((ℓ n).2 : ℝ) - n * b| ≤ ε * |(n : ℝ)|

variable {ℓ : ℤ → Vertex} {a b : ℝ}

theorem nrm_nonneg (z : Vertex) : 0 ≤ nrm z := by unfold nrm; positivity

/-- Away from a bounded set, the first coordinate grows linearly in `|n|`. -/
theorem Asym.abs_fst_ge (hA : Asym ℓ a b) (ha : a ≠ 0) :
    ∃ N : ℕ, ∀ n : ℤ, (N : ℝ) ≤ |(n : ℝ)| → |a| / 2 * |(n : ℝ)| ≤ |((ℓ n).1 : ℝ)| := by
  have ha' : 0 < |a| := abs_pos.2 ha
  obtain ⟨N, hN⟩ := hA (|a| / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := (hN n hn).1
  have h2 : |(n : ℝ) * a| = |(n : ℝ)| * |a| := abs_mul _ _
  have h3 : |(n : ℝ) * a| ≤ |((ℓ n).1 : ℝ)| + |((ℓ n).1 : ℝ) - n * a| := by
    have e : ((ℓ n).1 : ℝ) - (((ℓ n).1 : ℝ) - n * a) = n * a := by ring
    have := abs_sub ((ℓ n).1 : ℝ) (((ℓ n).1 : ℝ) - n * a)
    rwa [e] at this
  nlinarith [abs_nonneg (n : ℝ)]

/-- The velocity cone: the cross product of a point of the line with the velocity is
sublinear in the size of the point. -/
theorem Asym.cone (hA : Asym ℓ a b) (ha : a ≠ 0) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ n : ℤ, |psi a b (ℓ n)| ≤ δ * nrm (ℓ n) + C := by
  intro δ hδ
  have ha' : 0 < |a| := abs_pos.2 ha
  obtain ⟨N₁, hN₁⟩ := hA.abs_fst_ge ha
  set K : ℝ := |a| + |b| + 1 with hK
  have hKpos : 0 < K := by positivity
  set ε : ℝ := min (|a| / 2) (δ * |a| / (2 * K)) with hε
  have hεpos : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hA ε hεpos
  set N : ℕ := max N₁ N₂
  have hbig : ∀ n : ℤ, (N : ℝ) ≤ |(n : ℝ)| → |psi a b (ℓ n)| ≤ δ * nrm (ℓ n) := by
    intro n hn
    have hn1 : (N₁ : ℝ) ≤ |(n : ℝ)| := le_trans (by exact_mod_cast le_max_left _ _) hn
    have hn2 : (N₂ : ℝ) ≤ |(n : ℝ)| := le_trans (by exact_mod_cast le_max_right _ _) hn
    obtain ⟨e1, e2⟩ := hN₂ n hn2
    have hf := hN₁ n hn1
    have hψ : |psi a b (ℓ n)| ≤ ε * K * |(n : ℝ)| := by
      have : psi a b (ℓ n) = a * (((ℓ n).2 : ℝ) - n * b) - b * (((ℓ n).1 : ℝ) - n * a) := by
        unfold psi; ring
      rw [this]
      calc |a * (((ℓ n).2 : ℝ) - n * b) - b * (((ℓ n).1 : ℝ) - n * a)|
          ≤ |a * (((ℓ n).2 : ℝ) - n * b)| + |b * (((ℓ n).1 : ℝ) - n * a)| := abs_sub _ _
        _ = |a| * |((ℓ n).2 : ℝ) - n * b| + |b| * |((ℓ n).1 : ℝ) - n * a| := by
            rw [abs_mul, abs_mul]
        _ ≤ |a| * (ε * |(n : ℝ)|) + |b| * (ε * |(n : ℝ)|) := by gcongr
        _ ≤ ε * K * |(n : ℝ)| := by
            rw [hK]; nlinarith [abs_nonneg (n : ℝ), abs_nonneg a, abs_nonneg b]
    have hnrm : |a| / 2 * |(n : ℝ)| ≤ nrm (ℓ n) := by
      unfold nrm; linarith [abs_nonneg (((ℓ n).2 : ℤ) : ℝ)]
    have hεle : ε ≤ δ * |a| / (2 * K) := min_le_right _ _
    have h5 : ε * K * |(n : ℝ)| ≤ δ * nrm (ℓ n) := by
      have h6 : ε * K ≤ δ * |a| / 2 := by
        have := mul_le_mul_of_nonneg_right hεle hKpos.le
        have e : δ * |a| / (2 * K) * K = δ * |a| / 2 := by field_simp
        linarith
      calc ε * K * |(n : ℝ)| ≤ δ * |a| / 2 * |(n : ℝ)| :=
            mul_le_mul_of_nonneg_right h6 (abs_nonneg _)
        _ = δ * (|a| / 2 * |(n : ℝ)|) := by ring
        _ ≤ δ * nrm (ℓ n) := mul_le_mul_of_nonneg_left hnrm hδ.le
    linarith
  obtain ⟨C, hC⟩ : BddAbove ((fun n : ℤ => |psi a b (ℓ n)|) '' Set.Icc (-(N : ℤ)) N) :=
    Set.Finite.bddAbove (Set.Finite.image _ (Set.finite_Icc _ _))
  refine ⟨max C 0, fun n => ?_⟩
  by_cases hn : (N : ℝ) ≤ |(n : ℝ)|
  · have := hbig n hn
    have := nrm_nonneg (ℓ n)
    linarith [le_max_right C 0]
  · rw [not_le] at hn
    have hmem : n ∈ Set.Icc (-(N : ℤ)) N := by
      rw [Set.mem_Icc]
      have : |n| < N := by exact_mod_cast (by simpa [Int.cast_abs] using hn : ((|n| : ℤ) : ℝ) < N)
      constructor <;> linarith [abs_lt.1 this]
    have h1 := hC ⟨n, hmem, rfl⟩
    have := nrm_nonneg (ℓ n)
    have := mul_nonneg hδ.le this
    linarith [le_max_left C 0]

end AhlbergHoffman.A2.PartB.CornerFlux.Separation
