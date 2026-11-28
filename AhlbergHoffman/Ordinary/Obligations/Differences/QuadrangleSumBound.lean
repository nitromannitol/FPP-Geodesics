/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess

/-!
# The telescoping bound (7.2)

Source: Part I, Section 7 ((7.2): b_i nonincreasing, V_{i,m}, exact telescoping sum and the split bound).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The telescoping bound (7.2)** (Part I, Section 7). Let `D` be a symmetric function on `ℤ × ℤ` with
`D s s = 0`, the triangle inequality and the quadrangle inequality `D(s,v) + D(t,u) ≤ D(s,u) + D(t,v)` for
`s ≤ t ≤ u ≤ v`. For a period `N`, `1 ≤ m ≤ k` and `h ≥ 0` the excess `D(-kN, 0) + D(0, h) - D(-kN, h)` is at most
`∑_{i=-k}^{-m} V_{i,m} + 2 ∑_{i=-m+1}^{-1} D(iN, (i+1)N)`, where
`V_{i,m} = b_i((i+m)N) - inf_{h' ≥ (i+m)N} b_i(h')` and `b_i(h) = D(iN, h) - D((i+1)N, h)`. -/
theorem sum_bound_of_quadrangle (N : ℕ+) (D : ℤ → ℤ → ℝ) (hD0 : ∀ s, D s s = 0) (hsymm : ∀ s t, D s t = D t s)
    (htri : ∀ s t u, D s u ≤ D s t + D t u)
    (hquad : ∀ s t u v, s ≤ t → t ≤ u → u ≤ v → D s v + D t u ≤ D s u + D t v) (m k : ℕ) (hm : 1 ≤ m)
    (hmk : m ≤ k) (h : ℤ) (hh : 0 ≤ h) :
    D (-(k : ℤ) * N) 0 + D 0 h - D (-(k : ℤ) * N) h ≤
      ∑ i ∈ Finset.Icc (-(k : ℤ)) (-(m : ℤ)),
          ((D (i * N) ((i + m) * N) - D ((i + 1) * N) ((i + m) * N)) -
            ⨅ h' : ℕ, (D (i * N) ((i + m) * N + h') - D ((i + 1) * N) ((i + m) * N + h'))) +
        2 * ∑ i ∈ Finset.Icc (-(m : ℤ) + 1) (-1), D (i * N) ((i + 1) * N) := by
  classical
  let b : ℤ → ℤ → ℝ := fun i t => D (i * N) t - D ((i + 1) * N) t
  have hlo (i t : ℤ) : -D (i * N) ((i + 1) * N) ≤ b i t := by
    dsimp [b]
    have ht := htri ((i + 1) * N) (i * N) t
    rw [hsymm ((i + 1) * N) (i * N)] at ht
    linarith only [ht]
  have hhi (i t : ℤ) : b i t ≤ D (i * N) ((i + 1) * N) := by
    dsimp [b]
    linarith only [htri (i * N) ((i + 1) * N) t]
  have hmono (i u v : ℤ) (hu : (i + 1) * N ≤ u) (huv : u ≤ v) :
      b i v ≤ b i u := by
    have hi : i * (N : ℤ) ≤ (i + 1) * N :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have ht := hquad (i * N) ((i + 1) * N) u v hi hu huv
    dsimp [b]
    linarith only [ht]
  have htel (n : ℕ) :
      (∑ i ∈ Finset.Icc (-(n : ℤ)) (-1), (b i 0 - b i h)) =
        D (-(n : ℤ) * N) 0 + D 0 h - D (-(n : ℤ) * N) h := by
    induction n with
    | zero => simp [hD0]
    | succ n ih =>
      have he : Finset.Icc (-((n + 1 : ℕ) : ℤ)) (-1) =
          insert (-((n + 1 : ℕ) : ℤ)) (Finset.Icc (-(n : ℤ)) (-1)) := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_insert]
        push_cast
        omega
      rw [he, Finset.sum_insert, ih]
      · dsimp [b]
        have hn : (-((n : ℤ) + 1) + 1) * (N : ℤ) = -(n : ℤ) * N := by
          ring
        rw [hn]
        ring
      · simp only [Finset.mem_Icc]
        push_cast
        omega
  have hsmall (i : ℤ) (hi : i ≤ -(m : ℤ)) :
      b i 0 - b i h ≤ b i ((i + m) * N) - ⨅ n : ℕ, b i ((i + m) * N + n) := by
    have hmz : (1 : ℤ) ≤ m := by exact_mod_cast hm
    have ha : (i + m) * (N : ℤ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity)
    have hab : (i + 1) * (N : ℤ) ≤ (i + m) * N :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have hb := hmono i ((i + m) * N) 0 hab ha
    have hbd : BddBelow (Set.range (fun n : ℕ => b i ((i + m) * N + n))) := by
      refine ⟨-D (i * N) ((i + 1) * N), ?_⟩
      rintro x ⟨n, rfl⟩
      exact hlo i _
    have hn : (i + m) * (N : ℤ) + (h - (i + m) * N).toNat = h := by
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    have hc := ciInf_le hbd (h - (i + m) * N).toNat
    rw [hn] at hc
    linarith only [hb, hc]
  have hlarge (i : ℤ) : b i 0 - b i h ≤ 2 * D (i * N) ((i + 1) * N) := by
    linarith only [hhi i 0, hlo i h]
  have hsplit : Finset.Icc (-(k : ℤ)) (-1) =
      Finset.Icc (-(k : ℤ)) (-(m : ℤ)) ∪ Finset.Icc (-(m : ℤ) + 1) (-1) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_union]
    constructor <;> intro hi <;> omega
  have hdisj : Disjoint (Finset.Icc (-(k : ℤ)) (-(m : ℤ)))
      (Finset.Icc (-(m : ℤ) + 1) (-1)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [Finset.mem_Icc] at hi hj
    omega
  rw [← htel k, hsplit, Finset.sum_union hdisj]
  change (∑ i ∈ Finset.Icc (-(k : ℤ)) (-(m : ℤ)), (b i 0 - b i h)) +
      (∑ i ∈ Finset.Icc (-(m : ℤ) + 1) (-1), (b i 0 - b i h)) ≤ _
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i hi
    exact hsmall i (Finset.mem_Icc.mp hi).2
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hlarge i

end AhlbergHoffman.Ordinary
