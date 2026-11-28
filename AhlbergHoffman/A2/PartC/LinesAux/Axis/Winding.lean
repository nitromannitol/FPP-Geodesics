/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Planar.LineFar

/-!
# Winding numbers for lines with opposite horizontal ends

These deterministic lemmas complement the far-field lemmas for lines with both ends to the right.
A line running from the left to the right has winding number `-1` below all its visits to a column.
-/

@[expose] public section

open Filter SimpleGraph

namespace AhlbergHoffman.A2.PartC.Axis

open AhlbergHoffman.Planar

/-- Opposite horizontal ends imply that every column is visited only finitely often. -/
theorem columnFinite_of_opposite_tendsto {ℓ : ℤ → ℤ × ℤ}
    (hlo : Tendsto (fun n : ℕ => (ℓ (-(n : ℤ))).1) atTop atBot)
    (hhi : Tendsto (fun n : ℕ => (ℓ n).1) atTop atTop) : ColumnFinite ℓ := by
  intro M
  obtain ⟨a, ha⟩ := (tendsto_atTop.1 hhi (M + 1)).exists_forall_of_atTop
  obtain ⟨b, hb⟩ := (tendsto_atBot.1 hlo (M - 1)).exists_forall_of_atTop
  refine (Set.finite_Icc (-(b : ℤ)) a).subset fun n hn => ?_
  change (ℓ n).1 = M at hn
  constructor
  · by_contra h
    have := hb (-n).toNat (by omega)
    rw [show -(((-n).toNat : ℕ) : ℤ) = n by omega] at this
    omega
  · by_contra h
    have := ha n.toNat (by omega)
    rw [show ((n.toNat : ℕ) : ℤ) = n by omega] at this
    omega

/-- Below a left-to-right line, the upward crossing sum is `-1`. -/
theorem lineWinding_eq_neg_one_of_col_below {ℓ : ℤ → ℤ × ℤ}
    (hadj : ∀ n, squareLattice.Adj (ℓ n) (ℓ (n + 1)))
    (hlo : Tendsto (fun n : ℕ => (ℓ (-(n : ℤ))).1) atTop atBot)
    (hhi : Tendsto (fun n : ℕ => (ℓ n).1) atTop atTop) {z : ℤ × ℤ}
    (h : ∀ n, (ℓ n).1 = z.1 → z.2 < (ℓ n).2) : lineWinding ℓ z = -1 := by
  have hc := columnFinite_of_opposite_tendsto hlo hhi
  have hpt : ∀ n, crossing (ℓ n) (ℓ (n + 1)) z =
      colRight z (ℓ n) - colRight z (ℓ (n + 1)) := by
    intro n
    apply crossing_eq_colRight_sub_of_gap (hadj n)
    intro he hcol
    rcases hcol with hcol | hcol
    · exact h n hcol
    · rw [he]
      exact h (n + 1) hcol
  obtain ⟨K₁, hK₁⟩ := hc.exists_window {z.1, z.1 + 1}
  obtain ⟨a, ha⟩ := (tendsto_atTop.1 hhi (z.1 + 1)).exists_forall_of_atTop
  obtain ⟨b, hb⟩ := (tendsto_atBot.1 hlo z.1).exists_forall_of_atTop
  let K := max K₁ (max a b)
  have hK : ∀ n : ℤ, (ℓ n).1 ∈ ({z.1, z.1 + 1} : Finset ℤ) →
      -(K : ℤ) < n ∧ n + 1 < K := by
    intro n hn
    have := hK₁ n hn
    dsimp [K]
    omega
  rw [lineWinding_eq_crossSum hadj hK, crossSum_truncWalk]
  simp only [hpt]
  rw [sum_range_sub_int (fun n => colRight z (ℓ n))]
  have e1 : colRight z (ℓ (-(K : ℤ))) = 0 := by
    unfold colRight
    rw [ite_eq_right]
    have := hb K (by dsimp [K]; omega)
    omega
  have e2 : colRight z (ℓ (-(K : ℤ) + ((2 * K : ℕ) : ℤ))) = 1 := by
    unfold colRight
    rw [ite_eq_left]
    rw [show -(K : ℤ) + ((2 * K : ℕ) : ℤ) = (K : ℤ) by omega]
    have := ha K (by dsimp [K]; omega)
    omega
  rw [e1, e2]
  norm_num

/-- A truncated walk visits only vertices of the original line. -/
theorem mem_range_of_mem_support_truncWalk {ℓ : ℤ → ℤ × ℤ}
    (hadj : ∀ n, squareLattice.Adj (ℓ n) (ℓ (n + 1))) (K : ℕ) {z : ℤ × ℤ}
    (hz : z ∈ (truncWalk hadj K).support) : z ∈ Set.range ℓ := by
  rw [truncWalk, Walk.support_copy, mem_support_seqWalk_iff] at hz
  obtain ⟨j, _, hj⟩ := hz
  exact ⟨-(K : ℤ) + (0 + j : ℕ), hj⟩

end AhlbergHoffman.A2.PartC.Axis
