/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Planar.LineFar

/-!
# Winding numbers below the visits of a column, for a line with opposite ends

For a line whose two ends lie eventually on opposite sides of a column, the winding number below
every visit of the column is the difference of the two end values of the half-plane indicator.
-/

@[expose] public section

open Filter SimpleGraph

namespace AhlbergHoffman.Planar

variable {ℓ : ℤ → ℤ × ℤ}

/-- Below every visit of the column of `z`, the winding number of a column-finite line is the
difference of the eventual values of the indicator `colRight z` at its two ends. -/
theorem lineWinding_eq_of_col_below (hadj : ∀ n, squareLattice.Adj (ℓ n) (ℓ (n + 1)))
    (hc : ColumnFinite ℓ) {z : ℤ × ℤ} {a b : ℤ}
    (hlo : ∀ᶠ n : ℕ in atTop, colRight z (ℓ (-(n : ℤ))) = a)
    (hhi : ∀ᶠ n : ℕ in atTop, colRight z (ℓ n) = b)
    (h : ∀ n, (ℓ n).1 = z.1 → z.2 < (ℓ n).2) : lineWinding ℓ z = a - b := by
  have hpt : ∀ n, crossing (ℓ n) (ℓ (n + 1)) z = colRight z (ℓ n) - colRight z (ℓ (n + 1)) := by
    intro n
    apply crossing_eq_colRight_sub_of_gap (hadj n)
    intro he hcol
    rcases hcol with hcol | hcol
    · exact h n hcol
    · rw [he]; exact h (n + 1) hcol
  obtain ⟨K₁, hK₁⟩ := hc.exists_window {z.1, z.1 + 1}
  obtain ⟨a', ha⟩ := hhi.exists_forall_of_atTop
  obtain ⟨b', hb⟩ := hlo.exists_forall_of_atTop
  set K := max K₁ (max a' b') with hK
  rw [lineWinding, finsum_eq_sum_range_add _ (-(K : ℤ)) (2 * K)]
  · simp only [hpt]
    rw [sum_range_sub_int (fun n => colRight z (ℓ n))]
    have e1 : colRight z (ℓ (-(K : ℤ))) = a := hb K (by omega)
    have e2 : colRight z (ℓ (-(K : ℤ) + ((2 * K : ℕ) : ℤ))) = b := by
      rw [show -(K : ℤ) + ((2 * K : ℕ) : ℤ) = ((K : ℕ) : ℤ) by push_cast; ring]
      exact ha K (by omega)
    simp only [e1, e2]
  · intro n hn
    rw [hpt] at hn
    by_cases hn1 : (ℓ n).1 = z.1 ∨ (ℓ n).1 = z.1 + 1
    · have := hK₁ n (by rcases hn1 with h | h <;> simp [h]); omega
    · by_cases hn2 : (ℓ (n + 1)).1 = z.1 ∨ (ℓ (n + 1)).1 = z.1 + 1
      · have := hK₁ (n + 1) (by rcases hn2 with h | h <;> simp [h]); omega
      · exfalso
        apply hn
        have := hadj n
        rw [squareLattice_adj_iff] at this
        unfold colRight
        split_ifs <;> omega

end AhlbergHoffman.Planar
