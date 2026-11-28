/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Planar

/-!
# Bounds for finite lattice paths in boxes

Coordinate bounds for the initial segment of a square-lattice ray, used by the finite polygon
through a window of a line.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartC.LinePolygon

open AhlbergHoffman.Planar

theorem coords_bounded_by_steps {f : ℕ → ℤ × ℤ} {x : ℤ × ℤ}
    (hf0 : f 0 = x) (hf : ∀ n, squareLattice.Adj (f n) (f (n + 1))) (i : ℕ) :
    -(abs x.1 + (i : ℤ)) ≤ (f i).1 ∧ (f i).1 ≤ abs x.1 + (i : ℤ) ∧
      -(abs x.2 + (i : ℤ)) ≤ (f i).2 ∧ (f i).2 ≤ abs x.2 + (i : ℤ) := by
  induction i with
  | zero =>
      simp only [Nat.cast_zero, add_zero]
      rw [hf0]
      constructor
      · simpa only [neg_neg] using neg_le_neg (neg_le_abs x.1)
      constructor
      · exact le_abs_self _
      constructor
      · simpa only [neg_neg] using neg_le_neg (neg_le_abs x.2)
      · exact le_abs_self _
  | succ i ih =>
      have ha := hf i
      rw [squareLattice_adj_iff] at ha
      rcases ih with ⟨h1, h2, h3, h4⟩
      rcases ha with h | h | h | h <;> constructor <;> omega

theorem inBox_of_prefix_index {f : ℕ → ℤ × ℤ} {x : ℤ × ℤ} {r : ℤ} {K i : ℕ}
    (hf0 : f 0 = x) (hf : ∀ n, squareLattice.Adj (f n) (f (n + 1)))
    (h1 : abs x.1 + (K : ℤ) < r) (h2 : abs x.2 + (K : ℤ) < r) (hi : i ≤ K) :
    InBox r (f i) := by
  obtain ⟨h1lo, h1hi, h2lo, h2hi⟩ := coords_bounded_by_steps hf0 hf i
  unfold InBox
  constructor <;> omega

theorem inBox_mono {r₀ r : ℤ} {z : ℤ × ℤ} (hr : r₀ < r) (hz : InBox r₀ z) :
    InBox r z := by
  unfold InBox at hz ⊢
  rcases hz with ⟨h1, h2, h3, h4⟩
  constructor <;> omega

end AhlbergHoffman.A2.PartC.LinePolygon
