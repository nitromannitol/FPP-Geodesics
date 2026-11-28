/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Contour.Local

/-!
# Directed crossings of a regular level on vertex data

For vertex data `f` and a level `s` with `f x ≠ s` everywhere, the directed occurrence on the
edge `i` of the square `q` leaves the square when the higher phase is on the right, i.e. the
level is crossed from `f (corner q i) > s` to `f (corner q (i+1)) < s`.  The successor goes through
the neighbouring square and leaves through the edge paired by the triangle segments; the
predecessor is the inverse.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.CornerFlux.Contour

open AhlbergHoffman.A2.PartB.CornerFlux

/-- The phases (`level < value`) at the corners of the square `q`. -/
noncomputable def bits (f : Vertex → ℝ) (s : ℝ) (q : Vertex) : Fin 4 → Bool :=
  fun k => decide (s < f (corner q k))

/-- A directed occurrence leaving the square `q` through its edge `i`, higher phase on the right. -/
def IsOutgoing (f : Vertex → ℝ) (s : ℝ) (q : Vertex) (i : Fin 4) : Prop :=
  s < f (corner q i) ∧ f (corner q (i + 1)) < s

/-- A directed occurrence entering the square `q` through its edge `i`. -/
def IsIncoming (f : Vertex → ℝ) (s : ℝ) (q : Vertex) (i : Fin 4) : Prop :=
  f (corner q i) < s ∧ s < f (corner q (i + 1))

theorem outgoing_iff_bits {f : Vertex → ℝ} {s : ℝ} (hreg : ∀ x, f x ≠ s) (q : Vertex)
    (i : Fin 4) :
    IsOutgoing f s q i ↔ bits f s q i = true ∧ bits f s q (i + 1) = false := by
  have h := hreg (corner q (i + 1))
  simp only [IsOutgoing, bits, decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
  exact and_congr Iff.rfl ⟨fun h' => h'.le, fun h' => lt_of_le_of_ne h' h⟩

theorem incoming_iff_bits {f : Vertex → ℝ} {s : ℝ} (hreg : ∀ x, f x ≠ s) (q : Vertex)
    (i : Fin 4) :
    IsIncoming f s q i ↔ bits f s q i = false ∧ bits f s q (i + 1) = true := by
  have h := hreg (corner q i)
  simp only [IsIncoming, bits, decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
  exact and_congr ⟨fun h' => h'.le, fun h' => lt_of_le_of_ne h' h⟩ Iff.rfl

/-- The shared edge: leaving the square `q` through `i` is entering the neighbour through `i + 2`. -/
theorem isOutgoing_iff_isIncoming (f : Vertex → ℝ) (s : ℝ) (q : Vertex) (i : Fin 4) :
    IsOutgoing f s q i ↔ IsIncoming f s (q + step i) (i + 2) := by
  have h3 : i + 2 + 1 = i + 3 := by revert i; decide
  rw [IsOutgoing, IsIncoming, h3, ← corner_step_start, ← corner_step_end]
  exact and_comm

theorem add_step_add_step (q : Vertex) (k : Fin 4) : q + step k + step (k + 2) = q := by
  rw [add_assoc, step_add_two, add_neg_cancel, add_zero]

theorem add_two_add_two (k : Fin 4) : k + 2 + 2 = k := by revert k; decide

theorem isOutgoing_step_of_isIncoming {f : Vertex → ℝ} {s : ℝ} {q : Vertex} {k : Fin 4}
    (h : IsIncoming f s q k) : IsOutgoing f s (q + step k) (k + 2) := by
  rw [isOutgoing_iff_isIncoming, add_step_add_step, add_two_add_two]
  exact h

/-- The edge through which the contour leaves the next square. -/
noncomputable def succEdge (f : Vertex → ℝ) (s : ℝ) (q : Vertex) (i : Fin 4) : Fin 4 :=
  partner (bits f s (q + step i)) (i + 2)

/-- The edge through which the contour entered the square `q` (paired with `i`). -/
noncomputable def predEdge (f : Vertex → ℝ) (s : ℝ) (q : Vertex) (i : Fin 4) : Fin 4 :=
  partner (bits f s q) i

/-- The successor on cell-and-edge data. -/
noncomputable def succData (f : Vertex → ℝ) (s : ℝ) (p : Vertex × Fin 4) : Vertex × Fin 4 :=
  (p.1 + step p.2, succEdge f s p.1 p.2)

/-- The predecessor on cell-and-edge data. -/
noncomputable def predData (f : Vertex → ℝ) (s : ℝ) (p : Vertex × Fin 4) : Vertex × Fin 4 :=
  (p.1 + step (predEdge f s p.1 p.2), predEdge f s p.1 p.2 + 2)

theorem isOutgoing_succData {f : Vertex → ℝ} {s : ℝ} (hreg : ∀ x, f x ≠ s) {q : Vertex}
    {i : Fin 4} (h : IsOutgoing f s q i) :
    IsOutgoing f s (succData f s (q, i)).1 (succData f s (q, i)).2 := by
  have hin := (incoming_iff_bits hreg _ _).1 ((isOutgoing_iff_isIncoming f s q i).1 h)
  exact (outgoing_iff_bits hreg _ _).2 (outgoing_partner _ _ hin.1 hin.2)

theorem isOutgoing_predData {f : Vertex → ℝ} {s : ℝ} (hreg : ∀ x, f x ≠ s) {q : Vertex}
    {i : Fin 4} (h : IsOutgoing f s q i) :
    IsOutgoing f s (predData f s (q, i)).1 (predData f s (q, i)).2 := by
  have hout := (outgoing_iff_bits hreg _ _).1 h
  have hin := incoming_partner _ _ hout.1 hout.2
  exact isOutgoing_step_of_isIncoming ((incoming_iff_bits hreg _ _).2 hin)

theorem predData_succData {f : Vertex → ℝ} {s : ℝ} (hreg : ∀ x, f x ≠ s) {q : Vertex}
    {i : Fin 4} (h : IsOutgoing f s q i) : predData f s (succData f s (q, i)) = (q, i) := by
  have hin := (incoming_iff_bits hreg _ _).1 ((isOutgoing_iff_isIncoming f s q i).1 h)
  have hpp := partner_partner _ _ (crossed_of_incoming hin.1 hin.2)
  have h2 : predEdge f s (q + step i) (succEdge f s q i) = i + 2 := hpp
  simp only [predData, succData, h2, add_two_add_two, Prod.mk.injEq, and_true]
  exact add_step_add_step q i

theorem succData_predData {f : Vertex → ℝ} {s : ℝ} (hreg : ∀ x, f x ≠ s) {q : Vertex}
    {i : Fin 4} (h : IsOutgoing f s q i) : succData f s (predData f s (q, i)) = (q, i) := by
  have hout := (outgoing_iff_bits hreg _ _).1 h
  have hin := incoming_partner _ _ hout.1 hout.2
  have hpp := partner_partner _ _ (crossed_of_outgoing hout.1 hout.2)
  simp only [predData, succData, succEdge, predEdge, add_step_add_step, add_two_add_two, Prod.mk.injEq, true_and]
  exact hpp

/-! ### Covariance under a translation and an increasing change of values -/

theorem bits_cov {f f' : Vertex → ℝ} {s s' : ℝ} {φ : ℝ → ℝ} (hφ : StrictMono φ) (z : Vertex)
    (hf : ∀ x, f' x = φ (f (x + z))) (hs : s' = φ s) (q : Vertex) :
    bits f' s' q = bits f s (q + z) := by
  funext k
  have hc : corner (q + z) k = corner q k + z := by
    simp only [corner]; abel
  simp only [bits, hc, hf, hs, hφ.lt_iff_lt]

theorem succData_cov {f f' : Vertex → ℝ} {s s' : ℝ} {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (z : Vertex) (hf : ∀ x, f' x = φ (f (x + z))) (hs : s' = φ s) (q : Vertex) (i : Fin 4) :
    succData f' s' (q, i) =
      ((succData f s (q + z, i)).1 - z, (succData f s (q + z, i)).2) := by
  have hb := bits_cov hφ z hf hs (q + step i)
  have hq : q + step i + z = q + z + step i := by abel
  simp only [succData, succEdge, hb, hq, Prod.mk.injEq, and_true]
  abel

theorem predData_cov {f f' : Vertex → ℝ} {s s' : ℝ} {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (z : Vertex) (hf : ∀ x, f' x = φ (f (x + z))) (hs : s' = φ s) (q : Vertex) (i : Fin 4) :
    predData f' s' (q, i) =
      ((predData f s (q + z, i)).1 - z, (predData f s (q + z, i)).2) := by
  have hb := bits_cov hφ z hf hs q
  simp only [predData, predEdge, hb, Prod.mk.injEq, and_true]
  abel

end AhlbergHoffman.A2.PartB.CornerFlux.Contour
