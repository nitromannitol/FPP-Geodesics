/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.Differences.StairExchangeAuxCost
public import AhlbergHoffman.Ordinary.Obligations.Differences.SeparatingChord
public import AhlbergHoffman.Ordinary.Obligations.Differences.ChordSeparation
public import AhlbergHoffman.Infra.Planar.Line

/-!
# Walks in the closed left side of a line with alternating endpoints meet

Auxiliary lemmas for the exchange inequality (7.1) (`passageTimeIn_stair_exchange`). On a lattice line `ℓ` whose
adjacent sites are consecutive, a walk from `ℓ i` to `ℓ k` and a walk from `ℓ j` to `ℓ l` (`i ≤ j ≤ k ≤ l`) inside the
closed left side of `ℓ` share a vertex, hence the internal passage times in the closed left side satisfy the exchange
inequality. The closed right side is reduced to the closed left side by reversing the line.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace AhlbergHoffman.Ordinary

open SimpleGraph

/-- Two walks `ℓ i → ℓ k` and `ℓ j → ℓ l` (`i ≤ j ≤ k ≤ l`) in the closed left side of a line meet. -/
theorem exists_mem_support_inter_of_left {ℓ : ℤ → ℤ × ℤ} (hℓ : Planar.IsLine Planar.squareLattice ℓ)
    (hc : Planar.ColumnFinite ℓ)
    (hchord : ∀ m n, Planar.squareLattice.Adj (ℓ m) (ℓ n) → n = m + 1 ∨ m = n + 1) {i j k l : ℤ} (hij : i ≤ j)
    (hjk : j ≤ k) (hkl : k ≤ l) (P : grid.Walk (ℓ i) (ℓ k)) (Q : grid.Walk (ℓ j) (ℓ l))
    (hP : ∀ v ∈ P.support, v ∈ Set.range ℓ ∨ Planar.IsLeftOf ℓ v)
    (hQ : ∀ v ∈ Q.support, v ∈ Set.range ℓ ∨ Planar.IsLeftOf ℓ v) :
    ∃ v, v ∈ P.support ∧ v ∈ Q.support := by
  by_cases hjP : ℓ j ∈ P.support
  · exact ⟨ℓ j, hjP, Q.start_mem_support⟩
  by_cases hlP : ℓ l ∈ P.support
  · exact ⟨ℓ l, hlP, Q.end_mem_support⟩
  have hij' : i < j := lt_of_le_of_ne hij fun h => hjP (h ▸ P.start_mem_support)
  have hjk' : j < k := lt_of_le_of_ne hjk fun h => hjP (h ▸ P.end_mem_support)
  have hkl' : k < l := lt_of_le_of_ne hkl fun h => hlP (h ▸ P.end_mem_support)
  let P' : Planar.squareLattice.Walk (ℓ i) (ℓ k) := P.mapLe grid_eq_squareLattice_aux.le
  let Q' : Planar.squareLattice.Walk (ℓ j) (ℓ l) := Q.mapLe grid_eq_squareLattice_aux.le
  have hPs : P'.support = P.support := Walk.support_mapLe_eq_support _ _
  have hQs : Q'.support = Q.support := Walk.support_mapLe_eq_support _ _
  obtain ⟨m, m', hmm', hiff, S, hS, hSP, hSint⟩ := exists_separating_chord hℓ.injective hij' hjk' hkl' P'
    (by rwa [hPs]) (by rwa [hPs])
  obtain ⟨v, hvS, hvQ⟩ := exists_mem_support_of_separating_chord hℓ hc hchord hmm' hiff S hS hSint
    (fun v hv => hP v (by rw [← hPs]; exact hSP v hv)) Q' (fun v hv => hQ v (by rwa [← hQs]))
  exact ⟨v, by rw [← hPs]; exact hSP v hvS, by rwa [← hQs]⟩

/-- **Exchange inequality in the closed left side of a line**: for `i ≤ j ≤ k ≤ l`,
`D(ℓ i, ℓ l) + D(ℓ j, ℓ k) ≤ D(ℓ i, ℓ k) + D(ℓ j, ℓ l)`, with `D` the internal passage time in the closed left side
of `ℓ`. -/
theorem passageTimeIn_left_exchange (ω : Config) {ℓ : ℤ → ℤ × ℤ}
    (hℓ : Planar.IsLine Planar.squareLattice ℓ) (hc : Planar.ColumnFinite ℓ)
    (hchord : ∀ m n, Planar.squareLattice.Adj (ℓ m) (ℓ n) → n = m + 1 ∨ m = n + 1) {i j k l : ℤ} (hij : i ≤ j)
    (hjk : j ≤ k) (hkl : k ≤ l) :
    passageTimeIn ω (Set.range ℓ ∪ {z | Planar.IsLeftOf ℓ z}) (ℓ i) (ℓ l) +
        passageTimeIn ω (Set.range ℓ ∪ {z | Planar.IsLeftOf ℓ z}) (ℓ j) (ℓ k) ≤
      passageTimeIn ω (Set.range ℓ ∪ {z | Planar.IsLeftOf ℓ z}) (ℓ i) (ℓ k) +
        passageTimeIn ω (Set.range ℓ ∪ {z | Planar.IsLeftOf ℓ z}) (ℓ j) (ℓ l) :=
  passageTimeIn_exchange_of_meet ω _ fun P Q hP hQ =>
    exists_mem_support_inter_of_left hℓ hc hchord hij hjk hkl P Q hP hQ

/-- The reversed line `n ↦ ℓ (-n)` of a line is a line. -/
theorem isLine_neg {ℓ : ℤ → ℤ × ℤ} (hℓ : Planar.IsLine Planar.squareLattice ℓ) :
    Planar.IsLine Planar.squareLattice (fun n => ℓ (-n)) where
  adj n := by
    have := hℓ.adj (-(n + 1))
    rw [show -(n + 1) + 1 = -n by ring] at this
    exact this.symm
  injective := hℓ.injective.comp neg_injective

/-- The reversed line of a column-finite line is column-finite. -/
theorem columnFinite_neg {ℓ : ℤ → ℤ × ℤ} (hc : Planar.ColumnFinite ℓ) :
    Planar.ColumnFinite (fun n => ℓ (-n)) := fun M => by
  have := (hc M).preimage (f := fun n : ℤ => -n) (neg_injective.injOn)
  exact this

/-- Sites adjacent in the lattice are consecutive on the reversed line if they are so on the line. -/
theorem chord_neg {ℓ : ℤ → ℤ × ℤ}
    (hchord : ∀ m n, Planar.squareLattice.Adj (ℓ m) (ℓ n) → n = m + 1 ∨ m = n + 1) :
    ∀ m n, Planar.squareLattice.Adj ((fun n => ℓ (-n)) m) ((fun n => ℓ (-n)) n) → n = m + 1 ∨ m = n + 1 :=
  fun m n h => by
    have := hchord (-m) (-n) h
    omega

/-- **Exchange inequality in the closed right side of a line**: for `i ≤ j ≤ k ≤ l`,
`D(ℓ i, ℓ l) + D(ℓ j, ℓ k) ≤ D(ℓ i, ℓ k) + D(ℓ j, ℓ l)`, with `D` the internal passage time in the closed right side
of `ℓ`. -/
theorem passageTimeIn_right_exchange (ω : Config) {ℓ : ℤ → ℤ × ℤ}
    (hℓ : Planar.IsLine Planar.squareLattice ℓ) (hc : Planar.ColumnFinite ℓ)
    (hchord : ∀ m n, Planar.squareLattice.Adj (ℓ m) (ℓ n) → n = m + 1 ∨ m = n + 1) {i j k l : ℤ} (hij : i ≤ j)
    (hjk : j ≤ k) (hkl : k ≤ l) :
    passageTimeIn ω (Set.range ℓ ∪ {z | Planar.IsRightOf ℓ z}) (ℓ i) (ℓ l) +
        passageTimeIn ω (Set.range ℓ ∪ {z | Planar.IsRightOf ℓ z}) (ℓ j) (ℓ k) ≤
      passageTimeIn ω (Set.range ℓ ∪ {z | Planar.IsRightOf ℓ z}) (ℓ i) (ℓ k) +
        passageTimeIn ω (Set.range ℓ ∪ {z | Planar.IsRightOf ℓ z}) (ℓ j) (ℓ l) := by
  have hset : Set.range ℓ ∪ {z | Planar.IsRightOf ℓ z} =
      Set.range (fun n => ℓ (-n)) ∪ {z | Planar.IsLeftOf (fun n => ℓ (-n)) z} := by
    rw [Planar.range_comp_neg]
    simp only [Planar.isLeftOf_neg_iff]
  rw [hset]
  have h := passageTimeIn_left_exchange ω (isLine_neg hℓ) (columnFinite_neg hc) (chord_neg hchord)
    (i := -l) (j := -k) (k := -j) (l := -i) (by omega) (by omega) (by omega)
  simp only [neg_neg] at h
  rw [passageTimeIn_comm ω _ (ℓ l) (ℓ i), passageTimeIn_comm ω _ (ℓ k) (ℓ j),
    passageTimeIn_comm ω _ (ℓ l) (ℓ j), passageTimeIn_comm ω _ (ℓ k) (ℓ i)] at h
  rw [add_comm (passageTimeIn ω _ (ℓ i) (ℓ k))]
  exact h

end AhlbergHoffman.Ordinary
