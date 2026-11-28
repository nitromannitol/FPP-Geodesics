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
public import AhlbergHoffman.Infra.Planar.LineWinding
import AhlbergHoffman.Ordinary.Obligations.Differences.SeparatingChordAuxWalk

/-!
# A separating chord inside a walk

Source: Part I, Section 7 ((7.1): alternating pairs on the boundary, degenerate endpoints).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **A separating chord inside a walk** (Part I, Section 7). Let `ℓ` be injective and let `P` be a lattice walk from
`ℓ i` to `ℓ k` that avoids `ℓ j` and `ℓ l`, where `i < j < k < l`. Then some simple sub-path `S` of `P` joins two sites
`ℓ m`, `ℓ m'` of `ℓ` (`m < m'`), meets the range of `ℓ` only at its two ends, and exactly one of `j, l` lies strictly
between `m` and `m'`. -/
theorem exists_separating_chord {ℓ : ℤ → ℤ × ℤ} (hℓ : Function.Injective ℓ) {i j k l : ℤ} (hij : i < j)
    (hjk : j < k) (hkl : k < l) (P : Planar.squareLattice.Walk (ℓ i) (ℓ k)) (hj : ℓ j ∉ P.support)
    (hl : ℓ l ∉ P.support) :
    ∃ m m' : ℤ, m < m' ∧ ((m < j ∧ j < m') ↔ ¬ (m < l ∧ l < m')) ∧
      ∃ S : Planar.squareLattice.Walk (ℓ m) (ℓ m'), S.IsPath ∧ (∀ v ∈ S.support, v ∈ P.support) ∧
        ∀ v ∈ S.support, v ∈ Set.range ℓ → v = ℓ m ∨ v = ℓ m' := by
  classical
  -- the marked set is the range of `ℓ`; the middle class is `ℓ m` with `j < m < l`
  obtain ⟨a, b, ⟨m, rfl⟩, ⟨m', rfl⟩, hab, S, hS, hsub, hR⟩ :=
    exists_chord (G := Planar.squareLattice) (Set.range ℓ) (fun z => ∃ n, ℓ n = z ∧ j < n ∧ n < l) P
      ⟨i, rfl⟩ ⟨k, rfl⟩
      (by
        rintro ⟨n, hn, hjn, -⟩
        have := hℓ hn
        omega)
      ⟨k, rfl, hjk, hkl⟩
  have hB : ∀ n, (∃ n', ℓ n' = ℓ n ∧ j < n' ∧ n' < l) ↔ (j < n ∧ n < l) := by
    intro n
    constructor
    · rintro ⟨n', hn', h1, h2⟩
      rw [← hℓ hn']
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨n, rfl, h1, h2⟩
  simp only [hB] at hab
  have hmj : m ≠ j := fun h => hj (h ▸ hsub _ S.start_mem_support)
  have hml : m ≠ l := fun h => hl (h ▸ hsub _ S.start_mem_support)
  have hm'j : m' ≠ j := fun h => hj (h ▸ hsub _ S.end_mem_support)
  have hm'l : m' ≠ l := fun h => hl (h ▸ hsub _ S.end_mem_support)
  rcases lt_trichotomy m m' with hlt | heq | hgt
  · refine ⟨m, m', hlt, ?_, S, hS, hsub, hR⟩
    omega
  · subst heq
    exact absurd hab (by tauto)
  · refine ⟨m', m, hgt, ?_, S.reverse, hS.reverse, fun v hv => hsub v (by simpa using hv),
      fun v hv hvr => ?_⟩
    · omega
    · rcases hR v (by simpa using hv) hvr with h | h
      · exact Or.inr h
      · exact Or.inl h

end AhlbergHoffman.Ordinary
