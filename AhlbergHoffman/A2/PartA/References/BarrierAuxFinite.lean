/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.BarrierAuxProtection

/-! # Finiteness of the vertex and edge sets in the barrier -/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem barrier_finite_slab {n : Z2} (hn : n ∈ eightNormals) (L U R : ℤ) :
    {z : Z2 | L ≤ normalCoord n z ∧ normalCoord n z ≤ U ∧ |transverseCoord n z| ≤ R}.Finite := by
  let M : ℤ := |L| + |U| + |R|
  apply (finite_Icc (-M, -M) (M, M)).subset
  intro z hz
  change L ≤ normalCoord n z ∧ normalCoord n z ≤ U ∧ |transverseCoord n z| ≤ R at hz
  change (-M ≤ z.1 ∧ -M ≤ z.2) ∧ (z.1 ≤ M ∧ z.2 ≤ M)
  have hL := abs_le.mp (le_refl |L|)
  have hU := abs_le.mp (le_refl |U|)
  have hR := abs_le.mp (le_refl |R|)
  have hL0 := abs_nonneg L
  have hU0 := abs_nonneg U
  have hR0 := abs_nonneg R
  have htz := abs_le.mp hz.2.2
  simp only [eightNormals, mem_insert_iff, mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [normalCoord, transverseCoord] at hz htz
    dsimp only [M]
    omega

/-- The finite set of undirected interior edges specified by the two outer rays. -/
def barrierEdgeSet (n : Z2) (m R : ℤ) (A C : ℕ → Z2) : Set Edge :=
  {e | ∃ u v, ∃ h : grid.Adj u v, e = ⟨s(u, v), h⟩ ∧ barrierInteriorEdge n m R A C u v}

theorem barrier_finite_edges {n : Z2} (hn : n ∈ eightNormals) (m R : ℤ) (A C : ℕ → Z2) :
    (barrierEdgeSet n m R A C).Finite := by
  let V : Set Z2 := {z | cutThickness n ≤ normalCoord n z ∧ normalCoord n z ≤ m ∧
    |transverseCoord n z| ≤ R}
  have hV : V.Finite := barrier_finite_slab hn _ _ _
  have hW := (hV.prod hV).image (fun q : Z2 × Z2 => (s(q.1, q.2) : Sym2 Z2))
  apply Set.Finite.of_injOn (f := fun e : Edge => (e : Sym2 Z2)) ?_
    Subtype.val_injective.injOn hW
  rintro e ⟨u, v, h, rfl, hb⟩
  exact ⟨(u, v), ⟨⟨hb.1.1, hb.1.2.1, hb.1.2.2.1⟩,
    ⟨hb.2.1.1, hb.2.1.2.1, hb.2.1.2.2.1⟩⟩, rfl⟩

theorem barrierInteriorEdge_symm {n : Z2} {m R : ℤ} {A C : ℕ → Z2} {u v : Z2}
    (h : barrierInteriorEdge n m R A C u v) : barrierInteriorEdge n m R A C v u :=
  ⟨h.2.1, h.1, fun hh => h.2.2.1 ⟨hh.2, hh.1⟩, fun hh => h.2.2.2 ⟨hh.2, hh.1⟩⟩

theorem barrier_mem_edges_iff {n : Z2} {m R : ℤ} {A C : ℕ → Z2} {u v : Z2}
    (h : grid.Adj u v) :
    (⟨s(u, v), h⟩ : Edge) ∈ barrierEdgeSet n m R A C ↔ barrierInteriorEdge n m R A C u v := by
  constructor
  · rintro ⟨a, b, hab, he, hb⟩
    have hv := congrArg Subtype.val he
    rcases Sym2.eq_iff.1 hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hb
    · exact barrierInteriorEdge_symm hb
  · intro hb
    exact ⟨u, v, h, rfl, hb⟩

end AhlbergHoffman.A2.PartA
