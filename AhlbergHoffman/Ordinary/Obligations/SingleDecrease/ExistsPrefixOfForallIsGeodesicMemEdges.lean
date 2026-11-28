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
import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.ExistsPrefixOfForallIsGeodesicMemEdgesAux

/-!
# A compulsory edge fixes the prefix

Source: Part I, Section 9 (from a fixed root the distances to the endpoints and finite uniqueness specify the prefix through a compulsory edge).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **A compulsory edge fixes the prefix** (Part I, Section 9). Assume positive weights and unique finite geodesics. If a bond
`e` lies on every geodesic walk from `x` to every terminal in a nonempty set `T`, then there are a position `m` and
vertices `c 0, …, c (m + 1)` (with `e = {c m, c (m + 1)}`) such that every geodesic walk from `x` to a terminal in
`T` begins with `c 0, …, c (m + 1)`. -/
theorem exists_prefix_of_forall_isGeodesic_mem_edges (ω : Config) (hpos : ∀ e : Edge, 0 < ω e)
    (huniq : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) (x : ℤ × ℤ) (e : Edge) (T : Set (ℤ × ℤ))
    (hT : T.Nonempty)
    (hmem : ∀ z ∈ T, ∀ p : grid.Walk x z, IsGeodesic ω p → (e : Sym2 (ℤ × ℤ)) ∈ p.edges) :
    ∃ (c : ℕ → ℤ × ℤ) (m : ℕ), (e : Sym2 (ℤ × ℤ)) = s(c m, c (m + 1)) ∧
      ∀ z ∈ T, ∀ p : grid.Walk x z, IsGeodesic ω p → ∀ k : ℕ, k ≤ m + 1 → p.getVert k = c k := by
  classical
  obtain ⟨z₀, hz₀⟩ := hT
  obtain ⟨p₀, hp₀, -⟩ := huniq x z₀
  obtain ⟨m, hm, he⟩ := List.mem_iff_getElem.mp (hmem z₀ hz₀ p₀ hp₀)
  have hml : m < p₀.length := by simpa only [SimpleGraph.Walk.length_edges] using hm
  have hem : (e : Sym2 (ℤ × ℤ)) = s(p₀.getVert m, p₀.getVert (m + 1)) :=
    he.symm.trans (SimpleGraph.Walk.getElem_edges hm)
  refine ⟨p₀.getVert, m, hem, ?_⟩
  intro z hz p hp
  obtain ⟨n, hn, hen⟩ := List.mem_iff_getElem.mp (hmem z hz p hp)
  have hnl : n < p.length := by simpa only [SimpleGraph.Walk.length_edges] using hn
  have heq : s(p.getVert n, p.getVert (n + 1)) =
      s(p₀.getVert m, p₀.getVert (m + 1)) :=
    (SimpleGraph.Walk.getElem_edges hn).symm.trans (hen.trans hem)
  have hforward : p.getVert (n + 1) = p₀.getVert (m + 1) := by
    rcases Sym2.eq_iff.mp heq with h | h
    · exact h.2
    · have h₀ := ExistsPrefixOfForallIsGeodesicMemEdgesAux.distance_step hpos hp₀ hml
      have h₁ := ExistsPrefixOfForallIsGeodesicMemEdgesAux.distance_step hpos hp hnl
      rw [h.1, h.2] at h₁
      exact False.elim ((not_lt_of_gt h₀) h₁)
  exact (ExistsPrefixOfForallIsGeodesicMemEdgesAux.prefixes_agree huniq hp hp₀
    (Nat.succ_le_of_lt hnl) (Nat.succ_le_of_lt hml) hforward).2

end AhlbergHoffman.Ordinary
