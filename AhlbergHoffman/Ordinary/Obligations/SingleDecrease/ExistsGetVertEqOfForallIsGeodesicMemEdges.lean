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
import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.ExistsPrefixOfForallIsGeodesicMemEdges
import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.ExistsGetVertEqOfForallIsGeodesicMemEdgesAux

/-!
# Compulsory common edges give a common suffix

Source: Part I, Section 9 (at a compulsory common edge the paths from different starts have the same orientation, uniqueness gives the same suffix).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Compulsory common edges give a common suffix** (Part I, Section 9). Assume positive weights and unique finite geodesics.
If a bond `e` lies on every geodesic walk from `x` and from `y` to every terminal in a nonempty set `T`, then there are
`m, n` such that for every `z ∈ T` and all geodesic walks `p` from `x` and `q` from `y` to `z`, the vertices of `p` from
index `m` agree with those of `q` from index `n`. -/
theorem exists_getVert_eq_of_forall_isGeodesic_mem_edges (ω : Config) (hpos : ∀ e : Edge, 0 < ω e)
    (huniq : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) (x y : ℤ × ℤ) (e : Edge)
    (T : Set (ℤ × ℤ)) (hT : T.Nonempty)
    (hx : ∀ z ∈ T, ∀ p : grid.Walk x z, IsGeodesic ω p → (e : Sym2 (ℤ × ℤ)) ∈ p.edges)
    (hy : ∀ z ∈ T, ∀ q : grid.Walk y z, IsGeodesic ω q → (e : Sym2 (ℤ × ℤ)) ∈ q.edges) :
    ∃ m n : ℕ, ∀ z ∈ T, ∀ (p : grid.Walk x z) (q : grid.Walk y z), IsGeodesic ω p → IsGeodesic ω q →
      ∀ k : ℕ, p.getVert (m + k) = q.getVert (n + k) := by
  classical
  obtain ⟨c, m, hc, hcp⟩ :=
    exists_prefix_of_forall_isGeodesic_mem_edges ω hpos huniq x e T hT hx
  obtain ⟨d, n, hd, hdq⟩ :=
    exists_prefix_of_forall_isGeodesic_mem_edges ω hpos huniq y e T hT hy
  have hcAdj : grid.Adj (c m) (c (m + 1)) := by
    have h := e.property
    rw [hc] at h
    exact (SimpleGraph.mem_edgeSet grid).mp h
  have hdAdj : grid.Adj (d n) (d (n + 1)) := by
    have h := e.property
    rw [hd] at h
    exact (SimpleGraph.mem_edgeSet grid).mp h
  have hforward : c (m + 1) = d (n + 1) := by
    rcases Sym2.eq_iff.mp (hc.symm.trans hd) with h | h
    · exact h.2
    · obtain ⟨z₀, hz₀⟩ := hT
      obtain ⟨p₀, hp₀, -⟩ := huniq x z₀
      obtain ⟨q₀, hq₀, -⟩ := huniq y z₀
      have hpm := hcp z₀ hz₀ p₀ hp₀ m (by omega)
      have hpm₁ := hcp z₀ hz₀ p₀ hp₀ (m + 1) le_rfl
      have hqn := hdq z₀ hz₀ q₀ hq₀ n (by omega)
      have hqn₁ := hdq z₀ hz₀ q₀ hq₀ (n + 1) le_rfl
      have hm : m < p₀.length :=
        ExistsGetVertEqOfForallIsGeodesicMemEdgesAux.lt_length_of_ne p₀
          (by rw [hpm, hpm₁]; exact hcAdj.ne)
      have hn : n < q₀.length :=
        ExistsGetVertEqOfForallIsGeodesicMemEdgesAux.lt_length_of_ne q₀
          (by rw [hqn, hqn₁]; exact hdAdj.ne)
      have h₀ := ExistsGetVertEqOfForallIsGeodesicMemEdgesAux.distance_to_end_step hpos hp₀ hm
      have h₁ := ExistsGetVertEqOfForallIsGeodesicMemEdgesAux.distance_to_end_step hpos hq₀ hn
      rw [hpm, hpm₁, h.1, h.2] at h₀
      rw [hqn, hqn₁] at h₁
      exact False.elim ((not_lt_of_gt h₀) h₁)
  refine ⟨m + 1, n + 1, ?_⟩
  intro z hz p q hp hq
  apply ExistsGetVertEqOfForallIsGeodesicMemEdgesAux.suffixes_agree huniq hp hq
  rw [hcp z hz p hp (m + 1) le_rfl, hdq z hz q hq (n + 1) le_rfl, hforward]

end AhlbergHoffman.Ordinary
