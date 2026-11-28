/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.ExistsPrefixOfForallIsGeodesicMemEdges
public import AhlbergHoffman.R418.Trap.Walk
public import Mathlib.Data.Finset.Prod

public section

open Filter Set

namespace AhlbergHoffman.Ordinary.ExistsFamilyOfCompulsoryEdgesAux

theorem stable_vertex (ω : Config) (K : Set Plane) [(toContact K).NeBot]
    (hpos : ∀ e : Edge, 0 < ω e)
    (huniq : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    (hcomp : ∀ X Q : Finset (ℤ × ℤ), ∃ e : Edge, (∀ y ∈ Q, y ∉ (e : Sym2 (ℤ × ℤ))) ∧
      ∀ᶠ z in toContact K, ∀ b ∈ X, ∀ p : grid.Walk b z, IsGeodesic ω p → (e : Sym2 (ℤ × ℤ)) ∈ p.edges)
    (x : ℤ × ℤ) (j : ℕ) :
    ∃ v : ℤ × ℤ, ∀ᶠ z in toContact K, ∀ p : grid.Walk x z, IsGeodesic ω p →
      p.getVert j = v := by
  classical
  let Q := (Finset.Icc (x.1 - (j : ℤ)) (x.1 + j)).product
    (Finset.Icc (x.2 - (j : ℤ)) (x.2 + j))
  obtain ⟨e, heQ, he⟩ := hcomp {x} Q
  have ht : ∀ᶠ z in toContact K, ∀ p : grid.Walk x z, IsGeodesic ω p →
      (e : Sym2 (ℤ × ℤ)) ∈ p.edges := by
    filter_upwards [he] with z hz
    exact hz x (Finset.mem_singleton_self x)
  obtain ⟨c, m, hem, hc⟩ := exists_prefix_of_forall_isGeodesic_mem_edges ω hpos huniq x e
    {z | ∀ p : grid.Walk x z, IsGeodesic ω p → (e : Sym2 (ℤ × ℤ)) ∈ p.edges}
    ht.exists (fun z hz => hz)
  have hjm : j ≤ m := by
    obtain ⟨z, hz⟩ := ht.exists
    obtain ⟨p, hp, -⟩ := huniq x z
    have hcm := hc z hz p hp m (by omega)
    have hb := R418.Trap.getVert_mem_pathBox p m (Set.mem_univ m)
    have hout : c m ∉ Q := by
      intro hm
      apply heQ (c m) hm
      rw [hem]
      simp
    by_contra hj
    apply hout
    rw [← hcm]
    change p.getVert m ∈ (Finset.Icc (x.1 - (j : ℤ)) (x.1 + j)).product
      (Finset.Icc (x.2 - (j : ℤ)) (x.2 + j))
    rw [Finset.product_eq_sprod, Finset.mem_product]
    simp only [Finset.mem_Icc]
    dsimp only at hb
    rcases hb with ⟨hb1, hb2⟩
    rw [abs_le] at hb1 hb2
    constructor <;> constructor <;> omega
  refine ⟨c j, ?_⟩
  filter_upwards [ht] with z hz p hp
  exact hc z hz p hp j (by omega)

/-- Terminals escaping every finite set require arbitrarily long walks from a fixed root. -/
theorem eventually_length (K : Set Plane) (x : ℤ × ℤ) (k : ℕ) :
    ∀ᶠ z in toContact K, ∀ p : grid.Walk x z, k ≤ p.length := by
  classical
  let Q := (Finset.Icc (x.1 - (k : ℤ)) (x.1 + k)).product
    (Finset.Icc (x.2 - (k : ℤ)) (x.2 + k))
  have ht : ∀ᶠ z in toContact K, z ∉ Q :=
    Filter.Eventually.filter_mono inf_le_left Q.eventually_cofinite_notMem
  filter_upwards [ht] with z hz p
  by_contra hk
  apply hz
  have hb := R418.Trap.getVert_mem_pathBox p p.length (Set.mem_univ p.length)
  change |(p.getVert p.length).1 - x.1| ≤ (p.length : ℤ) ∧
    |(p.getVert p.length).2 - x.2| ≤ (p.length : ℤ) at hb
  rw [SimpleGraph.Walk.getVert_length] at hb
  change z ∈ (Finset.Icc (x.1 - (k : ℤ)) (x.1 + k)).product
    (Finset.Icc (x.2 - (k : ℤ)) (x.2 + k))
  rw [Finset.product_eq_sprod, Finset.mem_product]
  simp only [Finset.mem_Icc]
  rcases hb with ⟨hb1, hb2⟩
  rw [abs_le] at hb1 hb2
  constructor <;> constructor <;> omega

end AhlbergHoffman.Ordinary.ExistsFamilyOfCompulsoryEdgesAux
