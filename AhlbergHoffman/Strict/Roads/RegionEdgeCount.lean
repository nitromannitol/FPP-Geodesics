/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Interfaces.SI
import AhlbergHoffman.Infra.Shape.Bypass

/-! # At most two lattice edges per region vertex

Orienting every edge east or north
injects the finite edited edge set into two copies of its vertex set.
-/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.Roads

theorem siRegionEdges_card_le (S : Finset (ℤ × ℤ)) : (siRegionEdges S).card ≤ 2*S.card := by
  classical
  have hsub : siRegionEdges S ⊆ S.image hEdge ∪ S.image vEdge := by
    intro e he
    rw [siRegionEdges, Finset.mem_subtype] at he
    obtain ⟨uv, huv⟩ := Sym2.mk_surjective e.val
    rcases uv with ⟨u, v⟩
    have heq : e.val = s(u,v) := huv.symm
    have hends : u ∈ S ∧ v ∈ S := Finset.mk_mem_sym2_iff.mp (heq ▸ he)
    have hadj : grid.Adj u v := by
      have hh := e.property
      rw [heq] at hh
      exact hh
    rcases Shape.grid_adj_iff.mp hadj with ⟨h0,h1⟩ | ⟨h0,h1⟩ | ⟨h0,h1⟩ | ⟨h0,h1⟩
    · apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨u, hends.1, ?_⟩
      apply Subtype.ext
      rw [heq]
      change s(u,u+(1,0)) = s(u,v)
      have hv : u+(1,0) = v := by apply Prod.ext <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> omega
      rw [hv]
    · apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨v, hends.2, ?_⟩
      apply Subtype.ext
      rw [heq]
      change s(v,v+(1,0)) = s(u,v)
      have hu : v+(1,0) = u := by apply Prod.ext <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> omega
      rw [hu, Sym2.eq_swap]
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨u, hends.1, ?_⟩
      apply Subtype.ext
      rw [heq]
      change s(u,u+(0,1)) = s(u,v)
      have hv : u+(0,1) = v := by apply Prod.ext <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> omega
      rw [hv]
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨v, hends.2, ?_⟩
      apply Subtype.ext
      rw [heq]
      change s(v,v+(0,1)) = s(u,v)
      have hu : v+(0,1) = u := by apply Prod.ext <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> omega
      rw [hu, Sym2.eq_swap]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by
    have hh := Finset.card_image_le (s := S) (f := hEdge)
    have hv := Finset.card_image_le (s := S) (f := vEdge)
    omega))

end AhlbergHoffman.Strict.Roads
