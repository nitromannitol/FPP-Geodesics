/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Count

/-! # Counting edges in finitely many selected prefixes (expansion X2, S6) -/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartD



/-- `N` prefixes of `K` edges account for at most `N * K` distinct edges. -/
theorem card_le_of_mem_prefixEdgeEvents {N : ℕ} (out : Fin N → Config → ℕ → ℤ × ℤ) (K : ℕ)
    (ω : Config) (F : Finset Edge)
    (hF : ∀ e ∈ F, ∃ j, ω ∈ PartB.Transfer.prefixEdgeEvent (out j) K e) : F.card ≤ N * K := by
  classical
  have hcover : F ⊆ Finset.univ.biUnion (fun j : Fin N =>
      F.filter fun e => ω ∈ PartB.Transfer.prefixEdgeEvent (out j) K e) := by
    intro e he
    obtain ⟨j, hj⟩ := hF e he
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_filter.2 ⟨he, hj⟩⟩
  calc
    F.card ≤ (Finset.univ.biUnion (fun j : Fin N =>
        F.filter fun e => ω ∈ PartB.Transfer.prefixEdgeEvent (out j) K e)).card :=
      Finset.card_le_card hcover
    _ ≤ ∑ j : Fin N, (F.filter fun e => ω ∈ PartB.Transfer.prefixEdgeEvent (out j) K e).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin N, K := Finset.sum_le_sum fun j _ =>
      PartB.Transfer.card_le_of_prefixEdgeEvent (out j) K ω _ fun e he => (Finset.mem_filter.1 he).2
    _ = N * K := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end AhlbergHoffman.A2.PartD
