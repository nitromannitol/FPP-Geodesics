/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Tactic

/-!
# Finite covers with centres in a dense set
-/

@[expose] public section

open Set Metric
open scoped Topology

namespace AhlbergHoffman.A2.PartA

theorem exists_finset_net_of_compact_dense {E : Type*} [MetricSpace E]
    {D Q : Set E} (hD : IsCompact D) (hQ : D ⊆ closure Q)
    (F : Finset E) (hF : (F : Set E) ⊆ Q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset E, (S : Set E) ⊆ Q ∧ F ⊆ S ∧
      ∀ x ∈ D, ∃ s ∈ S, dist x s < δ := by
  classical
  let U : Q → Set E := fun q => ball q.1 δ
  have hcover : D ⊆ ⋃ q : Q, U q := by
    intro x hx
    obtain ⟨y, hyQ, hyx⟩ := Metric.mem_closure_iff.mp (hQ hx) (δ / 2) (by positivity)
    refine mem_iUnion.2 ⟨⟨y, hyQ⟩, ?_⟩
    change dist x y < δ
    exact lt_trans hyx (by linarith)
  obtain ⟨T, hT⟩ := hD.elim_finite_subcover U (fun q => isOpen_ball) hcover
  let S := F ∪ T.image Subtype.val
  refine ⟨S, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hF hx
    · obtain ⟨q, hqT, rfl⟩ := Finset.mem_image.mp hx
      exact q.2
  · intro x hx
    exact Finset.mem_union.mpr (Or.inl hx)
  · intro x hxD
    have hxcover := hT hxD
    rcases mem_iUnion₂.mp hxcover with ⟨q, hqT, hxq⟩
    refine ⟨q.1, Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨q, hqT, rfl⟩)), ?_⟩
    exact mem_ball.mp hxq

end AhlbergHoffman.A2.PartA
