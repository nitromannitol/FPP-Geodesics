/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.ThinEvents
public import AhlbergHoffman.Strict.R415.P4.Probability.Transport
import Mathlib.Tactic

/-! # Charging one retained set to the collection maximum -/

public noncomputable section

open MeasureTheory Set Matrix Finset
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P4

/-- Restore the original order after arbitrary observation-dependent pruning.
Only one collection maximum in one deterministic transported field is used. -/
theorem separated_sum_le_collection {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Submodule ℤ Plane) [DiscreteTopology Λ]
    (Y : Λ → Ω → ℝ≥0) (g : ThinGeometryData) (E : PlaneMatrix)
    (H r₀ L R : ℝ) (ψ : Λ ≃ Λ) (l : List Λ)
    (horder : l.Pairwise (fun (z w : Λ) => ∀ i, -H ≤ (E⁻¹ *ᵥ ((w : Plane)-z)) i))
    (hbox : ∀ z ∈ l, ‖(ψ z : Plane)‖ ≤ L)
    (hlong : ∀ z w : Λ, (∀ i, -H ≤ (E⁻¹ *ᵥ ((w : Plane)-z)) i) →
      R < ‖(w : Plane)-z‖ → (ψ w : Plane)-ψ z ∈ g.cone ∧
        ∀ i, r₀ < (ψ w : Plane) i-(ψ z : Plane) i)
    (S : Finset Λ) (hS : S ⊆ l.toFinset)
    (hsep : (S : Set Λ).Pairwise (fun z w => R < ‖(w : Plane)-z‖)) (ω : Ω) :
    ∑ z ∈ S, Y z ω ≤ collectionMaximum Λ (fun w => Y (ψ.symm w)) g.cone r₀ L 0 ω := by
  classical
  let k := l.dedup.filter (fun z => decide (z ∈ S))
  have hkmem (z : Λ) : z ∈ k ↔ z ∈ S := by
    simp only [k,List.mem_filter,List.mem_dedup,decide_eq_true_eq]
    exact ⟨And.right, fun hz => ⟨List.mem_toFinset.1 (hS hz),hz⟩⟩
  have hk : k.Nodup := (List.nodup_dedup l).filter _
  have hkS : k.toFinset = S := by ext z; simp only [List.mem_toFinset,hkmem]
  have hsub : List.Sublist k l := List.filter_sublist.trans (List.dedup_sublist l)
  have hp : k.Pairwise (fun (z w : Λ) =>
      (ψ w : Plane)-ψ z ∈ g.cone ∧ ∀ i, r₀ ≤ (ψ w : Plane) i-(ψ z : Plane) i) := by
    apply List.Pairwise.imp_of_mem ?_ (hk.and (horder.sublist hsub))
    intro z w hz hw hzw
    have h := hlong z w hzw.2 (hsep (hkmem z |>.1 hz) (hkmem w |>.1 hw) hzw.1)
    exact ⟨h.1,fun i => (h.2 i).le⟩
  have hchain : (k.map ψ).IsChain (fun (z w : Λ) =>
      (w : Plane)-z ∈ g.cone ∧ ∀ i, r₀ ≤ (w : Plane) i-(z : Plane) i) := by
    have hpair : (k.map ψ).Pairwise (fun (z w : Λ) =>
        (w : Plane)-z ∈ g.cone ∧ ∀ i, r₀ ≤ (w : Plane) i-(z : Plane) i) :=
      List.pairwise_map.2 hp
    exact hpair.isChain
  have hc : IsCollectionChain Λ g.cone r₀ (S.image ψ) :=
    ⟨k.map ψ,hk.map ψ.injective,by
      ext w
      simp only [List.mem_toFinset,List.mem_map,Finset.mem_image]
      simp only [hkmem],hchain⟩
  have hb : S.image ψ ⊆ squareVertices Λ L 0 := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.1 hw
    exact (mem_squareVertices Λ L 0 _).2 (by simpa only [sub_zero] using
      (hbox z (List.mem_toFinset.1 (hS hz))))
  have h := sum_le_collectionMaximum Λ (fun w => Y (ψ.symm w)) g.cone r₀ L 0 (S.image ψ) hb hc ω
  rw [Finset.sum_image (fun z _ w _ h => ψ.injective h)] at h
  simpa only [Equiv.symm_apply_apply] using h

end AhlbergHoffman.Strict.R415.P4
