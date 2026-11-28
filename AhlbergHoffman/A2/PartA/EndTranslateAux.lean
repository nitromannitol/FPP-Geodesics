/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAuxPlanar
public import AhlbergHoffman.A2.PartA.CyclicOrderAux
public import AhlbergHoffman.Infra.RayGlue

/-!
# Translation invariance of the order of ends

The counterclockwise order `EndsCCW` is read on boxes centred at the origin; for three rays from a common root on the metric
event it coincides with the planar tree order `TreeSBtw` (`endsCCW_iff_treeSBtw`), whose code only uses the steps of the rays.
Hence it is invariant under a common translation of the three rays.
-/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartA

open Planar in
theorem turnDigit_add_const (g : ℕ → ℤ × ℤ) (z : ℤ × ℤ) :
    turnDigit (fun k => g k + z) = turnDigit g := by
  funext k
  simp only [turnDigit, add_sub_add_right_eq_sub]

open Planar in
theorem treeSBtw_add_const_iff (g₁ g₂ g₃ : ℕ → ℤ × ℤ) (z : ℤ × ℤ) :
    TreeSBtw (fun k => g₁ k + z) (fun k => g₂ k + z) (fun k => g₃ k + z) ↔ TreeSBtw g₁ g₂ g₃ := by
  simp only [TreeSBtw, rayCode, turnDigit_add_const]

theorem planar_isRay_add_const {g : ℕ → ℤ × ℤ} (hg : Planar.IsRay Planar.squareLattice g)
    (z : ℤ × ℤ) : Planar.IsRay Planar.squareLattice (fun k => g k + z) := by
  refine ⟨fun n => ?_, fun i j h => hg.injective (by simpa using h)⟩
  exact Planar.squareLattice_adj_add_iff.2 (hg.adj n)

theorem treeLike_add_const {g h : ℕ → ℤ × ℤ} (hgh : Planar.TreeLike g h) (z : ℤ × ℤ) :
    Planar.TreeLike (fun k => g k + z) (fun k => h k + z) := by
  intro i j hij
  obtain ⟨h1, h2⟩ := hgh i j (by simpa using hij)
  exact ⟨h1, fun k hk => by simp [h2 k hk]⟩

theorem add_const_ne {g h : ℕ → ℤ × ℤ} (hgh : g ≠ h) (z : ℤ × ℤ) :
    (fun k => g k + z) ≠ (fun k => h k + z) := by
  intro he
  exact hgh (funext fun k => by simpa using congrFun he k)

/-- Translation invariance of the counterclockwise order of three rays from a common root, on the metric
event (the order of ends does not depend on the centre of the boxes used to read it). -/
theorem endsCCW_add_const_iff_of_mem_rays {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {g₁ g₂ g₃ : ℕ → ℤ × ℤ} (h₁ : g₁ ∈ rays ω x) (h₂ : g₂ ∈ rays ω x) (h₃ : g₃ ∈ rays ω x)
    (z : ℤ × ℤ) :
    EndsCCW (fun k => g₁ k + z) (fun k => g₂ k + z) (fun k => g₃ k + z) ↔ EndsCCW g₁ g₂ g₃ := by
  by_cases h12 : g₁ = g₂
  · subst h12
    exact iff_of_false (fun h => (endsCCW_pairwise_ne h).1 rfl) (fun h => (endsCCW_pairwise_ne h).1 rfl)
  by_cases h23 : g₂ = g₃
  · subst h23
    exact iff_of_false (fun h => (endsCCW_pairwise_ne h).2.1 rfl)
      (fun h => (endsCCW_pairwise_ne h).2.1 rfl)
  by_cases h13 : g₁ = g₃
  · subst h13
    exact iff_of_false (fun h => (endsCCW_pairwise_ne h).2.2 rfl)
      (fun h => (endsCCW_pairwise_ne h).2.2 rfl)
  have p₁ := Glue.isRay_planar hω.1 h₁.2
  have p₂ := Glue.isRay_planar hω.1 h₂.2
  have p₃ := Glue.isRay_planar hω.1 h₃.2
  have t₁₂ := Glue.treeLike_of_mem_rays hω.2.2 h₁ h₂
  have t₂₃ := Glue.treeLike_of_mem_rays hω.2.2 h₂ h₃
  have t₁₃ := Glue.treeLike_of_mem_rays hω.2.2 h₁ h₃
  have r₂ : g₂ 0 = g₁ 0 := h₂.1.trans h₁.1.symm
  have r₃ : g₃ 0 = g₁ 0 := h₃.1.trans h₁.1.symm
  rw [endsCCW_iff_treeSBtw (planar_isRay_add_const p₁ z) (planar_isRay_add_const p₂ z)
      (planar_isRay_add_const p₃ z) (by simp [r₂]) (by simp [r₃]) (treeLike_add_const t₁₂ z)
      (treeLike_add_const t₂₃ z) (treeLike_add_const t₁₃ z) (add_const_ne h13 z)
      (add_const_ne h12 z) (add_const_ne h23 z),
    endsCCW_iff_treeSBtw p₁ p₂ p₃ r₂ r₃ t₁₂ t₂₃ t₁₃ h13 h12 h23, treeSBtw_add_const_iff]

end AhlbergHoffman.A2.PartA
