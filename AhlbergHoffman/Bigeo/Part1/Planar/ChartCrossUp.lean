/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.Planar.ChartCross

/-!
# Planar crossings in the upper chart half-plane

Reflected versions of the lower half-plane crossing lemmas, via the coordinate swap.
-/

@[expose] public section

namespace AhlbergHoffman.Bigeo.Part1
open SimpleGraph
open Planar

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀)

/-- Upper half-plane trapping in chart coordinates, with a disjoint upward terminal ray. -/
theorem exists_mem_support_of_chartHalfPlane_up {p r q w : ℤ × ℤ} (P : grid.Walk p r)
    (Q : grid.Walk q w)
    {N : ℤ} (hP : ∀ v ∈ P.support, N ≤ J.x2 v) (hQ : ∀ v ∈ Q.support, N ≤ J.x2 v)
    (hp : J.x2 p = N) (hr : J.x2 r = N) (hq : J.x2 q = N)
    (hpq : J.x1 p < J.x1 q) (hqr : J.x1 q < J.x1 r)
    (hw : ∀ k : ℕ, J.F.R.symm (J.x1 w, J.x2 w + k) ∉ P.support) :
    ∃ v, v ∈ P.support ∧ v ∈ Q.support := by
  apply common_support_of_map (chartSwap J) (chartSwap_injective J) P Q
  refine exists_mem_support_of_halfPlane_ray (P.map (chartSwap J)) (Q.map (chartSwap J))
    (N := N) ?_ ?_ hp hr hq hpq hqr ?_
  · intro v hv
    rw [Walk.support_map, List.mem_map] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    exact hP x hx
  · intro v hv
    rw [Walk.support_map, List.mem_map] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    exact hQ x hx
  · intro k hk
    rw [Walk.support_map, List.mem_map] at hk
    obtain ⟨v, hv, he⟩ := hk
    have he1 := congrArg Prod.fst he
    have he2 := congrArg Prod.snd he
    change J.x2 v = J.x2 w + k at he1
    change J.x1 v = J.x1 w at he2
    apply hw k
    have hvw : v = J.F.R.symm (J.x1 w, J.x2 w + k) := by
      apply J.F.R.injective
      rw [J.F.R.apply_symm_apply]
      exact Prod.ext he2 (by change J.x2 v = J.x2 w + k; omega)
    exact hvw ▸ hv

/-- Crossing chords in the upper chart half-plane. -/
theorem exists_mem_support_of_chartChords_up {a₁ a₂ b₁ b₂ : ℤ × ℤ} (P : grid.Walk a₁ a₂)
    (Q : grid.Walk b₁ b₂) {N : ℤ} (hP : ∀ v ∈ P.support, N ≤ J.x2 v)
    (hQ : ∀ v ∈ Q.support, N ≤ J.x2 v)
    (ha₁ : J.x2 a₁ = N) (ha₂ : J.x2 a₂ = N) (hb₁ : J.x2 b₁ = N) (hb₂ : J.x2 b₂ = N)
    (h1 : J.x1 a₁ < J.x1 b₁) (h2 : J.x1 b₁ < J.x1 a₂) (h3 : J.x1 a₂ < J.x1 b₂) :
    ∃ v, v ∈ P.support ∧ v ∈ Q.support := by
  apply common_support_of_map (chartSwap J) (chartSwap_injective J) P Q
  apply exists_mem_support_of_halfPlane_chords (P.map (chartSwap J)) (Q.map (chartSwap J))
    (N := N) _ _ ha₁ ha₂ hb₁ h1 h2 hb₂ h3
  · intro v hv
    rw [Walk.support_map, List.mem_map] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    exact hP x hx
  · intro v hv
    rw [Walk.support_map, List.mem_map] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    exact hQ x hx

end AhlbergHoffman.Bigeo.Part1
