/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.R418.Basic.Geodesic
public import AhlbergHoffman.R418.Rayb.Cocycle

/-!
# Rays with non-disjoint tails coalesce

Under unique finite geodesics, two rays whose tails always meet (`¬ DisjointTails`) coalesce; a coalescing
pair with the same supporting label uniqueness has equal labels.
-/

@[expose] public section

namespace AhlbergHoffman.Bigeo.Part1

theorem disjointTails_symm {p q : ℕ → ℤ × ℤ} (h : DisjointTails p q) : DisjointTails q p := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨b, a, fun i j => (hab j i).symm⟩

theorem coalesce_of_not_disjointTails {ω : Config}
    (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) {x y : ℤ × ℤ}
    {p q : ℕ → ℤ × ℤ} (hp : p ∈ rays ω x) (hq : q ∈ rays ω y) (h : ¬ DisjointTails p q) :
    R418.Coalesce p q := by
  have h' : ∀ a b : ℕ, ∃ i j : ℕ, p (a + i) = q (b + j) := by
    intro a b
    by_contra hc
    push Not at hc
    exact h ⟨a, b, hc⟩
  obtain ⟨i₀, j₀, h0⟩ := h' 0 0
  simp only [zero_add] at h0
  have hp' := R418.Trap.mem_rays_suffix hp i₀
  have hq' := R418.Trap.mem_rays_suffix hq j₀
  rw [← h0] at hq'
  have ht := Glue.treeLike_of_mem_rays hu hp' hq'
  refine ⟨i₀, j₀, fun n => ?_⟩
  obtain ⟨i, j, hij⟩ := h' (i₀ + n) (j₀ + n)
  have hij' : p (i₀ + (n + i)) = q (j₀ + (n + j)) := by
    rw [← add_assoc, ← add_assoc]; exact hij
  obtain ⟨he, hk⟩ := ht (n + i) (n + j) hij'
  exact hk n (by omega)

theorem eq_of_coalesce_label {ω : Config} {μ : PlaneNorm} {p q : ℕ → ℤ × ℤ}
    {ρp ρq : Plane →L[ℝ] ℝ} (hc : R418.Coalesce p q) (hp : BusemannLinearTo ω p ρp)
    (hq : BusemannLinearTo ω q ρq) (hsp : IsSupporting μ ρp) (hsq : IsSupporting μ ρq)
    (huniq : ∃! ρ : Plane →L[ℝ] ℝ, IsSupporting μ ρ ∧ BusemannLinearTo ω q ρ) : ρp = ρq := by
  obtain ⟨B, hB, hl⟩ := hp
  obtain ⟨B', hB', hl'⟩ := hq
  have := R418.isBusemann_eq_of_coalesce hB hB' hc
  subst this
  have h1 : BusemannLinearTo ω q ρp := ⟨B, hB', hl⟩
  exact (huniq.unique ⟨hsp, h1⟩ ⟨hsq, ⟨B, hB', hl'⟩⟩)

end AhlbergHoffman.Bigeo.Part1
