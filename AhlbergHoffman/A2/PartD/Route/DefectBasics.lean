/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.R418.Basic.Geodesic
public import AhlbergHoffman.A2.PartD.Core

/-!
# Defect monotonicity and equality of coalescing rays
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartD

/-- **Monotone defects**: pathwise, along a ray `g` from `v` the defect
`j ↦ d(v, g_j)` for any Busemann function `B` is nonnegative and nondecreasing (`d(v, g_j) - d(v, g_i) =
T(g_i, g_j) - B(g_i, g_j) ≥ 0` by additivity of `B` and `B ≤ T`). -/
theorem defect_nonneg_monotone_proof {ω : Config} {G0 : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hB : IsBusemann ω G0 B) {v : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω v) :
    (∀ j, 0 ≤ defect ω B v g j) ∧ Monotone (defect ω B v g) := by
  have hc := isCocycle_of_isBusemann hB
  have hd := isDominated_of_isBusemann hB
  have hmono : Monotone (defect ω B v g) := by
    intro i j hij
    have h1 := R418.passageTime_ray_add hg (Nat.zero_le i) hij
    have h2 := hc v (g i) (g j)
    have h3 := (abs_le.mp (hd (g i) (g j))).2
    rw [hg.1] at h1
    unfold defect
    linarith
  refine ⟨fun j => ?_, hmono⟩
  have h0 : defect ω B v g 0 = 0 := by
    have hT := R418.passageTime_ray_add hg (Nat.zero_le 0) (le_refl 0)
    have hBv := (abs_le.mp (hd v v)).2
    have hBv' := (abs_le.mp (hd v v)).1
    unfold defect
    rw [hg.1] at hT ⊢
    linarith
  exact h0 ▸ hmono (Nat.zero_le j)

/-- **Rays with a common tail from the same vertex are equal**: on a metric configuration two
rays from the same vertex that share a tail are equal (the unique finite geodesic to a common vertex). -/
theorem eq_of_coalesce_rays_proof {ω : Config} (hω : IsMetricConfig ω) {v : ℤ × ℤ} {g h : ℕ → ℤ × ℤ}
    (hg : g ∈ rays ω v) (hh : h ∈ rays ω v) (hgh : Coalesce g h) : g = h :=
  eq_of_coalesce_of_mem_rays hω hg hh hgh

end AhlbergHoffman.A2.PartD
