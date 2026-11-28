/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.R418.Rayb.Cocycle
public import AhlbergHoffman.R418.Trap.Shift

/-!
# Compatibility of a coalescing family with its tails

On the metric event, the member of a coalescing family rooted at a point of another member agrees
with the corresponding tail.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartA

/-- A coalescing family of rays agrees with the tail rooted at each vertex of a family ray. -/
theorem coalescingFamily_tail_eq {ω : Config} (hω : IsMetricConfig ω)
    {H : ℤ × ℤ → ℕ → ℤ × ℤ} (hH : ∀ x, H x ∈ rays ω x)
    (hcoal : ∀ x y, Coalesce (H x) (H y)) (x : ℤ × ℤ) (k : ℕ) :
    H (H x k) = fun j => H x (k + j) := by
  let tail : ℕ → ℤ × ℤ := fun j => H x (k + j)
  have htail : tail ∈ rays ω (H x k) := by
    simpa [tail] using AhlbergHoffman.R418.Trap.mem_rays_suffix (hH x) k
  obtain ⟨a, b, hab⟩ := hcoal (H x k) x
  let d : ℕ := k - b
  let i : ℕ := a + d
  let l : ℕ := b + d
  have hkl : k ≤ l := by
    dsimp [l, d]
    omega
  have hco : Coalesce (H (H x k)) tail := by
    refine ⟨i, l - k, fun n => ?_⟩
    have hshift : H (H x k) (i + n) = H x (l + n) := by
      simpa [i, l, d, Nat.add_assoc] using hab (d + n)
    have hindex : k + (l - k + n) = l + n := by omega
    change H (H x k) (i + n) = H x (k + (l - k + n))
    rw [hindex]
    exact hshift
  have heq := AhlbergHoffman.A2.eq_of_coalesce_of_mem_rays hω (hH (H x k)) htail hco
  funext j
  simpa [tail] using congrFun heq j

end AhlbergHoffman.A2.PartA
