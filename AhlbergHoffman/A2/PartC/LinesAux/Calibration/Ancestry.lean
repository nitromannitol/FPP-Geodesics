/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Surface.IsCoalescingFamily
public import AhlbergHoffman.R418.Basic.Geodesic

/-! # A two-sided path in a coalescing family has infinitely many ancestors -/

@[expose] public section

open Set
open scoped NNReal

namespace AhlbergHoffman.A2.PartC.Calibration

theorem tight_of_passageTime_eq {ω : Config} {g : ℕ → ℤ × ℤ}
    (hr : IsRay ω g) {B : ℤ × ℤ → ℤ × ℤ → ℝ} (n : ℕ)
    (hB : B (g n) (g (n + 1)) = passageTime ω (g n) (g (n + 1))) :
    IsTightSuccessor ω B (g n) (g (n + 1)) := by
  obtain ⟨ha, hg⟩ := hr
  refine ⟨ha n, hB.trans ?_⟩
  have hh := congrArg ((↑) : ℝ≥0 → ℝ) (hg n 1)
  rw [R418.Exist.walkCost_raySegment] at hh
  simpa only [Finset.sum_range_one, add_zero] using hh.symm

theorem family_step {ω : Config} (hω : IsMetricConfig ω)
    {H : ℤ × ℤ → ℕ → ℤ × ℤ} (hr : ∀ x, H x ∈ rays ω x)
    (hc : ∀ x y, Coalesce (H x) (H y)) (x : ℤ × ℤ) (n : ℕ) :
    H x (n + 1) = H (H x n) 1 := by
  obtain ⟨a, b, hab⟩ := hc x (H x n)
  have ht : R418.Coalesce (fun k => H x (n + k)) (H (H x n)) := by
    refine ⟨a, b + n, fun k => ?_⟩
    simpa only [add_assoc, add_left_comm n a] using hab (n + k)
  exact congrFun (R418.eq_of_coalesce hω.2.2 (R418.Trap.mem_rays_suffix (hr x) n)
    (hr (H x n)) ht) 1

theorem infinite_ancestors_of_line {ω : Config} (hω : IsMetricConfig ω)
    {H : ℤ × ℤ → ℕ → ℤ × ℤ} (hr : ∀ x, H x ∈ rays ω x)
    (hc : ∀ x y, Coalesce (H x) (H y)) {ℓ : ℤ → ℤ × ℤ}
    (hℓ : Function.Injective ℓ) (hs : ∀ i, ℓ (i + 1) = H (ℓ i) 1) :
    (ancestors H (ℓ 0)).Infinite := by
  have hpath : ∀ (n : ℕ) (i : ℤ), H (ℓ i) n = ℓ (i + n) := by
    intro n
    induction n with
    | zero => intro i; simpa only [Nat.cast_zero, add_zero] using (hr (ℓ i)).1
    | succ n ih =>
      intro i
      rw [family_step hω hr hc, ih, ← hs]
      congr 1
      push_cast
      ring
  have hinj : Function.Injective (fun n : ℕ => ℓ (-(n : ℤ))) := by
    intro n m h
    have := hℓ h
    omega
  apply (infinite_range_of_injective hinj).mono
  rintro _ ⟨n, rfl⟩
  exact ⟨n, by simpa only [neg_add_cancel] using hpath n (-(n : ℤ))⟩

end AhlbergHoffman.A2.PartC.Calibration
