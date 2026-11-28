/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Basic.Extension
public import AhlbergHoffman.Statements.Rays

/-!
# Covariant and coalescing families of rays

A family of rays on a stationary extension `(Ω, Q, τ, π)` assigns to `ω` and each root `x` a path
`G ω x : ℕ → ℤ × ℤ` from `x`. The `rayb`, `trap`, `stability` and `equal` lemmas, the coalescence
proposition and the sector theorem use families that are measurable, covariant under the action, and almost
surely consist of geodesic rays of the environment `π ω`; *coalescing* families moreover have,
almost surely, pairwise coalescing rays. On the extension `(Config, P, envAct, id)`
(`isStationaryExtension_self`) these are the environment-measurable covariant families.

* `AhlbergHoffman.R418.Coalesce`: two paths have the same ordered tail;
* `AhlbergHoffman.R418.IsCovariantRayFamily`, `AhlbergHoffman.R418.IsCoalescingRayFamily`;
* `AhlbergHoffman.R418.forwardPath`: the forward path of a successor map (a directed graph with one
  outgoing edge at each vertex), with its covariance `forwardPath_covariant`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.R418

/-- Two paths **coalesce**: they have the same ordered tail. -/
def Coalesce (g h : ℕ → ℤ × ℤ) : Prop :=
  ∃ a b : ℕ, ∀ n, g (a + n) = h (b + n)

/-- **Covariant family of rays** on a stationary extension `(Ω, Q, τ, π)`: `ω ↦ G ω x n` is
measurable; `G (τ z ω) x = G ω (x + z) - z` for every `ω`; and almost surely every `G ω x` is a
geodesic ray of the environment `π ω` from `x`. -/
structure IsCovariantRayFamily {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (τ : ℤ × ℤ → Ω → Ω) (π : Ω → Config) (G : Ω → ℤ × ℤ → ℕ → ℤ × ℤ) : Prop where
  measurable : ∀ x n, Measurable fun ω => G ω x n
  covariant : ∀ ω z x n, G (τ z ω) x n = G ω (x + z) n - z
  ae_mem_rays : ∀ᵐ ω ∂Q, ∀ x, G ω x ∈ rays (π ω) x

/-- **Coalescing family of rays**: a covariant family of rays whose rays almost surely coalesce
pairwise. -/
structure IsCoalescingRayFamily {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (τ : ℤ × ℤ → Ω → Ω) (π : Ω → Config) (G : Ω → ℤ × ℤ → ℕ → ℤ × ℤ) : Prop
    extends IsCovariantRayFamily Q τ π G where
  ae_coalesce : ∀ᵐ ω ∂Q, ∀ x y, Coalesce (G ω x) (G ω y)

/-- The forward path from `x` of a successor map `s` (a directed graph on `ℤ²` with one outgoing
edge at each vertex). -/
def forwardPath (s : ℤ × ℤ → ℤ × ℤ) (x : ℤ × ℤ) : ℕ → ℤ × ℤ :=
  fun n => s^[n] x

theorem forwardPath_zero (s : ℤ × ℤ → ℤ × ℤ) (x : ℤ × ℤ) : forwardPath s x 0 = x := rfl

theorem forwardPath_succ (s : ℤ × ℤ → ℤ × ℤ) (x : ℤ × ℤ) (n : ℕ) :
    forwardPath s x (n + 1) = s (forwardPath s x n) :=
  Function.iterate_succ_apply' s n x

/-- Forward paths of a translated successor map are translated forward paths. -/
theorem forwardPath_covariant {s t : ℤ × ℤ → ℤ × ℤ} {z : ℤ × ℤ}
    (h : ∀ x, t x = s (x + z) - z) (x : ℤ × ℤ) (n : ℕ) :
    forwardPath t x n = forwardPath s (x + z) n - z := by
  induction n with
  | zero => simp [forwardPath_zero]
  | succ n ih => rw [forwardPath_succ, forwardPath_succ, h, ih, sub_add_cancel]

/-- A measurable covariant successor map gives a measurable covariant family of forward paths. -/
theorem measurable_forwardPath {Ω : Type*} [MeasurableSpace Ω] {s : Ω → ℤ × ℤ → ℤ × ℤ}
    (hs : ∀ x, Measurable fun ω => s ω x) (x : ℤ × ℤ) (n : ℕ) :
    Measurable fun ω => forwardPath (s ω) x n := by
  have hU : Measurable fun p : Ω × (ℤ × ℤ) => s p.1 p.2 := measurable_from_prod_countable_left hs
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [forwardPath_succ]
    exact hU.comp (measurable_id.prodMk ih)

end AhlbergHoffman.R418
