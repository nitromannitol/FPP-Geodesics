/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Surface.IsCoalescingFamily

import AhlbergHoffman.A2.PartA.Obligations.RayBasics

/-!
# Arrow fields of an environmental coalescing family

The field taking the first step of each family ray is measurable, covariant, and generates the
family by iteration almost surely.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2.PartA

/-- The arrow field obtained from the first step of each ray in a coalescing family. -/
theorem measurable_firstArrowField (P : Measure Config) {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : IsCoalescingFamily P G) :
    ∀ x, Measurable (fun ω => G ω x 1 - x) := by
  intro x
  have hcoord : Measurable (fun ω => G ω x 1) := by
    exact (measurable_pi_iff.mp ((measurable_pi_iff.mp hG.1) x)) 1
  exact hcoord.sub measurable_const

/-- The first-step arrow field inherits the translation covariance of a coalescing family. -/
theorem ae_firstArrowField_covariant (P : Measure Config)
    {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : IsCoalescingFamily P G) :
    ∀ᵐ ω ∂P, ∀ z x, G (R418.envAct z ω) x 1 - x = G ω (x + z) 1 - (x + z) := by
  filter_upwards [hG.2.2.1] with ω hcov
  intro z x
  have hshift : G (R418.envAct z ω) x = fun k => G ω (x + z) k - z := by
    rw [R418.envAct, ← AhlbergHoffman.A2.latticeShift_eq_shift]
    exact hcov x z
  rw [hshift]
  abel_nf

/-- On a conull event, iterating the first-step arrow field of a coalescing family recovers every
ray in the family. -/
theorem ae_arrowPath_eq_of_isCoalescingFamily (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : IsCoalescingFamily P G) :
    ∀ᵐ ω ∂P, ∀ x, arrowPath (fun y => G ω y 1 - y) x = G ω x := by
  have hmetric : ∀ᵐ ω ∂P, IsMetricConfig ω := AhlbergHoffman.A2.ae_isMetricConfig P hP
  filter_upwards [hmetric, hG.2.1, hG.2.2.2] with ω hω hrays hcoal
  obtain ⟨B, hB⟩ := R418.exists_isBusemann ω (hrays 0).2
  have hcompatible :=
    (AhlbergHoffman.A2.PartA.coalescing_family_busemann hω hrays hcoal hB).2.1
  intro x
  funext k
  induction k with
  | zero => exact (hrays x).1.symm
  | succ k ih =>
      rw [arrowPath_succ, ih]
      rw [hcompatible x k 1]
      abel_nf

end AhlbergHoffman.A2.PartA
