/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Wedge
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.Coalesce

/-!
# Helper lemmas for `isCoalescingFamily_of_endCollection_coalesce`

Part III, Sections 4.1 and 4.2: two representatives of the same end coincide on the metric event
(finite uniqueness of geodesics), so a collection whose members pairwise coalesce at the origin has a single
representative `H 0 ω` at each root, and the translation clause of the collection descends to `H 0`.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.Prescribed

/-- Coalescence of paths is symmetric. -/
theorem singleEndFamily_coalesce_symm {f g : ℕ → ℤ × ℤ} (h : Coalesce f g) : Coalesce g f := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨b, a, fun k => (hab k).symm⟩

/-- Coalescence of paths is transitive. -/
theorem singleEndFamily_coalesce_trans {f g h : ℕ → ℤ × ℤ} (hfg : Coalesce f g) (hgh : Coalesce g h) :
    Coalesce f h := by
  obtain ⟨a, b, hab⟩ := hfg
  obtain ⟨c, d, hcd⟩ := hgh
  refine ⟨a + c, b + d, fun k => ?_⟩
  have h1 : f (a + c + k) = g (b + (c + k)) := by
    have := hab (c + k)
    rwa [← Nat.add_assoc] at this
  have h2 : g (c + (b + k)) = h (d + (b + k)) := hcd (b + k)
  rw [h1, show b + (c + k) = c + (b + k) by omega, h2]
  congr 1
  omega

/-- On the metric event, two represented ends whose representatives at the origin coalesce are equal at
every root. -/
theorem singleEndFamily_eq_of_coalesce {ω : Config} (hω : IsMetricConfig ω)
    {F G : ℤ × ℤ → ℕ → ℤ × ℤ} (hF : IsRepresentedEnd ω F) (hG : IsRepresentedEnd ω G)
    (hc : Coalesce (F 0) (G 0)) (x : ℤ × ℤ) : F x = G x :=
  eq_of_coalesce_of_mem_rays hω (hF.1 x) (hG.1 x)
    (singleEndFamily_coalesce_trans (singleEndFamily_coalesce_trans (hF.2 x 0) hc) (hG.2 0 x))

/-- Almost surely every member of a collection with pairwise coalescing origin representatives equals the
member `H 0` at every root. -/
theorem singleEndFamily_ae_eq (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hHB : IsEndCollection P H B) (hco : ∀ᵐ ω ∂P, ∀ i j : ℕ, Coalesce (H i ω 0) (H j ω 0)) :
    ∀ᵐ ω ∂P, ∀ (i : ℕ) (x : ℤ × ℤ), H i ω x = H 0 ω x := by
  filter_upwards [ae_isMetricConfig P hP, hHB.2.2.1, hco] with ω hω hend hc i x
  exact singleEndFamily_eq_of_coalesce hω (hend i).1 (hend 0).1 (hc i 0) x

/-- The almost-sure uniqueness of the representative at every root is inherited at every translate
`θ_z ω`, simultaneously for all `z`. -/
theorem singleEndFamily_ae_eq_shift (P : Measure Config) (hP : AssumptionA2 P)
    (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (h : ∀ᵐ ω ∂P, ∀ (i : ℕ) (x : ℤ × ℤ), H i ω x = H 0 ω x) :
    ∀ᵐ ω ∂P, ∀ (z : ℤ × ℤ) (i : ℕ) (x : ℤ × ℤ),
      H i (latticeShift z ω) x = H 0 (latticeShift z ω) x :=
  ae_all_iff.2 fun z => (hP.ergodic.1 z).quasiMeasurePreserving.ae h

/-- The translation clause of an end collection descends to the member `H 0` once all members agree at
every translate. -/
theorem singleEndFamily_covariant (P : Measure Config) (hP : AssumptionA2 P)
    (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hHB : IsEndCollection P H B)
    (h : ∀ᵐ ω ∂P, ∀ (i : ℕ) (x : ℤ × ℤ), H i ω x = H 0 ω x) :
    ∀ᵐ ω ∂P, ∀ x z : ℤ × ℤ, H 0 (latticeShift z ω) x = fun k => H 0 ω (x + z) k - z := by
  filter_upwards [hHB.2.2.2.1, singleEndFamily_ae_eq_shift P hP H h] with ω hcov hshift x z
  obtain ⟨j, hj⟩ := hcov z 0
  rw [← hshift z j x]
  funext k
  exact hj x k

end AhlbergHoffman.A2.Prescribed
