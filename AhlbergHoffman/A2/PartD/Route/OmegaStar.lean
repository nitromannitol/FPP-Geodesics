/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.InvariantEvents
public import AhlbergHoffman.A2.PartD.Route.MetricEventMeasurable

/-!
# Existence of the event `Ω_*`
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartD

/-- **Existence of the event `Ω_*`**: under A2, for a canonical cut family `Gm`, there is an event
`Ω_*` for `Gm` (`IsOmegaStar`). -/
theorem exists_isOmegaStar_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r) :
    ∃ Ωs : Set Config, IsOmegaStar P Gm Ωs := by
  obtain ⟨-, hrays, hcov, hco⟩ := hGm.1
  have hae : ∀ᵐ ω ∂P, IsMetricConfig ω ∧ IsAllRootFamily ω (Gm ω) ∧
      ∀ x z : ℤ × ℤ, Gm (latticeShift z ω) x = fun k => Gm ω (x + z) k - z := by
    filter_upwards [ae_isMetricConfig P hP, hrays, hcov, hco] with ω h1 h2 h3 h4
    exact ⟨h1, ⟨h2, h4⟩, h3⟩
  obtain ⟨E, hE, hE0, hinv, hp⟩ := exists_invariant_measurableSet_of_ae hP.ergodic.1 hae
  refine ⟨E, hE, hE0, fun z ω => ?_, hp⟩
  have h1 : latticeShift z ω ∈ E ↔ ω ∈ latticeShift z ⁻¹' E := Iff.rfl
  rw [h1, hinv z]

end AhlbergHoffman.A2.PartD
