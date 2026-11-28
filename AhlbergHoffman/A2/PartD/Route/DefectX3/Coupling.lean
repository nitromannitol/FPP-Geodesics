/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.DefectX3.EditGood

/-! # Finite-edit couplings at all roots (X3 S5) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- X3 S5: every lawful finite-edit coupling preserves the canonical tail at every pair of roots. -/
theorem ae_coalesce_of_coupling (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ}
    (hG : IsCanonicalFamily P G r) (F : Finset Edge) (π : Measure (Config × Config))
    (h1 : π.map Prod.fst = P) (h2 : π.map Prod.snd = P)
    (hF : ∀ᵐ p ∂π, ∀ e, e ∉ F → p.1 e = p.2 e) :
    ∀ᵐ p ∂π, ∀ x y, Coalesce (G p.1 x) (G p.2 y) := by
  obtain ⟨Ω₀, _, hfull, _, hedit⟩ := exists_finite_edit_good_set P hP hG
  have hfirst : ∀ᵐ p ∂π, p.1 ∈ Ω₀ := ae_of_ae_map measurable_fst.aemeasurable (by
    rw [h1]
    exact hfull)
  have hsecond : ∀ᵐ p ∂π, p.2 ∈ Ω₀ := ae_of_ae_map measurable_snd.aemeasurable (by
    rw [h2]
    exact hfull)
  filter_upwards [hfirst, hsecond, hF] with p hp hp' hagree
  exact hedit p.1 hp p.2 hp' F hagree

end AhlbergHoffman.A2.PartD
