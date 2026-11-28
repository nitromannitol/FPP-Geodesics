/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.Obligations.RayBasics
public import AhlbergHoffman.A2.PartD.Infra.Condensation

/-!
# Ray-count trichotomy

The set of rays from a vertex is finite, countably infinite, or of the cardinality of the continuum.
-/

@[expose] public section

open AhlbergHoffman Set

namespace AhlbergHoffman.A2.PartD

theorem rays_finite_or_card_eq_aleph0_or_continuum (ω : Config) (x : ℤ × ℤ) :
    (rays ω x).Finite ∨ Cardinal.mk (rays ω x) = Cardinal.aleph0 ∨
      Cardinal.mk (rays ω x) = Cardinal.continuum := by
  by_cases hc : (rays ω x).Countable
  · by_cases hf : (rays ω x).Finite
    · exact Or.inl hf
    · refine Or.inr (Or.inl ?_)
      have := hc.to_subtype
      have : Infinite (rays ω x) := Set.infinite_coe_iff.mpr hf
      exact Cardinal.mk_eq_aleph0 _
  · exact Or.inr (Or.inr (card_eq_continuum_of_isClosed_of_not_countable
      (AhlbergHoffman.A2.PartA.isCompact_rays ω x).isClosed hc))

end AhlbergHoffman.A2.PartD
