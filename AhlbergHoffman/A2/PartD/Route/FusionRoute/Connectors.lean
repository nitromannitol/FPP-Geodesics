/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.FusionFailureBorel

/-!
# Connectors and the fusion failure event

The connector formulation of coalescence, and the equivalent empty-extension formulation of failure.
These deterministic statements use no metric or gap hypotheses (expansion X2, S5).
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartD



/-- A connector has the same tail as the path to which it attaches. -/
theorem coalesce_connectorRay (x : ℤ × ℤ) (π : List (ℤ × ℤ)) (h : ℕ → ℤ × ℤ) (q : ℕ) :
    Coalesce (connectorRay x π h q) h := by
  refine ⟨π.length + 1, q + 1, fun k => ?_⟩
  unfold connectorRay
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  congr 1
  omega

/-- The finite initial segment of a coalescing ray supplies a connector. -/
theorem exists_connectorOK_of_coalesce {ω : Config} {x : ℤ × ℤ} {ρ g : ℕ → ℤ × ℤ}
    (hρ : ρ ∈ rays ω x) (hc : Coalesce ρ g) : ∃ c : Connector, c.1 = x ∧ ConnectorOK ω g c := by
  obtain ⟨π, q, hq⟩ := (fusionFail_exists_ray_coalesce_iff ω x g).1 ⟨ρ, hρ, hc⟩
  exact ⟨(x, π, q), rfl, hq⟩

/-- Failure means that the nonempty class has no nonempty connector extension from `x`. -/
theorem fusionFailure_iff {ω : Config} {v : ℤ × ℤ} {Q : List (ℤ × ℤ)} {C : List Connector}
    {x : ℤ × ℤ} :
    FusionFailure ω v Q C x ↔ (fusionClass ω v Q C).Nonempty ∧
      ∀ c : Connector, c.1 = x → fusionClass ω v Q (c :: C) = ∅ := by
  constructor
  · rintro ⟨hne, hf⟩
    refine ⟨hne, fun c hcx => Set.eq_empty_iff_forall_notMem.2 fun g hg => ?_⟩
    have hgC : g ∈ fusionClass ω v Q C :=
      ⟨hg.1, fun c' hc' => hg.2 c' (List.mem_cons_of_mem c hc')⟩
    have hρ := (hg.2 c List.mem_cons_self).2
    rw [hcx] at hρ
    exact hf g hgC _ hρ (coalesce_connectorRay _ _ _ _)
  · rintro ⟨hne, hf⟩
    refine ⟨hne, fun g hg ρ hρ hc => ?_⟩
    obtain ⟨c, hcx, hcg⟩ := exists_connectorOK_of_coalesce hρ hc
    have hmem : g ∈ fusionClass ω v Q (c :: C) := by
      refine ⟨hg.1, fun c' hc' => ?_⟩
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact hcg
      · exact hg.2 c' hc'
    rw [hf c hcx] at hmem
    exact hmem

end AhlbergHoffman.A2.PartD
