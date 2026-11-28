/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.FusionRoute.Connectors
public import AhlbergHoffman.A2.PartD.Route.FusionLowering
public import AhlbergHoffman.A2.PartB.TransferAux.Stabilize

/-!
# Deterministic lowering for connector fusion (expansion X2, S7a)

Lowering a sufficiently late heavy edge preserves the input class, forces a coalescing ray from the
new root, and makes every successful connector extension charge the changed edge to an output path.
-/

@[expose] public section

open Set
open scoped NNReal

namespace AhlbergHoffman.A2.PartD



/-- The forcing and pullback conclusions needed for the fusion resampling count. -/
theorem fusion_lowering_core {ω : Config} (hω : IsMetricConfig ω) {v x : ℤ × ℤ}
    {Q : List (ℤ × ℤ)} {C : List Connector} (hfail : FusionFailure ω v Q C x)
    {h : ℕ → ℤ × ℤ} (hh : h ∈ fusionClass ω v Q C) {e : Edge} {s : ℝ≥0} {t δ : ℝ} (hδ : 0 < δ)
    (hheavy : t < (ω e : ℝ)) (hs : (s : ℝ) < t - δ) (hω' : IsMetricConfig (lowerEdge ω e s))
    {N i : ℕ} (hNi : N ≤ i) (hqi : ∀ c ∈ C, c.2.2 ≤ i) (he : s(h i, h (i + 1)) = (e : Sym2 (ℤ × ℤ)))
    (hcut : ∀ z ∈ geoSet ω x (h N), passageTime ω v z < passageTime ω v (h i))
    (hex : ∀ J ≥ N, (passageTime ω x (h N) : ℝ) + passageTime ω (h N) (h J) -
      passageTime ω x (h J) < δ / 2) :
    ¬ FusionFailure (lowerEdge ω e s) v Q C x ∧ (fusionClass (lowerEdge ω e s) v Q C).Nonempty ∧
      ∀ c : Connector, c.1 = x → ∀ h' ∈ fusionClass (lowerEdge ω e s) v Q (c :: C),
        RayUsesEdge h' e ∨ ∃ c' ∈ c :: C, RayUsesEdge (connectorRay c'.1 c'.2.1 h' c'.2.2) e := by
  classical
  have hsle : s ≤ ω e := by
    exact_mod_cast (by linarith only [hs, hheavy, hδ] : (s : ℝ) ≤ ω e)
  have hh' := lowerEdge_preserves_fusionClass_proof hω hh he hqi hsle
  obtain ⟨ρ, hρ, hc, -⟩ := PartB.Transfer.eventually_forward_and_coalesce hω hδ hheavy hs
    hω' hh.1.1 hNi he hcut hex
  refine ⟨fun hf => hf.2 h hh' ρ hρ hc, ⟨h, hh'⟩, fun c hcx h' hh' => ?_⟩
  by_contra hno
  push Not at hno
  have hp := (fusionClass_pullback_proof hsle hh' hno.1 hno.2).2.2
  rw [hcx] at hp
  exact hp hfail

end AhlbergHoffman.A2.PartD
