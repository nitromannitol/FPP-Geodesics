/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.RayMeasurability
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics

/-!
# Compactness of the fusion classes

For every configuration, root, prefix path and finite list of connector conditions the class
`S(ω, v, Q, C)` is compact in the ray space `ℕ → ℤ²`: it is a closed subset of the compact set of rays
from `v`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace AhlbergHoffman.A2.PartD

theorem fusionClass_continuous_connectorRay (x : ℤ × ℤ) (π : List (ℤ × ℤ)) (q : ℕ) :
    Continuous fun h : ℕ → ℤ × ℤ => connectorRay x π h q := by
  refine continuous_pi fun k => ?_
  unfold connectorRay
  by_cases h0 : k = 0
  · simp only [h0, dite_true]; exact continuous_const
  · by_cases hk : k ≤ π.length
    · simp only [h0, hk, dite_true, dite_false]; exact continuous_const
    · simp only [h0, hk, dite_false]; exact continuous_apply _

theorem fusionClass_isClosed_connectorOK (ω : Config) (c : Connector) :
    IsClosed {h : ℕ → ℤ × ℤ | ConnectorOK ω h c} := by
  have h1 : IsClosed {h : ℕ → ℤ × ℤ | (c.1 :: c.2.1).getLast (List.cons_ne_nil _ _) = h c.2.2} :=
    isClosed_eq continuous_const (continuous_apply _)
  have h2 : IsClosed {h : ℕ → ℤ × ℤ | connectorRay c.1 c.2.1 h c.2.2 ∈ rays ω c.1} :=
    (PartA.isCompact_rays ω c.1).isClosed.preimage
      (fusionClass_continuous_connectorRay c.1 c.2.1 c.2.2)
  exact h1.inter h2

theorem fusionClass_isClosed (ω : Config) (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) :
    IsClosed (fusionClass ω v Q C) := by
  have hcyl : IsClosed {h : ℕ → ℤ × ℤ | ∀ i (hi : i < Q.length), h (i + 1) = Q[i]} := by
    have : {h : ℕ → ℤ × ℤ | ∀ i (hi : i < Q.length), h (i + 1) = Q[i]} =
        ⋂ i : ℕ, ⋂ (hi : i < Q.length), {h | h (i + 1) = Q[i]} := by ext h; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_iInter fun hi =>
      isClosed_eq (continuous_apply _) continuous_const
  have hC : IsClosed {h : ℕ → ℤ × ℤ | ∀ c ∈ C, ConnectorOK ω h c} := by
    have : {h : ℕ → ℤ × ℤ | ∀ c ∈ C, ConnectorOK ω h c} =
        ⋂ c : Connector, ⋂ (_ : c ∈ C), {h | ConnectorOK ω h c} := by ext h; simp
    rw [this]
    exact isClosed_iInter fun c => isClosed_iInter fun _ => fusionClass_isClosed_connectorOK ω c
  have : fusionClass ω v Q C = (rays ω v ∩ {h | ∀ i (hi : i < Q.length), h (i + 1) = Q[i]}) ∩
      {h | ∀ c ∈ C, ConnectorOK ω h c} := by
    ext h; simp only [fusionClass, cyl, mem_inter_iff, mem_ofPred_eq]
  rw [this]
  exact ((PartA.isCompact_rays ω v).isClosed.inter hcyl).inter hC

/-- **Compactness of the constrained class**: for every configuration, root, prefix path and finite
list of connector conditions the class `S(ω, v, Q, C)` is compact in the ray space `ℕ → ℤ²` (product of discrete
topologies). Proof: closed subset of the compact `rays ω v` (`PartA.isCompact_rays`); the cylinder and the end-point
equation are closed, and `h ↦ connectorRay x π h q` is continuous (each coordinate reads one coordinate of `h`) into
the closed set `rays ω x`. No caps. -/
theorem isCompact_fusionClass_proof (ω : Config) (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) :
    IsCompact (fusionClass ω v Q C) :=
  (PartA.isCompact_rays ω v).of_isClosed_subset (fusionClass_isClosed ω v Q C)
    fun _ hh => hh.1.1

end AhlbergHoffman.A2.PartD
