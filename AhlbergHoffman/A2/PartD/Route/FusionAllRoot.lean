/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.FusionAllRootAux

/-!
# The all-root coalescent family from the absence of failures

Final step of fusion: enumerate `ℤ²`, keep the connector classes nonempty, and
intersect the nested compact classes.
-/

@[expose] public section

open AhlbergHoffman Set

namespace AhlbergHoffman.A2.PartD

/-- **Final step of fusion** (deterministic): if for the cylinder `Cyl_v(Q)` no
failure occurs for any connector list and source, and the cylinder is nonempty, then there is an all-root
coalescent family `H` with `H v ∈ Cyl_v(Q)`. Proof: enumerate `ℤ²`; at step `k` the class `S_{k-1}` is nonempty, pick
a member with a coalescing ray from `x_k`, record it as a connector (`π` = the initial segment of the ray up to the
coalescence index, `q` = the tail index); the classes are nested nonempty compact, an element `g_∞` of the
intersection has all connector rays `connectorRay x_k π_k g_∞ q_k ∈ rays ω x_k`, which coalesce with `g_∞`. -/
theorem exists_allRootFamily_of_no_failure_proof {ω : Config} {v : ℤ × ℤ} {Q : List (ℤ × ℤ)}
    (hQ : (cyl ω v Q).Nonempty) (hgood : ∀ (C : List Connector) (x : ℤ × ℤ), ¬ FusionFailure ω v Q C x) :
    ∃ H : ℤ × ℤ → ℕ → ℤ × ℤ, IsAllRootFamily ω H ∧ H v ∈ cyl ω v Q := by
  have key : ∀ (C : List Connector) (x : ℤ × ℤ), ∃ c : Connector, c.1 = x ∧
      ((fusionClass ω v Q C).Nonempty → (fusionClass ω v Q (C ++ [c])).Nonempty) := by
    intro C x
    by_cases hne : (fusionClass ω v Q C).Nonempty
    · obtain ⟨c, hc1, hc⟩ := fusAll_step hne (hgood C x)
      exact ⟨c, hc1, fun _ => hc⟩
    · exact ⟨(x, [], 0), rfl, fun h => absurd h hne⟩
  choose stp hstp1 hstp2 using key
  let e : ℕ ≃ ℤ × ℤ := (Denumerable.eqv (ℤ × ℤ)).symm
  let S : ℕ → Set (ℕ → ℤ × ℤ) := fun k => fusionClass ω v Q (fusAllChain e stp k)
  have hS0 : S 0 = cyl ω v Q := by
    ext h; simp [S, fusAllChain, fusionClass]
  have hne : ∀ k, (S k).Nonempty := by
    intro k
    induction k with
    | zero => rw [hS0]; exact hQ
    | succ k ih => exact hstp2 _ _ ih
  have hsub : ∀ k, S (k + 1) ⊆ S k := fun k => fusAll_fusionClass_append_subset ω v Q _ _
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hsub hne
    (fusAll_isCompact_fusionClass ω v Q _) fun k => fusAll_isClosed_fusionClass ω v Q _
  rw [Set.mem_iInter] at hg
  have hg0 : g ∈ cyl ω v Q := by rw [← hS0]; exact hg 0
  have hok : ∀ k, ConnectorOK ω g (stp (fusAllChain e stp k) (e k)) := fun k =>
    (hg (k + 1)).2 _ (by simp [fusAllChain])
  refine ⟨fusAllFam v e (fun k => stp (fusAllChain e stp k) (e k)) g,
    fusAll_isAllRootFamily e _ (fun k => hstp1 _ _) hg0 hok, ?_⟩
  simpa [fusAllFam] using hg0

end AhlbergHoffman.A2.PartD
