/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics
public import AhlbergHoffman.A2.PartA.NonAlternationAuxOrder

/-!
# Auxiliary facts for the all-root family

Closedness and compactness of the fusion classes, the connector read off a coalescence, and the
step lemma of the enumeration of `ℤ²`.
-/

@[expose] public section

open AhlbergHoffman Set

namespace AhlbergHoffman.A2.PartD



theorem fusAll_continuous_connectorRay (x : ℤ × ℤ) (π : List (ℤ × ℤ)) (q : ℕ) :
    Continuous fun h : ℕ → ℤ × ℤ => connectorRay x π h q := by
  refine continuous_pi fun k => ?_
  unfold connectorRay
  split_ifs
  · exact continuous_const
  · exact continuous_const
  · exact continuous_apply _

theorem fusAll_isClosed_connectorOK (ω : Config) (c : Connector) :
    IsClosed {h : ℕ → ℤ × ℤ | ConnectorOK ω h c} := by
  have h1 : IsClosed {h : ℕ → ℤ × ℤ | (c.1 :: c.2.1).getLast (List.cons_ne_nil _ _) = h c.2.2} :=
    isClosed_eq continuous_const (continuous_apply _)
  have h2 : IsClosed {h : ℕ → ℤ × ℤ | connectorRay c.1 c.2.1 h c.2.2 ∈ rays ω c.1} :=
    (AhlbergHoffman.A2.PartA.isCompact_rays ω c.1).isClosed.preimage
      (fusAll_continuous_connectorRay c.1 c.2.1 c.2.2)
  exact h1.inter h2

theorem fusAll_isClosed_fusionClass (ω : Config) (v : ℤ × ℤ) (Q : List (ℤ × ℤ))
    (C : List Connector) : IsClosed (fusionClass ω v Q C) := by
  have h1 : IsClosed (rays ω v) := (AhlbergHoffman.A2.PartA.isCompact_rays ω v).isClosed
  have h2 : IsClosed {g : ℕ → ℤ × ℤ | ∀ i (hi : i < Q.length), g (i + 1) = Q[i]} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun hi =>
      isClosed_eq (continuous_apply _) continuous_const
  have h3 : IsClosed (⋂ c ∈ C, {h : ℕ → ℤ × ℤ | ConnectorOK ω h c}) :=
    isClosed_biInter fun c _ => fusAll_isClosed_connectorOK ω c
  have : fusionClass ω v Q C =
      rays ω v ∩ {g : ℕ → ℤ × ℤ | ∀ i (hi : i < Q.length), g (i + 1) = Q[i]} ∩
        ⋂ c ∈ C, {h : ℕ → ℤ × ℤ | ConnectorOK ω h c} := by
    ext h
    simp only [fusionClass, cyl, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
  rw [this]
  exact (h1.inter h2).inter h3

theorem fusAll_isCompact_fusionClass (ω : Config) (v : ℤ × ℤ) (Q : List (ℤ × ℤ))
    (C : List Connector) : IsCompact (fusionClass ω v Q C) :=
  (AhlbergHoffman.A2.PartA.isCompact_rays ω v).of_isClosed_subset
    (fusAll_isClosed_fusionClass ω v Q C) fun _ hg => hg.1.1

theorem fusAll_fusionClass_append_subset (ω : Config) (v : ℤ × ℤ) (Q : List (ℤ × ℤ))
    (C : List Connector) (c : Connector) :
    fusionClass ω v Q (C ++ [c]) ⊆ fusionClass ω v Q C := by
  intro h hh
  exact ⟨hh.1, fun d hd => hh.2 d (List.mem_append_left _ hd)⟩

/-- The connector ray coalesces with the ray it is attached to. -/
theorem fusAll_coalesce_connectorRay (x : ℤ × ℤ) (π : List (ℤ × ℤ)) (h : ℕ → ℤ × ℤ) (q : ℕ)
    (hlast : (x :: π).getLast (List.cons_ne_nil _ _) = h q) :
    Coalesce (connectorRay x π h q) h := by
  refine ⟨π.length, q, fun k => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.add_zero]
    rw [← hlast]
    unfold connectorRay
    rcases Nat.eq_zero_or_pos π.length with h0 | h0
    · rw [dite_eq_left h0]
      have : π = [] := List.length_eq_zero_iff.mp h0
      subst this; rfl
    · rw [dite_eq_right (by omega), dite_eq_left le_rfl]
      have : π ≠ [] := List.length_pos_iff.mp h0
      rw [List.getLast_cons this, List.getLast_eq_getElem]
  · unfold connectorRay
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    congr 1
    omega

/-- A coalescence of a ray from `x` with `g` gives a connector from `x` ending on `g`. -/
theorem fusAll_connector_of_coalesce {ω : Config} {x : ℤ × ℤ} {ρ g : ℕ → ℤ × ℤ}
    (hρ : ρ ∈ rays ω x) (hc : Coalesce ρ g) :
    ∃ c : Connector, c.1 = x ∧ ConnectorOK ω g c := by
  obtain ⟨i, j, hij⟩ := hc
  set π : List (ℤ × ℤ) := pathPrefix ρ i with hπ
  have hlen : π.length = i := by simp [hπ, pathPrefix]
  have hget : ∀ k (hk : k < π.length), π[k] = ρ (k + 1) := by
    intro k hk; simp [hπ, pathPrefix]
  have hlast : (x :: π).getLast (List.cons_ne_nil _ _) = g j := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · have : π = [] := List.length_eq_zero_iff.mp (by omega)
      rw [this]
      simp only [List.getLast_singleton]
      have := hij 0
      simp only [h0, Nat.add_zero] at this
      rw [← this]; exact hρ.1.symm
    · have hne : π ≠ [] := List.length_pos_iff.mp (by omega)
      rw [List.getLast_cons hne, List.getLast_eq_getElem, hget _ (by omega)]
      have := hij 0
      simp only [Nat.add_zero] at this
      rw [← this]
      congr 1
      omega
  have hρeq : connectorRay x π g j = ρ := by
    funext k
    unfold connectorRay
    by_cases h0 : k = 0
    · rw [dite_eq_left h0, h0]; exact hρ.1.symm
    · rw [dite_eq_right h0]
      by_cases hk : k ≤ π.length
      · rw [dite_eq_left hk, hget _ (by omega)]
        congr 1; omega
      · rw [dite_eq_right hk]
        have := hij (k - i)
        rw [hlen] at hk ⊢
        have e : i + (k - i) = k := by omega
        rw [e] at this
        rw [this]
  exact ⟨(x, π, j), rfl, hlast, by simpa [hρeq] using hρ⟩

/-- The step of the enumeration: absence of failure yields a connector keeping the class nonempty. -/
theorem fusAll_step {ω : Config} {v : ℤ × ℤ} {Q : List (ℤ × ℤ)} {C : List Connector}
    {x : ℤ × ℤ} (hne : (fusionClass ω v Q C).Nonempty) (hgood : ¬ FusionFailure ω v Q C x) :
    ∃ c : Connector, c.1 = x ∧ (fusionClass ω v Q (C ++ [c])).Nonempty := by
  have : ∃ g ∈ fusionClass ω v Q C, ∃ ρ ∈ rays ω x, Coalesce ρ g := by
    by_contra hcon
    exact hgood ⟨hne, fun g hg ρ hρ hco => hcon ⟨g, hg, ρ, hρ, hco⟩⟩
  obtain ⟨g, hg, ρ, hρ, hco⟩ := this
  obtain ⟨c, hc1, hcok⟩ := fusAll_connector_of_coalesce hρ hco
  refine ⟨c, hc1, g, hg.1, fun d hd => ?_⟩
  rcases List.mem_append.mp hd with hd | hd
  · exact hg.2 d hd
  · rw [List.mem_singleton] at hd; rw [hd]; exact hcok

/-- The connector lists of the enumeration: step `k` appends the connector chosen for `e k`. -/
def fusAllChain (e : ℕ → ℤ × ℤ) (stp : List Connector → ℤ × ℤ → Connector) : ℕ → List Connector
  | 0 => []
  | k + 1 => fusAllChain e stp k ++ [stp (fusAllChain e stp k) (e k)]

/-- The all-root family read off the connectors `c k` (for the source `e k`) and the ray `g`. -/
def fusAllFam (v : ℤ × ℤ) (e : ℕ ≃ ℤ × ℤ) (c : ℕ → Connector) (g : ℕ → ℤ × ℤ) (x : ℤ × ℤ) :
    ℕ → ℤ × ℤ :=
  if x = v then g else connectorRay x (c (e.symm x)).2.1 g (c (e.symm x)).2.2

theorem fusAll_isAllRootFamily {ω : Config} {v : ℤ × ℤ} {Q : List (ℤ × ℤ)} (e : ℕ ≃ ℤ × ℤ)
    (c : ℕ → Connector) (hc1 : ∀ k, (c k).1 = e k) {g : ℕ → ℤ × ℤ} (hg : g ∈ cyl ω v Q)
    (hok : ∀ k, ConnectorOK ω g (c k)) : IsAllRootFamily ω (fusAllFam v e c g) := by
  have hco : ∀ x, Coalesce (fusAllFam v e c g x) g := by
    intro x
    unfold fusAllFam
    by_cases hx : x = v
    · rw [ite_eq_left hx]; exact ⟨0, 0, fun _ => rfl⟩
    · rw [ite_eq_right hx]
      obtain ⟨k, rfl⟩ := e.surjective x
      simp only [Equiv.symm_apply_apply]
      rw [← hc1 k]
      exact fusAll_coalesce_connectorRay _ _ _ _ (hok k).1
  have hr : ∀ x, fusAllFam v e c g x ∈ rays ω x := by
    intro x
    unfold fusAllFam
    by_cases hx : x = v
    · rw [ite_eq_left hx, hx]; exact hg.1
    · rw [ite_eq_right hx]
      obtain ⟨k, rfl⟩ := e.surjective x
      simp only [Equiv.symm_apply_apply]
      rw [← hc1 k]
      exact (hok k).2
  refine ⟨hr, fun x y => ?_⟩
  exact AhlbergHoffman.A2.PartA.coalesce_trans (hco x) (AhlbergHoffman.A2.PartA.coalesce_symmetric (hco y))

end AhlbergHoffman.A2.PartD
