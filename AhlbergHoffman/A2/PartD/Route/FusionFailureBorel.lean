/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.FusionClassBorel

/-!
# Borel measurability of the fusion failure event

Coalescence of a ray from `x` with a member `g` of the class is the same as a connector condition
`(x, π, q)` on `g` for some finite path `π` and index `q`; hence the complement of the failure event
inside the nonemptiness event is a countable union of nonemptiness events of longer connector lists
(by the Borel nonemptiness test).
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartD

theorem fusionFail_getLast_range (x : ℤ × ℤ) (ρ : ℕ → ℤ × ℤ) (hx : ρ 0 = x) (i : ℕ) :
    (x :: (List.range i).map fun k => ρ (k + 1)).getLast (List.cons_ne_nil _ _) = ρ i := by
  cases i with
  | zero => simp [hx]
  | succ i => simp [List.range_succ]

theorem fusionFail_exists_ray_coalesce_iff (ω : Config) (x : ℤ × ℤ) (g : ℕ → ℤ × ℤ) :
    (∃ ρ ∈ rays ω x, Coalesce ρ g) ↔ ∃ (π : List (ℤ × ℤ)) (q : ℕ), ConnectorOK ω g (x, π, q) := by
  constructor
  · rintro ⟨ρ, hρ, i, j, hij⟩
    refine ⟨(List.range i).map fun k => ρ (k + 1), j, ?_, ?_⟩
    · show _ = g j
      rw [fusionFail_getLast_range x ρ hρ.1 i]
      simpa using hij 0
    · show connectorRay x _ g j ∈ rays ω x
      have : connectorRay x ((List.range i).map fun k => ρ (k + 1)) g j = ρ := by
        funext k
        unfold connectorRay
        by_cases h0 : k = 0
        · simp [h0, hρ.1]
        · by_cases hk : k ≤ i
          · simp [h0, hk]
            obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            simp
          · simp only [h0, hk, dite_false, List.length_map, List.length_range]
            have := hij (k - i)
            rw [show i + (k - i) = k by omega] at this
            rw [this]
      rw [this]; exact hρ
  · rintro ⟨π, q, h1, h2⟩
    refine ⟨connectorRay x π g q, h2, π.length + 1, q + 1, fun k => ?_⟩
    unfold connectorRay
    have e1 : ¬ (π.length + 1 + k = 0) := by omega
    have e2 : ¬ (π.length + 1 + k ≤ π.length) := by omega
    simp only [e1, e2, dite_false]
    congr 1; omega

theorem fusionClass_append_connector (ω : Config) (v : ℤ × ℤ) (Q : List (ℤ × ℤ))
    (C : List Connector) (c : Connector) (h : ℕ → ℤ × ℤ) :
    h ∈ fusionClass ω v Q (C ++ [c]) ↔ h ∈ fusionClass ω v Q C ∧ ConnectorOK ω h c := by
  simp only [fusionClass, List.mem_append, List.mem_singleton, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun c' hc' => h2 c' (Or.inl hc')⟩, h2 c (Or.inr rfl)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun c' hc' => hc'.elim (h2 c') fun e => e ▸ h3⟩

/-- **The failure event is Borel**: the failure event `A` (without the `𝒪_J` condition)
is Borel for every `(v, Q, C, x)`. Proof: `{(ω, g, ρ)}` with `g` in the class, `ρ ∈ rays ω x` and equal tails after
shifts `(i, j)` is a Borel set with compact sections, so its projection is Borel; combine with the Borel
nonemptiness test. (This is a Borel-set-with-compact-sections projection, not a mere
countable operation.) The `𝒪_J` condition `∀ g ∈ cyl, EndsCCW …` is not a countable operation and is only
treated through outer measure in the statement that the failure event is null. -/
theorem measurableSet_fusionFailure_proof (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) (x : ℤ × ℤ) :
    MeasurableSet {ω : Config | FusionFailure ω v Q C x} := by
  have : {ω : Config | FusionFailure ω v Q C x} =
      {ω : Config | (fusionClass ω v Q C).Nonempty} ∩
        (⋃ (π : List (ℤ × ℤ)) (q : ℕ),
          {ω : Config | (fusionClass ω v Q (C ++ [(x, π, q)])).Nonempty})ᶜ := by
    ext ω
    simp only [FusionFailure, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists]
    refine and_congr Iff.rfl ?_
    constructor
    · intro H π q ⟨g, hg⟩
      rw [fusionClass_append_connector] at hg
      exact H g hg.1 _ ((fusionFail_exists_ray_coalesce_iff ω x g).2 ⟨π, q, hg.2⟩).choose_spec.1
        ((fusionFail_exists_ray_coalesce_iff ω x g).2 ⟨π, q, hg.2⟩).choose_spec.2
    · intro H g hg ρ hρ hco
      obtain ⟨π, q, hok⟩ := (fusionFail_exists_ray_coalesce_iff ω x g).1 ⟨ρ, hρ, hco⟩
      exact H π q ⟨g, (fusionClass_append_connector ω v Q C _ g).2 ⟨hg, hok⟩⟩
  rw [this]
  exact (measurableSet_fusionClass_nonempty_proof v Q C).inter
    (MeasurableSet.iUnion fun π => MeasurableSet.iUnion fun q =>
      measurableSet_fusionClass_nonempty_proof v Q _).compl

end AhlbergHoffman.A2.PartD
