/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.FusionAllRootAux
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Auxiliary facts for the Borel selection of the all-root family

The stabilization of an increasing sequence of lexicographically least elements, the measurable
limit of eventually constant measurable sequences, the measurable first-code choice of a connector.
-/

@[expose] public section

open AhlbergHoffman MeasureTheory Set

namespace AhlbergHoffman.A2.PartD



/-- Lexicographically nondecreasing sequences of paths with bounded codes stabilize coordinatewise. -/
theorem fusAll_stabilize (s : ℕ → ℕ → ℤ × ℤ) (hmono : ∀ k, LexLE (s k) (s (k + 1)))
    (hB : ∀ j, ∃ B, ∀ k, Encodable.encode (s k j) ≤ B) :
    ∀ j, ∃ N, ∀ k ≥ N, ∀ i < j, s k i = s N i := by
  intro j
  induction j with
  | zero => exact ⟨0, fun k _ i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ j ih =>
    obtain ⟨N, hN⟩ := ih
    have hstep : ∀ k ≥ N, Encodable.encode (s k j) ≤ Encodable.encode (s (k + 1) j) := by
      intro k hk
      rcases hmono k with h | ⟨m, hm, hlt⟩
      · rw [h]
      · rcases lt_trichotomy m j with hmj | rfl | hmj
        · exfalso
          have h1 := hN k hk m hmj
          have h2 := hN (k + 1) (by omega) m hmj
          rw [h1, ← h2] at hlt
          exact lt_irrefl _ hlt
        · exact hlt.le
        · rw [hm j hmj]
    obtain ⟨B, hB'⟩ := hB j
    let a : ℕ → ℕ := fun t => Encodable.encode (s (N + t) j)
    have ha : Monotone a := monotone_nat_of_le_succ fun t => by
      have := hstep (N + t) (by omega)
      simpa only [a, ← add_assoc] using this
    have hbdd : BddAbove (Set.range a) := ⟨B, by rintro _ ⟨t, rfl⟩; exact hB' _⟩
    obtain ⟨K, hK⟩ := Nat.sSup_mem (Set.range_nonempty a) hbdd
    have hconst : ∀ t ≥ K, a t = a K := fun t ht =>
      le_antisymm (hK ▸ le_csSup hbdd ⟨t, rfl⟩) (ha ht)
    refine ⟨N + K, fun k hk i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [hN k (by omega) i hi, hN (N + K) (by omega) i hi]
    · have h1 : a (k - N) = a K := hconst _ (by omega)
      have h2 : a K = Encodable.encode (s (N + K) i) := rfl
      have h3 : a (k - N) = Encodable.encode (s k i) := by
        simp only [a, Nat.add_sub_cancel' (by omega : N ≤ k)]
      exact Encodable.encode_injective (h3.symm.trans (h1.trans h2))

/-- A measurable sequence that is eventually constant at every point has a measurable limit. -/
theorem fusAll_measurable_limit {α : Type*} [MeasurableSpace α] (S : α → ℕ → ℤ × ℤ)
    (hS : ∀ k, Measurable fun ω => S ω k) :
    ∃ L : α → ℤ × ℤ, Measurable L ∧ ∀ ω N, (∀ k ≥ N, S ω k = S ω N) → L ω = S ω N := by
  classical
  let stab : ℕ → α → Prop := fun N ω => ∀ k ≥ N, S ω k = S ω N
  let q : ℕ → α → Prop := fun N ω => stab N ω ∨ (N = 0 ∧ ∀ M, ¬ stab M ω)
  have hex : ∀ ω, ∃ N, q N ω := by
    intro ω
    by_cases h : ∃ M, stab M ω
    · obtain ⟨M, hM⟩ := h
      exact ⟨M, Or.inl hM⟩
    · exact ⟨0, Or.inr ⟨rfl, fun M hM => h ⟨M, hM⟩⟩⟩
  have hstab : ∀ N, MeasurableSet {ω | stab N ω} := by
    intro N
    have : {ω | stab N ω} = ⋂ k, ⋂ (_ : N ≤ k), {ω | S ω k = S ω N} := by
      ext ω; simp [stab]
    rw [this]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (hS k) (hS N)
  have hq : ∀ N, MeasurableSet {ω | q N ω} := by
    intro N
    have : {ω | q N ω} = {ω | stab N ω} ∪ ({ω | N = 0} ∩ ⋂ M, {ω | stab M ω}ᶜ) := by
      ext ω; simp [q]
    rw [this]
    exact (hstab N).union ((MeasurableSet.const _).inter (MeasurableSet.iInter fun M => (hstab M).compl))
  refine ⟨fun ω => S ω (Nat.find (hex ω)), Measurable.find hS hq hex, fun ω N hN => ?_⟩
  have hF : stab (Nat.find (hex ω)) ω := by
    rcases Nat.find_spec (hex ω) with h | ⟨_, h⟩
    · exact h
    · exact absurd hN (h N)
  show S ω (Nat.find (hex ω)) = S ω N
  rw [← hF (max _ N) (le_max_left _ _), ← hN (max _ N) (le_max_right _ _)]

end AhlbergHoffman.A2.PartD
