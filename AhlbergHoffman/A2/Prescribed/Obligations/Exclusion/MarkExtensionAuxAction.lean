/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.MarkExtensionAux
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Wedge
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Shape.Basic

/-!
# Helper lemmas for `exists_markExtension_of_endCollection`: the action on marks

Part III, Section 4.1. Translating a configuration by `z` carries the ends of `ω`
bijectively onto the ends of `θ_z ω`; `markExtMatch` records that the `j`-th end of `ω` translates to the
`j'`-th end of `ω'`, and `markExtSigma E z` is the resulting permutation of the marks over the strictly
invariant good event `E` (the identity elsewhere).
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.Prescribed

variable {H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ}

/-- A configuration at which the collection is metric, represented, has at most `m` distinct ends and
is translated onto members of every translate. -/
def markExtGood (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (m : ℕ) (ω : Config) : Prop :=
  IsMetricConfig ω ∧ (∀ i, IsRepresentedEnd ω (H i ω)) ∧
    (∀ s : Finset ℕ, (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Coalesce (H i ω 0) (H j ω 0)) → s.card ≤ m) ∧
    ∀ (z : ℤ × ℤ) (i : ℕ), ∃ j : ℕ, ∀ x k, H j (latticeShift z ω) x k = H i ω (x + z) k - z

/-- The `j`-th end of `ω` translated by `z` is the `j'`-th end of `ω'`. -/
def markExtMatch (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (z : ℤ × ℤ) (ω ω' : Config) (j j' : ℕ) : Prop :=
  markExtReal H ω j ∧ markExtReal H ω' j' ∧
    ∀ x k, H (markExtSel H ω' j') ω' x k = H (markExtSel H ω j) ω (x + z) k - z

open Classical in
/-- The permutation of the marks induced by translating by `z`, over the event `E`. -/
noncomputable def markExtSigma {m : ℕ} (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (E : Set Config)
    (z : ℤ × ℤ) (w : Config × Fin m) : Fin m :=
  if h : w.1 ∈ E ∧ ∃ j' : Fin m, markExtMatch H z w.1 (latticeShift z w.1) w.2 j'
  then h.2.choose else w.2

theorem markExtGood_eq_of_coalesce {m : ℕ} {ω : Config} (hω : markExtGood H m ω) {a b : ℕ}
    (hc : Coalesce (H a ω 0) (H b ω 0)) : H a ω = H b ω := by
  funext x
  exact eq_of_coalesce_of_mem_rays hω.1 ((hω.2.1 a).1 x) ((hω.2.1 b).1 x)
    (markExt_coalesce_trans (markExt_coalesce_trans ((hω.2.1 a).2 x 0) hc) ((hω.2.1 b).2 0 x))

theorem markExtMatch_unique {z : ℤ × ℤ} {ω ω' : Config} {j j₁ j₂ : ℕ}
    (h₁ : markExtMatch H z ω ω' j j₁) (h₂ : markExtMatch H z ω ω' j j₂) : j₁ = j₂ :=
  markExt_eq_of_ray_eq h₁.2.1 h₂.2.1 fun k => (h₁.2.2 0 k).trans (h₂.2.2 0 k).symm

theorem markExtMatch_inj {z : ℤ × ℤ} {ω ω' : Config} {j₁ j₂ j' : ℕ}
    (h₁ : markExtMatch H z ω ω' j₁ j') (h₂ : markExtMatch H z ω ω' j₂ j') : j₁ = j₂ := by
  refine markExt_eq_of_ray_eq h₁.1 h₂.1 fun k => ?_
  have e1 := h₁.2.2 (-z) k
  have e2 := h₂.2.2 (-z) k
  rw [neg_add_cancel] at e1 e2
  have := e1.symm.trans e2
  exact sub_left_injective this

theorem markExtMatch_comp {z w : ℤ × ℤ} {ω₀ ω₁ ω₂ : Config} {j₀ j₁ j₂ : ℕ}
    (h₁ : markExtMatch H w ω₀ ω₁ j₀ j₁) (h₂ : markExtMatch H z ω₁ ω₂ j₁ j₂) :
    markExtMatch H (z + w) ω₀ ω₂ j₀ j₂ := by
  refine ⟨h₁.1, h₂.2.1, fun x k => ?_⟩
  rw [h₂.2.2 x k, h₁.2.2 (x + z) k]
  have e : x + z + w = x + (z + w) := add_assoc _ _ _
  rw [e, sub_sub, add_comm w z]

theorem markExtMatch_exists {m : ℕ} {z : ℤ × ℤ} {ω ω' : Config} (hω : markExtGood H m ω)
    (hω' : markExtGood H m ω') (hz : ω' = latticeShift z ω) {j : ℕ} (hj : markExtReal H ω j) :
    ∃ j', markExtMatch H z ω ω' j j' := by
  subst hz
  obtain ⟨i', hi'⟩ := hω.2.2.2 z (markExtSel H ω j)
  obtain ⟨f, hf, hcf⟩ := markExt_exists_first_coalesce (H := H) (latticeShift z ω) i'
  have hsel : markExtSel H (latticeShift z ω) (markExtRank H (latticeShift z ω) f) = f :=
    markExtSel_eq_of_first hf rfl
  refine ⟨markExtRank H (latticeShift z ω) f, hj, ⟨f, hf, rfl⟩, fun x k => ?_⟩
  rw [hsel, markExtGood_eq_of_coalesce hω' hcf, hi' x k]

variable {m : ℕ} {E : Set Config}

theorem markExt_mem_shift (hinv : ∀ z : ℤ × ℤ, latticeShift z ⁻¹' E = E) {ω : Config} (hω : ω ∈ E)
    (z : ℤ × ℤ) : latticeShift z ω ∈ E :=
  (Set.ext_iff.1 (hinv z) ω).2 hω

theorem markExt_mem_of_shift (hinv : ∀ z : ℤ × ℤ, latticeShift z ⁻¹' E = E) {ω : Config}
    {z : ℤ × ℤ} (hω : latticeShift z ω ∈ E) : ω ∈ E :=
  (Set.ext_iff.1 (hinv z) ω).1 hω

theorem markExtSigma_eq_of_match {w : Config × Fin m} {z : ℤ × ℤ} {j' : Fin m}
    (hw : w.1 ∈ E) (hmatch : markExtMatch H z w.1 (latticeShift z w.1) w.2 j') :
    markExtSigma H E z w = j' := by
  classical
  have hc : w.1 ∈ E ∧ ∃ j'' : Fin m, markExtMatch H z w.1 (latticeShift z w.1) w.2 j'' :=
    ⟨hw, j', hmatch⟩
  unfold markExtSigma
  rw [dite_eq_left hc]
  exact Fin.ext (markExtMatch_unique hc.2.choose_spec hmatch)


theorem markExtSigma_of_not {w : Config × Fin m} {z : ℤ × ℤ}
    (hc : ¬ (w.1 ∈ E ∧ ∃ j' : Fin m, markExtMatch H z w.1 (latticeShift z w.1) w.2 j')) :
    markExtSigma H E z w = w.2 := by
  classical
  unfold markExtSigma
  rw [dite_eq_right hc]


theorem markExtSigma_of_not_mem {w : Config × Fin m} (z : ℤ × ℤ) (hw : w.1 ∉ E) :
    markExtSigma H E z w = w.2 :=
  markExtSigma_of_not fun hc => hw hc.1


section Invariant

variable (hgood : ∀ ω ∈ E, markExtGood H m ω)
  (hinv : ∀ z : ℤ × ℤ, latticeShift z ⁻¹' E = E)
include hgood hinv

theorem markExtN_shift_le {ω : Config} (hω : ω ∈ E) (z : ℤ × ℤ) :
    markExtN H ω ≤ markExtN H (latticeShift z ω) := by
  classical
  have hω' := markExt_mem_shift hinv hω z
  have hm := (hgood ω hω).2.2.1
  have hm' := (hgood _ hω').2.2.1
  let f : ℕ → ℕ := fun j =>
    if h : ∃ j', markExtMatch H z ω (latticeShift z ω) j j' then h.choose else 0
  have hf : ∀ j ∈ Finset.range (markExtN H ω),
      markExtMatch H z ω (latticeShift z ω) j (f j) := by
    intro j hj
    have hreal : markExtReal H ω j := (markExtReal_iff_lt_N hm j).2 (Finset.mem_range.1 hj)
    have hex := markExtMatch_exists (hgood ω hω) (hgood _ hω') rfl hreal
    simp only [f, dite_eq_left hex]
    exact hex.choose_spec
  have := Finset.card_le_card_of_injOn f (t := Finset.range (markExtN H (latticeShift z ω)))
    (fun j hj => Finset.mem_range.2
      ((markExtReal_iff_lt_N hm' _).1 (hf j hj).2.1))
    (fun j₁ hj₁ j₂ hj₂ h => markExtMatch_inj (hf j₁ hj₁) (h ▸ hf j₂ hj₂))
  simpa using this

theorem markExtN_shift {ω : Config} (hω : ω ∈ E) (z : ℤ × ℤ) :
    markExtN H (latticeShift z ω) = markExtN H ω := by
  refine le_antisymm ?_ (markExtN_shift_le hgood hinv hω z)
  have h := markExtN_shift_le hgood hinv (markExt_mem_shift hinv hω z) (-z)
  rwa [latticeShift_latticeShift, add_neg_cancel, latticeShift_zero] at h

omit hinv in
theorem markExtSigma_of_ge {ω : Config} (z : ℤ × ℤ) {j : Fin m} (hj : markExtN H ω ≤ j) :
    markExtSigma H E z (ω, j) = j := by
  refine markExtSigma_of_not fun hc => ?_
  obtain ⟨hω, j', hmatch⟩ := hc
  have hm := (hgood ω hω).2.2.1
  exact absurd ((markExtReal_iff_lt_N hm j).1 hmatch.1) (not_lt.2 hj)

theorem markExtSigma_match {ω : Config} (hω : ω ∈ E) (z : ℤ × ℤ) {j : Fin m}
    (hj : (j : ℕ) < markExtN H ω) :
    markExtMatch H z ω (latticeShift z ω) j (markExtSigma H E z (ω, j)) := by
  have hω' := markExt_mem_shift hinv hω z
  have hm := (hgood ω hω).2.2.1
  have hm' := (hgood _ hω').2.2.1
  have hreal : markExtReal H ω j := (markExtReal_iff_lt_N hm j).2 hj
  obtain ⟨j', hj'⟩ := markExtMatch_exists (hgood ω hω) (hgood _ hω') rfl hreal
  have hlt : j' < m := lt_of_lt_of_le ((markExtReal_iff_lt_N hm' j').1 hj'.2.1) (markExtN_le hm')
  have := markExtSigma_eq_of_match (w := (ω, j)) (z := z) (j' := ⟨j', hlt⟩) hω hj'
  rw [this]
  exact hj'

theorem markExtSigma_lt {ω : Config} (hω : ω ∈ E) (z : ℤ × ℤ) {j : Fin m}
    (hj : (j : ℕ) < markExtN H ω) : (markExtSigma H E z (ω, j) : ℕ) < markExtN H ω := by
  have hω' := markExt_mem_shift hinv hω z
  have h := markExtSigma_match hgood hinv hω z hj
  rw [← markExtN_shift hgood hinv hω z]
  exact (markExtReal_iff_lt_N (hgood _ hω').2.2.1 _).1 h.2.1

theorem markExtSigma_lt_iff {ω : Config} (hω : ω ∈ E) (z : ℤ × ℤ) (j : Fin m) :
    (markExtSigma H E z (ω, j) : ℕ) < markExtN H (latticeShift z ω) ↔ (j : ℕ) < markExtN H ω := by
  rw [markExtN_shift hgood hinv hω z]
  by_cases hj : (j : ℕ) < markExtN H ω
  · exact ⟨fun _ => hj, fun _ => markExtSigma_lt hgood hinv hω z hj⟩
  · rw [markExtSigma_of_ge hgood z (not_lt.1 hj)]

theorem markExtSigma_injective {ω : Config} (hω : ω ∈ E) (z : ℤ × ℤ) :
    Function.Injective fun j : Fin m => markExtSigma H E z (ω, j) := by
  intro j₁ j₂ h
  simp only at h
  by_cases h₁ : (j₁ : ℕ) < markExtN H ω <;> by_cases h₂ : (j₂ : ℕ) < markExtN H ω
  · have e₁ := markExtSigma_match hgood hinv hω z h₁
    have e₂ := markExtSigma_match hgood hinv hω z h₂
    rw [h] at e₁
    exact Fin.ext (markExtMatch_inj e₁ e₂)
  · rw [markExtSigma_of_ge hgood z (not_lt.1 h₂)] at h
    have := markExtSigma_lt hgood hinv hω z h₁
    rw [h] at this
    exact absurd this h₂
  · rw [markExtSigma_of_ge hgood z (not_lt.1 h₁)] at h
    have := markExtSigma_lt hgood hinv hω z h₂
    rw [← h] at this
    exact absurd this h₁
  · rw [markExtSigma_of_ge hgood z (not_lt.1 h₁),
      markExtSigma_of_ge hgood z (not_lt.1 h₂)] at h
    exact h

omit hinv in
theorem markExtSigma_zero (w : Config × Fin m) : markExtSigma H E 0 w = w.2 := by
  obtain ⟨ω, j⟩ := w
  by_cases hω : ω ∈ E
  · by_cases hj : (j : ℕ) < markExtN H ω
    · have hreal : markExtReal H ω j :=
        (markExtReal_iff_lt_N (hgood ω hω).2.2.1 j).2 hj
      refine markExtSigma_eq_of_match (j' := j) hω ?_
      simp only
      rw [latticeShift_zero]
      exact ⟨hreal, hreal, fun x k => by simp⟩
    · exact markExtSigma_of_ge hgood 0 (not_lt.1 hj)
  · exact markExtSigma_of_not_mem 0 hω

theorem markExtSigma_add (z w : ℤ × ℤ) (ω : Config) (j : Fin m) :
    markExtSigma H E (z + w) (ω, j) =
      markExtSigma H E z (latticeShift w ω, markExtSigma H E w (ω, j)) := by
  by_cases hω : ω ∈ E
  · by_cases hj : (j : ℕ) < markExtN H ω
    · have hω₁ := markExt_mem_shift hinv hω w
      have h₁ := markExtSigma_match hgood hinv hω w hj
      have hj₁ := markExtSigma_lt hgood hinv hω w hj
      rw [← markExtN_shift hgood hinv hω w] at hj₁
      have h₂ := markExtSigma_match hgood hinv hω₁ z hj₁
      have h₃ := markExtMatch_comp h₁ h₂
      have hsh : latticeShift z (latticeShift w ω) = latticeShift (z + w) ω := by
        rw [latticeShift_latticeShift, add_comm]
      rw [hsh] at h₃
      exact markExtSigma_eq_of_match hω h₃
    · have hj' : markExtN H ω ≤ j := not_lt.1 hj
      rw [markExtSigma_of_ge hgood (z + w) hj', markExtSigma_of_ge hgood w hj']
      refine (markExtSigma_of_ge hgood z ?_).symm
      rwa [markExtN_shift hgood hinv hω w]
  · have hω₁ : latticeShift w ω ∉ E := fun h => hω (markExt_mem_of_shift hinv h)
    rw [markExtSigma_of_not_mem (z + w) (w := (ω, j)) hω,
      markExtSigma_of_not_mem w (w := (ω, j)) hω]
    exact (markExtSigma_of_not_mem z (w := (latticeShift w ω, j)) hω₁).symm

end Invariant

end AhlbergHoffman.A2.Prescribed
