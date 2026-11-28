/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core

/-!
# A measurable lexicographically least path in a closed family

For a family `S ω` of paths `ℕ → ℤ × ℤ` that is closed under prefix limits and whose prefix-extendability
events are measurable, the lexicographically least element is a measurable selection.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartD



variable {Ω : Type*}

/-- Some member of `S ω` agrees with `s` below `n`. -/
def lexExt (S : Ω → Set (ℕ → ℤ × ℤ)) (ω : Ω) (s : ℕ → ℤ × ℤ) (n : ℕ) : Prop :=
  ∃ h ∈ S ω, ∀ i < n, h i = s i

theorem lexExt_measurable_comp [MeasurableSpace Ω] (S : Ω → Set (ℕ → ℤ × ℤ))
    (hmeas : ∀ s n, MeasurableSet {ω | lexExt S ω s n}) (t : Ω → ℕ → ℤ × ℤ)
    (ht : Measurable t) (n : ℕ) : MeasurableSet {ω | lexExt S ω (t ω) n} := by
  classical
  let ex : (Fin n → ℤ × ℤ) → ℕ → ℤ × ℤ := fun q i => if h : i < n then q ⟨i, h⟩ else 0
  have heq : {ω | lexExt S ω (t ω) n} =
      ⋃ q : Fin n → ℤ × ℤ, (⋂ i : Fin n, {ω | t ω i = q i}) ∩ {ω | lexExt S ω (ex q) n} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter]
    constructor
    · intro h
      refine ⟨fun i => t ω i, fun i => rfl, ?_⟩
      obtain ⟨g, hg, hgt⟩ := h
      exact ⟨g, hg, fun i hi => by simp [ex, hi, hgt i hi]⟩
    · rintro ⟨q, hq, g, hg, hgq⟩
      refine ⟨g, hg, fun i hi => ?_⟩
      have := hgq i hi
      simp only [ex, hi, dite_true] at this
      rw [this, hq ⟨i, hi⟩]
  rw [heq]
  refine MeasurableSet.iUnion fun q => (MeasurableSet.iInter fun i => ?_).inter (hmeas _ _)
  exact ((measurable_pi_apply (i : ℕ)).comp ht) (measurableSet_singleton _)

/-- The first `a` (in the code order) for which the extended prefix is extendable, else `0`. -/
noncomputable def lexPick (S : Ω → Set (ℕ → ℤ × ℤ)) (k : ℕ) (t : ℕ → ℤ × ℤ) (ω : Ω) : ℤ × ℤ := by
  classical
  exact if hex : ∃ n, ∃ a : ℤ × ℤ, Encodable.encode a = n ∧ lexExt S ω (Function.update t k a) (k + 1) then
    Classical.choose (Nat.find_spec hex) else 0

theorem lexPick_spec (S : Ω → Set (ℕ → ℤ × ℤ)) (k : ℕ) (t : ℕ → ℤ × ℤ) (ω : Ω)
    (h : ∃ a, lexExt S ω (Function.update t k a) (k + 1)) :
    lexExt S ω (Function.update t k (lexPick S k t ω)) (k + 1) ∧
      ∀ y, lexExt S ω (Function.update t k y) (k + 1) →
        Encodable.encode (lexPick S k t ω) ≤ Encodable.encode y := by
  classical
  have hex : ∃ n, ∃ a : ℤ × ℤ, Encodable.encode a = n ∧
      lexExt S ω (Function.update t k a) (k + 1) := by
    obtain ⟨a, ha⟩ := h
    exact ⟨_, a, rfl, ha⟩
  have hp : lexPick S k t ω = Classical.choose (Nat.find_spec hex) := by
    unfold lexPick; simp only [hex, ↓reduceDIte]
  obtain ⟨he, hext⟩ := Classical.choose_spec (Nat.find_spec hex)
  rw [← hp] at he hext
  refine ⟨hext, fun y hy => ?_⟩
  rw [he]
  exact Nat.find_min' hex ⟨y, rfl, hy⟩

theorem lexPick_of_not (S : Ω → Set (ℕ → ℤ × ℤ)) (k : ℕ) (t : ℕ → ℤ × ℤ) (ω : Ω)
    (h : ¬ ∃ a, lexExt S ω (Function.update t k a) (k + 1)) : lexPick S k t ω = 0 := by
  classical
  unfold lexPick
  have : ¬ ∃ n, ∃ a : ℤ × ℤ, Encodable.encode a = n ∧
      lexExt S ω (Function.update t k a) (k + 1) := by
    rintro ⟨n, a, -, ha⟩
    exact h ⟨a, ha⟩
  simp only [this, ↓reduceDIte]

/-- The stages of the greedy construction. -/
noncomputable def lexStage (S : Ω → Set (ℕ → ℤ × ℤ)) : ℕ → Ω → ℕ → ℤ × ℤ
  | 0, _ => fun _ => 0
  | k + 1, ω => Function.update (lexStage S k ω) k (lexPick S k (lexStage S k ω) ω)

/-- The greedy selection. -/
noncomputable def lexSel (S : Ω → Set (ℕ → ℤ × ℤ)) (ω : Ω) (k : ℕ) : ℤ × ℤ :=
  lexPick S k (lexStage S k ω) ω

theorem lexStage_apply_lt (S : Ω → Set (ℕ → ℤ × ℤ)) (ω : Ω) :
    ∀ k i, i < k → lexStage S k ω i = lexSel S ω i := by
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    simp only [lexStage]
    by_cases hik : i = k
    · subst hik; simp [lexSel]
    · rw [Function.update_of_ne hik]; exact ih i (by omega)

theorem measurable_update_fun [MeasurableSpace Ω] {f : Ω → ℕ → ℤ × ℤ} (hf : Measurable f) {a : Ω → ℤ × ℤ}
    (ha : Measurable a) (k : ℕ) : Measurable fun ω => Function.update (f ω) k (a ω) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases hik : i = k
  · subst hik; simpa using ha
  · simp only [Function.update_of_ne hik]
    exact (measurable_pi_apply i).comp hf

theorem lexSel_measurable_of_stage [MeasurableSpace Ω] (S : Ω → Set (ℕ → ℤ × ℤ))
    (hmeas : ∀ s n, MeasurableSet {ω | lexExt S ω s n}) (k : ℕ)
    (hst : Measurable (lexStage S k)) : Measurable fun ω => lexSel S ω k := by
  classical
  have hE : ∀ y : ℤ × ℤ, MeasurableSet
      {ω | lexExt S ω (Function.update (lexStage S k ω) k y) (k + 1)} := fun y =>
    lexExt_measurable_comp S hmeas _ (measurable_update_fun hst measurable_const k) _
  refine measurable_to_countable' fun x => ?_
  have heq : (fun ω => lexSel S ω k) ⁻¹' {x} =
      ({ω | lexExt S ω (Function.update (lexStage S k ω) k x) (k + 1)} ∩
        ⋂ y : ℤ × ℤ, ⋂ (_ : Encodable.encode y < Encodable.encode x),
          {ω | lexExt S ω (Function.update (lexStage S k ω) k y) (k + 1)}ᶜ) ∪
      ((⋂ y : ℤ × ℤ, {ω | lexExt S ω (Function.update (lexStage S k ω) k y) (k + 1)}ᶜ) ∩
        {_ω | x = 0}) := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_iInter,
      mem_compl_iff, mem_ofPred_eq, lexSel]
    constructor
    · intro hx
      by_cases hex : ∃ a, lexExt S ω (Function.update (lexStage S k ω) k a) (k + 1)
      · obtain ⟨h1, h2⟩ := lexPick_spec S k _ ω hex
        left
        rw [hx] at h1 h2
        exact ⟨h1, fun y hy hy' => absurd (h2 y hy') (by omega)⟩
      · right
        push Not at hex
        exact ⟨hex, (hx.symm.trans (lexPick_of_not S k _ ω (by push Not; exact hex)))⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have hex : ∃ a, lexExt S ω (Function.update (lexStage S k ω) k a) (k + 1) := ⟨x, h1⟩
        obtain ⟨p1, p2⟩ := lexPick_spec S k _ ω hex
        have : Encodable.encode x ≤ Encodable.encode (lexPick S k (lexStage S k ω) ω) := by
          by_contra hlt
          exact h2 _ (by omega) p1
        exact Encodable.encode_injective (le_antisymm (p2 x h1) this)
      · rw [lexPick_of_not S k _ ω (by push Not; exact h1)]
        exact h2.symm
  rw [heq]
  refine MeasurableSet.union ((hE x).inter (MeasurableSet.iInter fun y =>
    MeasurableSet.iInter fun _ => (hE y).compl)) ?_
  refine (MeasurableSet.iInter fun y => (hE y).compl).inter ?_
  exact MeasurableSet.const _

theorem lexStage_measurable [MeasurableSpace Ω] (S : Ω → Set (ℕ → ℤ × ℤ))
    (hmeas : ∀ s n, MeasurableSet {ω | lexExt S ω s n}) :
    ∀ k, Measurable (lexStage S k) := by
  intro k
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact measurable_update_fun ih (lexSel_measurable_of_stage S hmeas k ih) k

theorem lexSel_measurable [MeasurableSpace Ω] (S : Ω → Set (ℕ → ℤ × ℤ))
    (hmeas : ∀ s n, MeasurableSet {ω | lexExt S ω s n}) (k : ℕ) :
    Measurable fun ω => lexSel S ω k :=
  lexSel_measurable_of_stage S hmeas k (lexStage_measurable S hmeas k)

theorem lexStage_ext (S : Ω → Set (ℕ → ℤ × ℤ)) (ω : Ω) (hne : (S ω).Nonempty) :
    ∀ k, lexExt S ω (lexStage S k ω) k := by
  intro k
  induction k with
  | zero => obtain ⟨h, hh⟩ := hne; exact ⟨h, hh, fun i hi => by omega⟩
  | succ k ih =>
    obtain ⟨h, hh, hagree⟩ := ih
    have hex : ∃ a, lexExt S ω (Function.update (lexStage S k ω) k a) (k + 1) := by
      refine ⟨h k, h, hh, fun i hi => ?_⟩
      by_cases hik : i = k
      · subst hik; simp
      · rw [Function.update_of_ne hik]; exact hagree i (by omega)
    exact (lexPick_spec S k _ ω hex).1

theorem exists_lexSel [MeasurableSpace Ω] (S : Ω → Set (ℕ → ℤ × ℤ))
    (hmeas : ∀ s n, MeasurableSet {ω | lexExt S ω s n})
    (hclosed : ∀ ω g, (∀ n, ∃ h ∈ S ω, ∀ i < n, h i = g i) → g ∈ S ω) :
    ∃ sel : Ω → ℕ → ℤ × ℤ, (∀ k, Measurable fun ω => sel ω k) ∧
      ∀ ω, (S ω).Nonempty → sel ω ∈ S ω ∧ ∀ g ∈ S ω, LexLE (sel ω) g := by
  classical
  refine ⟨lexSel S, lexSel_measurable S hmeas, fun ω hne => ⟨?_, fun g hg => ?_⟩⟩
  · refine hclosed ω _ fun n => ?_
    obtain ⟨h, hh, hagree⟩ := lexStage_ext S ω hne n
    exact ⟨h, hh, fun i hi => by rw [hagree i hi, lexStage_apply_lt S ω n i hi]⟩
  · by_cases heq : lexSel S ω = g
    · exact Or.inl heq
    · right
      have hex : ∃ k, lexSel S ω k ≠ g k := by
        by_contra hc; push Not at hc; exact heq (funext hc)
      let k := Nat.find hex
      have hk : lexSel S ω k ≠ g k := Nat.find_spec hex
      have hlt : ∀ i < k, lexSel S ω i = g i := fun i hi => by
        have := Nat.find_min hex hi; push Not at this; exact this
      have hext : ∃ a, lexExt S ω (Function.update (lexStage S k ω) k a) (k + 1) := by
        refine ⟨g k, g, hg, fun i hi => ?_⟩
        by_cases hik : i = k
        · subst hik; simp
        · rw [Function.update_of_ne hik, lexStage_apply_lt S ω k i (by omega), hlt i (by omega)]
      have hle := (lexPick_spec S k _ ω hext).2 (g k)
        ⟨g, hg, fun i hi => by
          by_cases hik : i = k
          · subst hik; simp
          · rw [Function.update_of_ne hik, lexStage_apply_lt S ω k i (by omega),
              hlt i (by omega)]⟩
      refine ⟨k, hlt, ?_⟩
      have hne' : Encodable.encode (lexSel S ω k) ≠ Encodable.encode (g k) :=
        fun h => hk (Encodable.encode_injective h)
      exact lt_of_le_of_ne hle hne'

end AhlbergHoffman.A2.PartD
