/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.FusionOutputExt

/-!
# The Borel output rule of capped connector fusion

The first connector code for `x` with nonempty class is a Borel choice
(each class has a Borel nonemptiness event), and the lexicographically least ray of the selected class
is a Borel selection (the class is closed under prefix limits with Borel prefix events).
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartD

/-- First connector code (in the encoding order) satisfying `P`, or the default code. -/
private noncomputable def fusionOutCode (P : Config → Connector → Prop) (ω : Config) : Connector := by
  classical
  exact if hex : ∃ n, ∃ c : Connector, Encodable.encode c = n ∧ P ω c then
    Classical.choose (Nat.find_spec hex) else (0, [], 0)

private theorem fusionOutCode_spec (P : Config → Connector → Prop) (ω : Config)
    (h : ∃ c, P ω c) :
    P ω (fusionOutCode P ω) ∧ ∀ y, P ω y → Encodable.encode (fusionOutCode P ω) ≤ Encodable.encode y := by
  classical
  have hex : ∃ n, ∃ c : Connector, Encodable.encode c = n ∧ P ω c := by
    obtain ⟨a, ha⟩ := h
    exact ⟨_, a, rfl, ha⟩
  have hp : fusionOutCode P ω = Classical.choose (Nat.find_spec hex) := by
    unfold fusionOutCode; simp only [hex, ↓reduceDIte]
  obtain ⟨he, hext⟩ := Classical.choose_spec (Nat.find_spec hex)
  rw [← hp] at he hext
  refine ⟨hext, fun y hy => ?_⟩
  rw [he]
  exact Nat.find_min' hex ⟨y, rfl, hy⟩

private theorem fusionOutCode_of_not (P : Config → Connector → Prop) (ω : Config)
    (h : ¬ ∃ c, P ω c) : fusionOutCode P ω = (0, [], 0) := by
  classical
  unfold fusionOutCode
  have : ¬ ∃ n, ∃ c : Connector, Encodable.encode c = n ∧ P ω c := by
    rintro ⟨n, a, -, ha⟩
    exact h ⟨a, ha⟩
  simp only [this, ↓reduceDIte]

private theorem fusionOutCode_measurable (P : Config → Connector → Prop)
    (hP : ∀ c, MeasurableSet {ω | P ω c}) (c : Connector) :
    MeasurableSet {ω | fusionOutCode P ω = c} := by
  have heq : {ω | fusionOutCode P ω = c} =
      ({ω | P ω c} ∩ ⋂ y : Connector, ⋂ (_ : Encodable.encode y < Encodable.encode c),
          {ω | P ω y}ᶜ) ∪
      ((⋂ y : Connector, {ω | P ω y}ᶜ) ∩ {_ω | c = (0, [], 0)}) := by
    ext ω
    simp only [mem_union, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq]
    constructor
    · intro hx
      by_cases hex : ∃ a, P ω a
      · obtain ⟨h1, h2⟩ := fusionOutCode_spec P ω hex
        left
        rw [hx] at h1 h2
        exact ⟨h1, fun y hy hy' => absurd (h2 y hy') (by omega)⟩
      · right
        push Not at hex
        exact ⟨hex, hx.symm.trans (fusionOutCode_of_not P ω (by push Not; exact hex))⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · obtain ⟨p1, p2⟩ := fusionOutCode_spec P ω ⟨c, h1⟩
        have : Encodable.encode c ≤ Encodable.encode (fusionOutCode P ω) := by
          by_contra hlt
          exact h2 _ (by omega) p1
        exact Encodable.encode_injective (le_antisymm (p2 c h1) this)
      · rw [fusionOutCode_of_not P ω (by push Not; exact h1)]
        exact h2.symm
  rw [heq]
  refine MeasurableSet.union ((hP c).inter (MeasurableSet.iInter fun y =>
    MeasurableSet.iInter fun _ => (hP y).compl)) ?_
  exact (MeasurableSet.iInter fun y => (hP y).compl).inter (MeasurableSet.const _)

/-- **The output rule**: for fixed `(v, Q, C, x)` there is a Borel
rule choosing the first connector code `c` for `x` (in the enumeration `Encodable.encode`) whose class
`S(ω, v, Q, c :: C)` is nonempty, together with the lexicographically least ray `sel ω` of that class (whenever such
a code exists). Proof: the Borel nonemptiness test for each of the countably many codes and the Borel selection
of the least member. -/
theorem exists_output_rule_proof (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) (x : ℤ × ℤ) :
    ∃ (code : Config → Connector) (sel : Config → ℕ → ℤ × ℤ),
      (∀ c, MeasurableSet {ω | code ω = c}) ∧ (∀ k, Measurable fun ω => sel ω k) ∧
      ∀ ω, (∃ c : Connector, c.1 = x ∧ (fusionClass ω v Q (c :: C)).Nonempty) →
        (code ω).1 = x ∧ sel ω ∈ fusionClass ω v Q (code ω :: C) ∧
        (∀ g ∈ fusionClass ω v Q (code ω :: C), LexLE (sel ω) g) ∧
        ∀ c : Connector, c.1 = x → Encodable.encode c < Encodable.encode (code ω) →
          fusionClass ω v Q (c :: C) = ∅ := by
  let P : Config → Connector → Prop := fun ω c => c.1 = x ∧ (fusionClass ω v Q (c :: C)).Nonempty
  have hne : ∀ c, {ω : Config | (fusionClass ω v Q (c :: C)).Nonempty} =
      {ω | lexExt (fun ω => fusionClass ω v Q (c :: C)) ω (fun _ => 0) 0} := by
    intro c; ext ω
    simp only [mem_ofPred_eq, lexExt]
    exact ⟨fun ⟨h, hh⟩ => ⟨h, hh, fun i hi => by omega⟩, fun ⟨h, hh, _⟩ => ⟨h, hh⟩⟩
  have hP : ∀ c, MeasurableSet {ω | P ω c} := by
    intro c
    by_cases hc : c.1 = x
    · have : {ω | P ω c} = {ω : Config | (fusionClass ω v Q (c :: C)).Nonempty} := by
        ext ω; simp [P, hc]
      rw [this, hne c]
      exact measurableSet_lexExt_fusionClass v Q (c :: C) _ 0
    · have : {ω | P ω c} = ∅ := by ext ω; simp [P, hc]
      rw [this]; exact MeasurableSet.empty
  let code := fusionOutCode P
  have hcode : ∀ c, MeasurableSet {ω | code ω = c} := fusionOutCode_measurable P hP
  let S : Config → Set (ℕ → ℤ × ℤ) := fun ω => fusionClass ω v Q (code ω :: C)
  have hmeas : ∀ s n, MeasurableSet {ω | lexExt S ω s n} := by
    intro s n
    have : {ω | lexExt S ω s n} = ⋃ c : Connector,
        {ω | code ω = c} ∩ {ω | lexExt (fun ω => fusionClass ω v Q (c :: C)) ω s n} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      constructor
      · intro h; exact ⟨code ω, rfl, h⟩
      · rintro ⟨c, hc, h⟩; rw [← hc] at h; exact h
    rw [this]
    exact MeasurableSet.iUnion fun c =>
      (hcode c).inter (measurableSet_lexExt_fusionClass v Q (c :: C) s n)
  have hclosed : ∀ ω g, (∀ n, ∃ h ∈ S ω, ∀ i < n, h i = g i) → g ∈ S ω :=
    fun ω g hg => fusionClass_closed v Q (code ω :: C) ω g hg
  obtain ⟨sel, hsel, hsel2⟩ := exists_lexSel S hmeas hclosed
  refine ⟨code, sel, hcode, hsel, fun ω hω => ?_⟩
  obtain ⟨c, hc1, hc2⟩ := hω
  obtain ⟨h1, h2⟩ := fusionOutCode_spec P ω ⟨c, hc1, hc2⟩
  obtain ⟨hs1, hs2⟩ := hsel2 ω h1.2
  refine ⟨h1.1, hs1, hs2, fun c' hc' hlt => ?_⟩
  by_contra hne'
  have hle := h2 c' ⟨hc', Set.nonempty_iff_ne_empty.2 hne'⟩
  exact absurd hlt (by change ¬ Encodable.encode c' < Encodable.encode (fusionOutCode P ω); omega)

end AhlbergHoffman.A2.PartD
