/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.Obligations.RayBasics
public import AhlbergHoffman.A2.PartA.Obligations.Cardinality
public import AhlbergHoffman.A2.PartD.Infra.BinaryTree
public import AhlbergHoffman.A2.PartD.Infra.Condensation
public import AhlbergHoffman.A2.PartD.Core

/-!
# Admissible binary trees of ray prefixes; the cylinder kernel

The set of rays from the origin has the cardinality of the continuum iff there is an admissible binary
tree of ray prefixes, and an uncountable set of sequences contains an uncountable subset all of whose
cylinders are uncountable.
-/

@[expose] public section

open AhlbergHoffman Set

namespace AhlbergHoffman.A2.PartD

theorem exists_uncountable_cylinder_kernel_proof {X : Set (ℕ → ℤ × ℤ)} (hX : ¬ X.Countable) :
    ∃ Y ⊆ X, ¬ Y.Countable ∧ ∀ h ∈ Y, ∀ m : ℕ, ¬ {g | g ∈ Y ∧ AgreeUpTo g h m}.Countable := by
  let C : Set (ℕ → ℤ × ℤ) := {g | ∀ n : ℕ, ¬ {h ∈ X | ∀ i < n, h i = g i}.Countable}
  refine ⟨X ∩ C, inter_subset_left, ?_, ?_⟩
  · intro hc
    apply hX
    refine (hc.union (countable_diff_condensation X)).mono ?_
    intro x hx
    by_cases hxC : x ∈ C
    · exact Or.inl ⟨hx, hxC⟩
    · exact Or.inr ⟨hx, hxC⟩
  · rintro h ⟨hhX, hhC⟩ m hcount
    refine not_countable_condensation_cylinder X hhC (m + 1) (hcount.mono ?_)
    rintro g ⟨hgX, hgC, hgi⟩
    exact ⟨⟨hgX, hgC⟩, fun i hi => hgi i (by omega)⟩

private theorem adm_prefix_of_agree {α : Type*} {l₁ l₂ : List α} (h : ∀ j < l₁.length, l₁[j]? = l₂[j]?) : l₁ <+: l₂ := by
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem?
  intro j
  by_cases hj : j < l₁.length
  · rw [List.getElem?_take_of_lt hj]; exact h j hj
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

private theorem adm_agree_of_prefix {α : Type*} {l₁ l₂ : List α} (h : l₁ <+: l₂) :
    l₁.length ≤ l₂.length ∧ ∀ j < l₁.length, l₁[j]? = l₂[j]? := by
  refine ⟨h.length_le, fun j hj => ?_⟩
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left hj]

private theorem adm_prefix_or_of_agree {α : Type*} {l₁ l₂ : List α}
    (h : ∀ j < min l₁.length l₂.length, l₁[j]? = l₂[j]?) : l₁ <+: l₂ ∨ l₂ <+: l₁ := by
  rcases le_total l₁.length l₂.length with hl | hl
  · exact Or.inl (adm_prefix_of_agree fun j hj => h j (by omega))
  · exact Or.inr (adm_prefix_of_agree fun j hj => (h j (by omega)).symm)

/-- The list of vertices after the root, from a sequence-valued tree. -/
private def admList {α : Type*} (f : ℕ → α) (n : ℕ) : List α :=
  (List.range n).map fun i => f (i + 1)

private theorem admList_length {α : Type*} (f : ℕ → α) (n : ℕ) : (admList f n).length = n := by
  simp [admList]

private theorem admList_getElem? {α : Type*} (f : ℕ → α) (n j : ℕ) (hj : j < n) :
    (admList f n)[j]? = some (f (j + 1)) := by
  simp [admList, hj]

private theorem admList_getElem {α : Type*} (f : ℕ → α) (n j : ℕ) (hj : j < (admList f n).length) :
    (admList f n)[j] = f (j + 1) := by
  have := admList_length f n
  have h := admList_getElem? f n j (by omega)
  rw [List.getElem?_eq_getElem hj] at h
  exact Option.some.inj h

theorem card_rays_eq_continuum_iff_exists_admissibleTree_proof (ω : Config) :
    Cardinal.mk (rays ω 0) = Cardinal.continuum ↔
      ∃ T : List Bool → List (ℤ × ℤ), IsAdmissibleTree ω T := by
  have hclosed : IsClosed (rays ω 0) := (AhlbergHoffman.A2.PartA.isCompact_rays ω 0).isClosed
  constructor
  · intro hcard
    have hunc : ¬ (rays ω 0).Countable := by
      intro hc
      have := Cardinal.mk_le_aleph0_iff.2 hc.to_subtype
      rw [hcard] at this
      exact absurd this (not_le.2 Cardinal.aleph0_lt_continuum)
    obtain ⟨len, T, hne, hlen, hext, hsplit⟩ := exists_binary_tree_of_not_countable hclosed hunc
    have hpos : ∀ σ : List Bool, 0 < len (false :: σ) := by
      intro σ
      rcases List.eq_nil_or_concat σ with rfl | ⟨σ', b, rfl⟩
      · exact lt_of_le_of_lt (Nat.zero_le _) (hlen [] false)
      · have h : len (false :: σ') < len (false :: (σ' ++ [b])) := hlen (false :: σ') b
        rw [List.concat_eq_append]
        exact lt_of_le_of_lt (Nat.zero_le _) h
    have hzero : ∀ σ : List Bool, T (false :: σ) 0 = 0 := by
      intro σ
      obtain ⟨g, hg, hgi⟩ := hne (false :: σ)
      rw [← hgi 0 (hpos σ)]; exact hg.1
    have hsplitT : ∀ σ : List Bool,
        ¬ admList (T (false :: (σ ++ [false]))) (len (false :: (σ ++ [false])) - 1) <+:
            admList (T (false :: (σ ++ [true]))) (len (false :: (σ ++ [true])) - 1) ∧
        ¬ admList (T (false :: (σ ++ [true]))) (len (false :: (σ ++ [true])) - 1) <+:
            admList (T (false :: (σ ++ [false]))) (len (false :: (σ ++ [false])) - 1) := by
      intro σ
      obtain ⟨i, hi, hne'⟩ := hsplit (false :: σ)
      have hi0 : i ≠ 0 := by
        rintro rfl
        exact hne' ((hzero (σ ++ [false])).trans (hzero (σ ++ [true])).symm)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      have hp0 := hpos (σ ++ [false])
      have hp1 := hpos (σ ++ [true])
      have hi' : j + 1 < min (len (false :: (σ ++ [false]))) (len (false :: (σ ++ [true]))) := hi
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := (adm_agree_of_prefix h).2 j (by rw [admList_length]; omega)
        rw [admList_getElem? _ _ _ (by omega), admList_getElem? _ _ _ (by omega)] at this
        exact hne' (Option.some.inj this)
      · have := (adm_agree_of_prefix h).2 j (by rw [admList_length]; omega)
        rw [admList_getElem? _ _ _ (by omega), admList_getElem? _ _ _ (by omega)] at this
        exact hne' (Option.some.inj this).symm
    refine ⟨fun σ => admList (T (false :: σ)) (len (false :: σ) - 1), fun σ => ?_⟩
    have hl : ∀ σ b, len (false :: σ) - 1 < len (false :: (σ ++ [b])) - 1 := by
      intro σ b
      have h1 : len (false :: σ) < len (false :: (σ ++ [b])) := hlen (false :: σ) b
      have h2 := hpos σ
      omega
    refine ⟨fun b => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · apply adm_prefix_of_agree
      intro j hj
      rw [admList_length] at hj
      rw [admList_getElem? _ _ _ hj, admList_getElem? _ _ _ (by have := hl σ b; omega)]
      have := hext (false :: σ) b (j + 1) (by have := hpos σ; omega)
      exact congrArg some this.symm
    · intro h
      have := congrArg List.length h
      rw [admList_length, admList_length] at this
      exact absurd this (hl σ b).ne
    · exact (hsplitT σ).1
    · exact (hsplitT σ).2
    · obtain ⟨g, hg, hgi⟩ := hne (false :: σ)
      refine ⟨g, hg, fun i hi => ?_⟩
      rw [admList_getElem _ _ _ hi]
      rw [admList_length] at hi
      exact hgi (i + 1) (by omega)
  · rintro ⟨T, hT⟩
    refine le_antisymm (AhlbergHoffman.A2.PartA.card_rays_le_continuum ω 0) ?_
    let Tb : List Bool → ℕ → ℤ × ℤ := fun σ i => if i = 0 then 0 else (T σ).getD (i - 1) 0
    refine continuum_le_card_of_binary_tree hclosed (fun σ => (T σ).length + 1) Tb ?_ ?_ ?_ ?_
    · intro σ
      obtain ⟨g, hg, hgi⟩ := (hT σ).2.2.2
      refine ⟨g, hg, fun i hi => ?_⟩
      rcases i with _ | k
      · simpa [Tb] using hg.1
      · have hk : k < (T σ).length := by simpa using hi
        simp only [Tb, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
        exact hgi k hk
    · intro σ b
      have h := (hT σ).1 b
      have h1 := h.1.length_le
      have h2 : (T σ).length ≠ (T (σ ++ [b])).length := fun e => h.2 (h.1.eq_of_length e)
      show (T σ).length + 1 < (T (σ ++ [b])).length + 1
      omega
    · intro σ b i hi
      have h := (hT σ).1 b
      rcases i with _ | k
      · simp [Tb]
      · have hk : k < (T σ).length := by simpa using hi
        have := (adm_agree_of_prefix h.1).2 k hk
        simp only [Tb, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, this]
    · intro σ
      by_contra hcon
      push Not at hcon
      have hag : ∀ j < min (T (σ ++ [false])).length (T (σ ++ [true])).length,
          (T (σ ++ [false]))[j]? = (T (σ ++ [true]))[j]? := by
        intro j hj
        have h0 := hcon (j + 1) (by omega)
        simp only [Tb, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
          Nat.add_sub_cancel] at h0
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at h0
        have e0 : j < (T (σ ++ [false])).length := by omega
        have e1 : j < (T (σ ++ [true])).length := by omega
        rw [List.getElem?_eq_getElem e0, List.getElem?_eq_getElem e1] at h0 ⊢
        simpa using h0
      rcases adm_prefix_or_of_agree hag with h | h
      · exact (hT σ).2.1 h
      · exact (hT σ).2.2.1 h

end AhlbergHoffman.A2.PartD
