/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Core.Colors
public import Mathlib.Analysis.Real.Cardinality

public section

namespace AhlbergHoffman.A2.Faces

lemma edgeChoice_avoid_countable (E : Set ℝ) (hE : E.Countable) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Set.Ioo a b, t ∉ E := by
  by_contra h
  have hsub : Set.Ioo a b ⊆ E := by
    intro t ht
    by_contra hn
    exact h ⟨t, ht, hn⟩
  exact (not_le.mpr hab) (Cardinal.Real.Ioo_countable_iff.mp (hE.mono hsub))

lemma edgeChoice_color_zero {f g d : ℤ × ℤ → ℝ} {s t : ℝ} {w : ℤ × ℤ}
    (hg : g w - s < f w) (hd : d w + t < f w) :
    IsStrictColor (offsetScores f g d s t) 0 w := by
  intro j hj
  fin_cases j
  · exact (hj rfl).elim
  · exact hg
  · exact hd

lemma edgeChoice_color_one {f g d : ℤ × ℤ → ℝ} {s t : ℝ} {w : ℤ × ℤ}
    (hf : f w < g w - s) (hd : d w + t < g w - s) :
    IsStrictColor (offsetScores f g d s t) 1 w := by
  intro j hj
  fin_cases j
  · exact hf
  · exact (hj rfl).elim
  · exact hd

lemma edgeChoice_color_two {f g d : ℤ × ℤ → ℝ} {s t : ℝ} {w : ℤ × ℤ}
    (hf : f w < d w + t) (hg : g w - s < d w + t) :
    IsStrictColor (offsetScores f g d s t) 2 w := by
  intro j hj
  fin_cases j
  · exact hf
  · exact hg
  · exact (hj rfl).elim

/-- Selecting offsets for two rays with persistent pairwise comparisons and positive gains
against a third potential. -/
lemma edgeChoice_offsets (f g d : ℤ × ℤ → ℝ) (a b : ℕ → ℤ × ℤ)
    (x y : ℤ × ℤ) (ha : a 0 = x) (hb : b 0 = y)
    (hgap : g x - f x < g y - f y)
    (hab : Monotone (fun k => f (a k) - g (a k)))
    (hba : Monotone (fun k => g (b k) - f (b k)))
    (had : Monotone (fun k => f (a k) - d (a k)))
    (hbd : Monotone (fun k => g (b k) - d (b k)))
    (hga : ∃ k, f x - d x < f (a k) - d (a k))
    (hgb : ∃ k, g y - d y < g (b k) - d (b k)) :
    ∃ s t : ℝ,
      (∀ k, offsetScores f g d s t 1 (a k) < offsetScores f g d s t 0 (a k)) ∧
      (∀ k, offsetScores f g d s t 0 (b k) < offsetScores f g d s t 1 (b k)) ∧
      (∀ w, ∃ i, IsStrictColor (offsetScores f g d s t) i w) ∧
      (IsStrictColor (offsetScores f g d s t) 2 x ∨ IsStrictColor (offsetScores f g d s t) 2 y) ∧
      (∃ K : ℕ, ∀ k ≥ K, IsStrictColor (offsetScores f g d s t) 0 (a k)) ∧
      (∃ K : ℕ, ∀ k ≥ K, IsStrictColor (offsetScores f g d s t) 1 (b k)) := by
  classical
  obtain ⟨s, hs, hsavoid⟩ := edgeChoice_avoid_countable
    (Set.range (fun w => g w - f w)) (Set.countable_range _) hgap
  have hsa (k : ℕ) : g (a k) - s < f (a k) := by
    have hm := hab (Nat.zero_le k)
    dsimp only at hm
    rw [ha] at hm
    linarith only [hm, hs.1]
  have hsb (k : ℕ) : f (b k) < g (b k) - s := by
    have hm := hba (Nat.zero_le k)
    dsimp only at hm
    rw [hb] at hm
    linarith only [hm, hs.2]
  obtain ⟨ka, hka⟩ := hga
  obtain ⟨kb, hkb⟩ := hgb
  let η := min (f (a ka) - d (a ka) - (f x - d x))
    (g (b kb) - d (b kb) - (g y - d y))
  have hη : 0 < η := lt_min (sub_pos.mpr hka) (sub_pos.mpr hkb)
  let m := min (f x - d x) (g y - s - d y)
  obtain ⟨t, ht, htavoid⟩ := edgeChoice_avoid_countable
    (Set.range (fun w => f w - d w) ∪ Set.range (fun w => g w - s - d w))
    ((Set.countable_range _).union (Set.countable_range _)) (lt_add_of_pos_right m hη)
  refine ⟨s, t, hsa, hsb, ?_, ?_, ?_, ?_⟩
  · intro w
    have hfg : f w ≠ g w - s := by
      intro he
      apply hsavoid
      exact ⟨w, by linarith only [he]⟩
    have hfd : f w ≠ d w + t := by
      intro he
      apply htavoid
      exact Or.inl ⟨w, by linarith only [he]⟩
    have hgd : g w - s ≠ d w + t := by
      intro he
      apply htavoid
      exact Or.inr ⟨w, by linarith only [he]⟩
    rcases lt_or_gt_of_ne hfg with hfg | hgf
    · rcases lt_or_gt_of_ne hgd with hgd | hdg
      · exact ⟨2, edgeChoice_color_two (hfg.trans hgd) hgd⟩
      · exact ⟨1, edgeChoice_color_one hfg hdg⟩
    · rcases lt_or_gt_of_ne hfd with hfd | hdf
      · exact ⟨2, edgeChoice_color_two hfd (hgf.trans hfd)⟩
      · exact ⟨0, edgeChoice_color_zero hgf hdf⟩
  · by_cases hmin : f x - d x ≤ g y - s - d y
    · have hm : m = f x - d x := min_eq_left hmin
      have hx := hsa 0
      rw [ha] at hx
      left
      apply edgeChoice_color_two <;> linarith only [ht.1, hm, hx]
    · have hm : m = g y - s - d y := min_eq_right (le_of_not_ge hmin)
      have hy := hsb 0
      rw [hb] at hy
      right
      apply edgeChoice_color_two <;> linarith only [ht.1, hm, hy]
  · refine ⟨ka, fun k hk => edgeChoice_color_zero (hsa k) ?_⟩
    have hm := had hk
    have he := min_le_left (f (a ka) - d (a ka) - (f x - d x))
      (g (b kb) - d (b kb) - (g y - d y))
    have hm' : m ≤ f x - d x := min_le_left _ _
    change η ≤ _ at he
    linarith only [hm, he, hm', ht.2]
  · refine ⟨kb, fun k hk => edgeChoice_color_one (hsb k) ?_⟩
    have hm := hbd hk
    have he := min_le_right (f (a ka) - d (a ka) - (f x - d x))
      (g (b kb) - d (b kb) - (g y - d y))
    have hm' : m ≤ g y - s - d y := min_le_right _ _
    change η ≤ _ at he
    linarith only [hm, he, hm', ht.2]

end AhlbergHoffman.A2.Faces
