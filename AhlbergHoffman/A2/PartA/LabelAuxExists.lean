/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.LabelAuxOrder
import Mathlib.Topology.Compactness.Compact

/-!
# Existence of labels by compactness

Every finite set of skeleton constraints is satisfied by the first skeleton end
after the given end. The constraints are closed in the compact slope set.
-/

@[expose] public section

open Set Filter

namespace AhlbergHoffman.A2.PartA

theorem exists_finite_label (Q : Set (Plane →L[ℝ] ℝ))
    (H : (Plane →L[ℝ] ℝ) → ℕ → ℤ × ℤ) (g : ℕ → ℤ × ℤ)
    (horder : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q,
      EndsCCW (H a) (H b) (H c) ↔ SlopeCCW a b c)
    (htotal : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
      EndsCCW g (H a) (H b) ∨ EndsCCW g (H b) (H a))
    (F : Finset Q) (hF : F.Nonempty) :
    ∃ r ∈ F, ∀ a ∈ F, ∀ b ∈ F,
      SlopeCCW a r b → EndsCCW (H a) g (H b) := by
  obtain ⟨r, hr, hmin⟩ := exists_finset_min_of_trans
    (fun a b : Q => EndsCCW g (H a) (H b))
    (fun a h => (endsCCW_pairwise_ne h).2.1 rfl)
    (fun _ _ _ => endsCCW_trans) F hF
  refine ⟨r, hr, ?_⟩
  intro a ha b hb hs
  have har : (a : Plane →L[ℝ] ℝ) ≠ r := (slopeCCW_pairwise_ne hs).1
  have hgr : EndsCCW g (H r) (H a) := by
    rcases htotal a a.2 r r.2 har with h | h
    · exact (hmin a ha h).elim
    · exact h
  exact endsCCW_trans hgr.rotate.rotate ((horder a a.2 r r.2 b b.2).mpr hs)

theorem exists_label_of_compact (D Q : Set (Plane →L[ℝ] ℝ))
    (hD : IsCompact D) (hQD : Q ⊆ D) (hQ : Q.Nonempty)
    (H : (Plane →L[ℝ] ℝ) → ℕ → ℤ × ℤ) (g : ℕ → ℤ × ℤ)
    (horder : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q,
      EndsCCW (H a) (H b) (H c) ↔ SlopeCCW a b c)
    (htotal : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
      EndsCCW g (H a) (H b) ∨ EndsCCW g (H b) (H a)) :
    ∃ r ∈ D, ∀ a ∈ Q, ∀ b ∈ Q, SlopeCCW a r b → EndsCCW (H a) g (H b) := by
  classical
  let T : Q × Q → Set (Plane →L[ℝ] ℝ) := fun p =>
    {r | SlopeCCW p.1 r p.2 → EndsCCW (H p.1) g (H p.2)}
  have hclosed : ∀ p, IsClosed (T p) := by
    intro p
    by_cases hp : EndsCCW (H p.1) g (H p.2)
    · simpa only [T, hp, implies_true, ofPred_true] using isClosed_univ
    · have he : T p = {r | SlopeCCW p.1 r p.2}ᶜ := by
        ext r
        simp only [T, mem_ofPred_eq, mem_compl_iff, hp, imp_false]
      rw [he]
      exact (isOpen_slopeCCW p.1 p.2).isClosed_compl
  have hfinite : ∀ u : Finset (Q × Q), (D ∩ ⋂ p ∈ u, T p).Nonempty := by
    intro u
    obtain ⟨q, hq⟩ := hQ
    let F : Finset Q := insert ⟨q, hq⟩ ((u.image Prod.fst) ∪ (u.image Prod.snd))
    have hF : F.Nonempty := ⟨⟨q, hq⟩, Finset.mem_insert_self _ _⟩
    obtain ⟨r, hr, hlabel⟩ := exists_finite_label Q H g horder htotal F hF
    refine ⟨r, hQD r.2, mem_iInter₂.mpr ?_⟩
    intro p hp
    apply hlabel p.1 ?_ p.2 ?_
    · exact Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩))
    · exact Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩))
  obtain ⟨r, hrD, hr⟩ := hD.inter_iInter_nonempty T hclosed hfinite
  refine ⟨r, hrD, ?_⟩
  intro a ha b hb
  exact mem_iInter.mp hr (⟨a, ha⟩, ⟨b, hb⟩)

end AhlbergHoffman.A2.PartA
