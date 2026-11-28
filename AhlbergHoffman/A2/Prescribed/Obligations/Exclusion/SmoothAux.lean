/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Obligations.Area.NoTriple
public import AhlbergHoffman.A2.PartA.CyclicOrderAux

/-!
# Pathwise counting for the smooth exclusion theorem

Helper lemmas for `exclusion_smooth` (Part III, Section 4.2). On a configuration with
rooted shape, let `H i` be represented ends with Busemann functions `B i`, such that the face supremum
vanishes on every unit face, and such that the even members are linear to `r` and the odd members linear to
`-r`, for a supporting form `r`. Then no three pairwise non-coalescing members have the same parity (so a
pairwise non-coalescing set of members has at most four elements), even and odd members never coalesce, and,
if the members have finite ancestor sets, all members of the same parity coalesce.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- The negative of a supporting form is supporting (the norm is symmetric). -/
theorem smooth_isSupporting_neg {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ} (hr : IsSupporting μ r) :
    IsSupporting μ (-r) := by
  obtain ⟨p, hp1, hrp, hq⟩ := hr
  refine ⟨-p, ?_, ?_, ?_⟩
  · rw [map_neg_eq_map]
    exact hp1
  · simp [hrp]
  · intro q hq1
    have h := hq (-q) (by rw [map_neg_eq_map]; exact hq1)
    simpa using h

/-- No three pairwise non-coalescing members of the same parity: they would all be linear to one
supporting form. -/
theorem smooth_false_of_three_same_parity (μ : PlaneNorm) (ω : Config) (hω : IsShapeConfig μ ω)
    (H : ℕ → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (hzero : ∀ c : ℤ × ℤ, faceSup ω H B (unitFace c) = 0) (r : Plane →L[ℝ] ℝ)
    (hr : IsSupporting μ r)
    (hlin : ∀ i : ℕ, (i % 2 = 0 → BusemannLinearTo ω (H i 0) r) ∧
      (i % 2 = 1 → BusemannLinearTo ω (H i 0) (-r)))
    (i j k : ℕ) (hij : i % 2 = j % 2) (hjk : j % 2 = k % 2)
    (h1 : ¬ Coalesce (H i 0) (H j 0)) (h2 : ¬ Coalesce (H j 0) (H k 0))
    (h3 : ¬ Coalesce (H i 0) (H k 0)) : False := by
  have key := (Faces.false_of_faceSup_eq_zero_of_three_ends μ ω hω H B hH hB hzero i j k
    h1 h2 h3).2
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi
  · exact key r hr ((hlin i).1 hi) ((hlin j).1 (by omega)) ((hlin k).1 (by omega))
  · exact key (-r) (smooth_isSupporting_neg hr) ((hlin i).2 hi) ((hlin j).2 (by omega))
      ((hlin k).2 (by omega))

/-- An even and an odd member never coalesce: they would be linear to both `r` and `-r`. -/
theorem smooth_not_coalesce_of_parity_ne (ω : Config) (H : ℕ → ℤ × ℤ → ℕ → ℤ × ℤ)
    (r : Plane →L[ℝ] ℝ) (hr0 : r ≠ 0)
    (hlin : ∀ i : ℕ, (i % 2 = 0 → BusemannLinearTo ω (H i 0) r) ∧
      (i % 2 = 1 → BusemannLinearTo ω (H i 0) (-r)))
    (i j : ℕ) (hij : i % 2 ≠ j % 2) : ¬ Coalesce (H i 0) (H j 0) := by
  intro hc
  have hrr : r = -r := by
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · exact PartA.slope_eq_of_busemannLinearTo_coalesce ((hlin i).1 hi)
        ((hlin j).2 (by omega)) hc
    · exact (PartA.slope_eq_of_busemannLinearTo_coalesce ((hlin i).2 hi)
        ((hlin j).1 (by omega)) hc).symm
  apply hr0
  ext x
  have h := congrArg (fun f : Plane →L[ℝ] ℝ => f x) hrr
  simp only [neg_apply] at h
  rw [zero_apply]
  linarith

/-- If all members have finite ancestor sets, members of the same parity coalesce: otherwise they would
form with a member of the other parity three pairwise non-coalescing ends, one of them with finite
ancestors. -/
theorem smooth_coalesce_of_parity_eq (μ : PlaneNorm) (ω : Config) (hω : IsShapeConfig μ ω)
    (H : ℕ → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (hzero : ∀ c : ℤ × ℤ, faceSup ω H B (unitFace c) = 0) (r : Plane →L[ℝ] ℝ) (hr0 : r ≠ 0)
    (hlin : ∀ i : ℕ, (i % 2 = 0 → BusemannLinearTo ω (H i 0) r) ∧
      (i % 2 = 1 → BusemannLinearTo ω (H i 0) (-r)))
    (hfin : ∀ (i : ℕ) (y : ℤ × ℤ), (ancestors (H i) y).Finite) (i j : ℕ)
    (hij : i % 2 = j % 2) : Coalesce (H i 0) (H j 0) := by
  by_contra hc
  obtain ⟨k, hik, hjk⟩ : ∃ k : ℕ, i % 2 ≠ k % 2 ∧ j % 2 ≠ k % 2 := by
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨0, by omega, by omega⟩
  exact (Faces.false_of_faceSup_eq_zero_of_three_ends μ ω hω H B hH hB hzero i j k hc
    (smooth_not_coalesce_of_parity_ne ω H r hr0 hlin j k hjk)
    (smooth_not_coalesce_of_parity_ne ω H r hr0 hlin i k hik)).1 (hfin k)

/-- A set of indices, pairwise related, in which no three related indices satisfy a predicate `Q`, has at
most two elements satisfying `Q`. -/
theorem smooth_card_filter_le_two (R : ℕ → ℕ → Prop) (Q : ℕ → Prop) [DecidablePred Q]
    (hno : ∀ i j k, Q i → Q j → Q k → R i j → R j k → R i k → False) (s : Finset ℕ)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R i j) : (s.filter Q).card ≤ 2 := by
  by_contra h
  replace h := not_le.1 h
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 h
  simp only [Finset.mem_filter] at ha hb hc
  exact hno a b c ha.2 hb.2 hc.2 (hs a ha.1 b hb.1 hab) (hs b hb.1 c hc.1 hbc)
    (hs a ha.1 c hc.1 hac)

/-- A pairwise related finite set of indices, with no three related indices of the same parity, has at
most four elements. -/
theorem smooth_card_le_four (R : ℕ → ℕ → Prop)
    (hno : ∀ i j k, i % 2 = j % 2 → j % 2 = k % 2 → R i j → R j k → R i k → False)
    (s : Finset ℕ) (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R i j) : s.card ≤ 4 := by
  have h0 := smooth_card_filter_le_two R (fun i => i % 2 = 0)
    (fun i j k hi hj hk => hno i j k (by omega) (by omega)) s hs
  have h1 := smooth_card_filter_le_two R (fun i => ¬ i % 2 = 0)
    (fun i j k hi hj hk => hno i j k (by omega) (by omega)) s hs
  have := Finset.card_filter_add_card_filter_not (s := s) (fun i => i % 2 = 0)
  omega

end AhlbergHoffman.A2.Prescribed
