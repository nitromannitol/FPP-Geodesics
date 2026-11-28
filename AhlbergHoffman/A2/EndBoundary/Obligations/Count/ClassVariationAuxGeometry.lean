/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Obligations.Order.QuadSeparationAux
public import AhlbergHoffman.A2.Faces.Obligations.Order.QuadQuartetAux

/-!
# Non-interleaving of classes with a common extreme asymptote
-/

public section

open Set

namespace AhlbergHoffman.A2.EndBoundary

/-- An extreme point is outside any segment joining two other points of the ball. -/
lemma classVariation_not_mem_segment {μ : PlaneNorm} {r s t : Plane →L[ℝ] ℝ}
    (hr : r ∈ extremeSlopes μ) (hs : s ∈ dualBall μ) (ht : t ∈ dualBall μ)
    (hrs : r ≠ s) (hrt : r ≠ t) : r ∉ segment ℝ s t := by
  intro h
  rcases (mem_extremePoints_iff_forall_segment.mp hr).2 s hs t ht h with h | h
  · exact hrs h.symm
  · exact hrt h.symm

/-- One extreme slope can be strictly separated from any two different slopes in the ball. -/
lemma classVariation_separate {μ : PlaneNorm} {r s t : Plane →L[ℝ] ℝ}
    (hr : r ∈ extremeSlopes μ) (hs : s ∈ dualBall μ) (ht : t ∈ dualBall μ)
    (hrs : r ≠ s) (hrt : r ≠ t) :
    ∃ (v : Plane) (c : ℝ), r v < c ∧ c < s v ∧ c < t v := by
  have hd : Disjoint (segment ℝ r r) (segment ℝ s t) := by
    rw [segment_same]
    exact Set.disjoint_singleton_left.mpr (classVariation_not_mem_segment hr hs ht hrs hrt)
  obtain ⟨v, c, hr', _, hs', ht'⟩ :=
    Prescribed.quad_separate_disjoint_segments r s r t hd
  exact ⟨v, c, hr', hs', ht'⟩

/-- A common extreme asymptote cannot occur on opposite sides of two ends of other classes. -/
lemma classVariation_not_interleaved {μ : PlaneNorm} {ω : Config} (hω : IsMetricConfig ω)
    {g₀ g₁ g₂ g₃ : ℕ → ℤ × ℤ}
    (hg₀ : g₀ ∈ rays ω (g₀ 0)) (hg₁ : g₁ ∈ rays ω (g₁ 0))
    (hg₂ : g₂ ∈ rays ω (g₂ 0)) (hg₃ : g₃ ∈ rays ω (g₃ 0))
    {r s t : Plane →L[ℝ] ℝ} (hr : r ∈ extremeSlopes μ)
    (hs : s ∈ dualBall μ) (ht : t ∈ dualBall μ) (hrs : r ≠ s) (hrt : r ≠ t)
    (hl₀ : BusemannLinearTo ω g₀ r) (hl₁ : BusemannLinearTo ω g₁ s)
    (hl₂ : BusemannLinearTo ω g₂ r) (hl₃ : BusemannLinearTo ω g₃ t)
    (h012 : EndsCCW g₀ g₁ g₂) (h023 : EndsCCW g₀ g₂ g₃) : False := by
  obtain ⟨v, c, h0, h1, h3⟩ := classVariation_separate hr hs ht hrs hrt
  exact Faces.quadQuartet_false_of_alternating hω hg₀ hg₁ hg₂ hg₃ h012 h023
    hl₀ hl₁ hl₂ hl₃ h0 h1 h0 h3

/-- If a class occurs exactly twice in a sorted finite family, its occurrences are cyclic neighbors. -/
lemma classVariation_two_occurrences_adjacent {μ : PlaneNorm} {ω : Config}
    (hω : IsMetricConfig ω) {n : ℕ} (g : Fin n → ℕ → ℤ × ℤ)
    (r : Fin n → Plane →L[ℝ] ℝ) (hg : ∀ i, g i ∈ rays ω (g i 0))
    (hr : ∀ i, r i ∈ extremeSlopes μ) (hl : ∀ i, BusemannLinearTo ω (g i) (r i))
    (hccw : ∀ i j k, i < j → j < k → EndsCCW (g i) (g j) (g k))
    (a b : Fin n) (hab : a < b) (heq : r b = r a)
    (hocc : ∀ i, r i = r a → i = a ∨ i = b) :
    b.val = a.val + 1 ∨ (a.val = 0 ∧ b.val + 1 = n) := by
  by_contra h
  have hgap : a.val + 1 < b.val := by omega
  let j : Fin n := ⟨a.val + 1, by omega⟩
  have haj : a < j := by change a.val < a.val + 1; omega
  have hjb : j < b := hgap
  have hne (i : Fin n) (hia : i ≠ a) (hib : i ≠ b) : r a ≠ r i := by
    intro he
    exact (hocc i he.symm).elim hia hib
  have hajr : r a ≠ r j := hne j (ne_of_gt haj) (ne_of_lt hjb)
  have hbl : BusemannLinearTo ω (g b) (r a) := heq ▸ hl b
  by_cases hb : b.val + 1 < n
  · let k : Fin n := ⟨b.val + 1, hb⟩
    have hbk : b < k := by change b.val < b.val + 1; omega
    exact classVariation_not_interleaved hω (hg a) (hg j) (hg b) (hg k)
      (hr a) (hr j).1 (hr k).1 hajr
      (hne k (ne_of_gt (hab.trans hbk)) (ne_of_gt hbk))
      (hl a) (hl j) hbl (hl k) (hccw a j b haj hjb) (hccw a b k hab hbk)
  · have ha : 0 < a.val := by omega
    let k : Fin n := ⟨0, by omega⟩
    have hka : k < a := ha
    exact classVariation_not_interleaved hω (hg a) (hg j) (hg b) (hg k)
      (hr a) (hr j).1 (hr k).1 hajr
      (hne k (ne_of_lt hka) (ne_of_lt (hka.trans hab)))
      (hl a) (hl j) hbl (hl k) (hccw a j b haj hjb) (hccw k a b hka hab).rotate

end AhlbergHoffman.A2.EndBoundary
