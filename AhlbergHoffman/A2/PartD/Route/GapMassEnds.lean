/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.GapMassSlope
public import AhlbergHoffman.A2.Surface.Main.CyclicOrder
public import AhlbergHoffman.A2.PartA.Obligations.Variation
public import AhlbergHoffman.A2.PartA.NonAlternationAuxOrder
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Order

/-!
# Cyclic order of the ends `G_{-a}, G_a, g, g', G_b`

The ends of the canonical families `G_{-a}, G_a, G_b` of a gap are in counterclockwise order (the
correspondence between slopes and ends); the cut order at `end(G_{-a})` on the rays between `G_a` and
`G_b` is the order read from `G_a` (`gapMassEnds_main`).
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2.PartD

theorem gapMassEnds_not_left_right (a b : ℕ → ℤ × ℤ) : ¬ EndsCCW a b a := by
  intro h
  obtain ⟨n, hn⟩ := h.exists
  obtain ⟨k₁, k₂, k₃, h₁, h₂, h₃, hA⟩ := hn
  obtain rfl := h₁.unique h₃
  obtain ⟨-, -, -, h⟩ := hA
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> linarith

private theorem gapMassEnds_rotate_iff {a b c : ℕ → ℤ × ℤ} :
    EndsCCW a b c ↔ EndsCCW b c a :=
  ⟨fun h => h.rotate, fun h => h.rotate.rotate⟩

theorem gapMassEnds_congr1 {ω : Config} (hω : IsMetricConfig ω) {a a' b c : ℕ → ℤ × ℤ}
    (ha : a ∈ rays ω (a 0)) (ha' : a' ∈ rays ω (a' 0)) (hc : Coalesce a a') :
    EndsCCW a b c ↔ EndsCCW a' b c :=
  PartA.endsCCW_congr_coalesce hω ha ha' hc

theorem gapMassEnds_congr2 {ω : Config} (hω : IsMetricConfig ω) {a b b' c : ℕ → ℤ × ℤ}
    (hb : b ∈ rays ω (b 0)) (hb' : b' ∈ rays ω (b' 0)) (hc : Coalesce b b') :
    EndsCCW a b c ↔ EndsCCW a b' c :=
  gapMassEnds_rotate_iff.trans ((gapMassEnds_congr1 hω hb hb' hc).trans gapMassEnds_rotate_iff.symm)

theorem gapMassEnds_congr3 {ω : Config} (hω : IsMetricConfig ω) {a b c c' : ℕ → ℤ × ℤ}
    (hc : c ∈ rays ω (c 0)) (hc' : c' ∈ rays ω (c' 0)) (hcc : Coalesce c c') :
    EndsCCW a b c ↔ EndsCCW a b c' :=
  (gapMassEnds_rotate_iff.trans gapMassEnds_rotate_iff).trans
    ((gapMassEnds_congr1 hω hc hc' hcc).trans
      (gapMassEnds_rotate_iff.symm.trans gapMassEnds_rotate_iff.symm))

theorem gapMassEnds_ne12 {ω : Config} (hω : IsMetricConfig ω) {a b c : ℕ → ℤ × ℤ}
    (ha : a ∈ rays ω (a 0)) (hb : b ∈ rays ω (b 0)) (h : EndsCCW a b c) : ¬ Coalesce a b := by
  intro hc
  have := (gapMassEnds_congr1 hω ha hb hc).1 h
  exact gapMassEnds_not_left_right b c (gapMassEnds_rotate_iff.1 this)

theorem gapMassEnds_ne23 {ω : Config} (hω : IsMetricConfig ω) {a b c : ℕ → ℤ × ℤ}
    (hb : b ∈ rays ω (b 0)) (hc : c ∈ rays ω (c 0)) (h : EndsCCW a b c) : ¬ Coalesce b c :=
  gapMassEnds_ne12 hω hb hc h.rotate

theorem gapMassEnds_ne13 {ω : Config} (hω : IsMetricConfig ω) {a b c : ℕ → ℤ × ℤ}
    (ha : a ∈ rays ω (a 0)) (hc : c ∈ rays ω (c 0)) (h : EndsCCW a b c) : ¬ Coalesce a c :=
  fun hac => gapMassEnds_ne12 hω hc ha h.rotate.rotate (PartA.coalesce_symmetric hac)

/-- The order facts about `M, A, B, g, g'` (`C(M, A, B)`, `g, g'` strictly between `A` and `B`). -/
private theorem gapMassEnds_forward {ω : Config} (hω : IsMetricConfig ω) {M A B g g' : ℕ → ℤ × ℤ}
    (hM : M ∈ rays ω (M 0)) (hg : g ∈ rays ω (g 0)) (hg' : g' ∈ rays ω (g' 0))
    (hMAB : EndsCCW M A B) (hAg'B : EndsCCW A g' B) (hgM : ¬ Coalesce g M) (hg'M : ¬ Coalesce g' M)
    (hAgg' : EndsCCW A g g') : EndsCCW M g g' := by
  have hgg' : ¬ Coalesce g g' := gapMassEnds_ne23 hω hg hg' hAgg'
  rcases PartA.endsCCW_or_endsCCW hω hM hg hg' (fun h => hgM (PartA.coalesce_symmetric h)) hgg'
    (fun h => hg'M (PartA.coalesce_symmetric h)) with h | h
  · exact h
  · exfalso
    have h1 : EndsCCW A g' M := PartA.endsCCW_trans hAg'B hMAB.rotate
    have h2 : EndsCCW g' M A := h1.rotate
    have h3 : EndsCCW g' g M := h.rotate
    have h4 : EndsCCW g' g A := PartA.endsCCW_trans h3 h2
    exact hAgg'.not_swap h4.rotate.rotate

/-- **Cut order versus the order of `𝒪_J`**, the order facts at the level of paths. -/
theorem gapMassEnds_main {ω : Config} (hω : IsMetricConfig ω) {M A B g g' : ℕ → ℤ × ℤ}
    (hM : M ∈ rays ω (M 0)) (hA : A ∈ rays ω (A 0))
    (hg : g ∈ rays ω (g 0)) (hg' : g' ∈ rays ω (g' 0))
    (hMAB : EndsCCW M A B) (hAgB : EndsCCW A g B) (hAg'B : EndsCCW A g' B) :
    ¬ Coalesce g M ∧ (EndsLE M g g' ↔ Coalesce g g' ∨ EndsCCW A g g') := by
  have hnot : ∀ {h : ℕ → ℤ × ℤ}, h ∈ rays ω (h 0) → EndsCCW A h B → ¬ Coalesce h M := by
    intro h hh hAhB hc
    have := (gapMassEnds_congr2 hω hh hM hc).1 hAhB
    exact hMAB.rotate.not_swap this
  have hgM := hnot hg hAgB
  have hg'M := hnot hg' hAg'B
  refine ⟨hgM, ?_⟩
  unfold EndsLE
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact absurd h hgM
    · refine (em (Coalesce g g')).imp_right fun hgg' => ?_
      rcases PartA.endsCCW_or_endsCCW hω hA hg hg' (gapMassEnds_ne12 hω hA hg hAgB)
        hgg' (gapMassEnds_ne12 hω hA hg' hAg'B) with h' | h'
      · exact h'
      · exact absurd (gapMassEnds_forward hω hM hg' hg hMAB hAgB hg'M hgM h') h.not_swap
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (gapMassEnds_forward hω hM hg hg' hMAB hAg'B hgM hg'M h))

private theorem gapMassEnds_argCCW_ne12 {z₁ z₂ z₃ : ℂ} (h : ArgCCW z₁ z₂ z₃) : z₁ ≠ z₂ := by
  intro he
  subst he
  obtain ⟨-, -, -, h⟩ := h
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> linarith

private theorem gapMassEnds_argCCW_ne13 {z₁ z₂ z₃ : ℂ} (h : ArgCCW z₁ z₂ z₃) : z₁ ≠ z₃ := by
  intro he
  subst he
  obtain ⟨-, -, -, h⟩ := h
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> linarith

/-- Almost surely, at every root the ends of `G_{-a}, G_a, G_b` are in counterclockwise order. -/
theorem ae_endsCCW_neg_gap (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (hGm : IsCanonicalFamily P Gm (-a)) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, EndsCCW (Gm ω x) (Ga ω x) (Gb ω x) := by
  classical
  have hs := slopeCCW_neg_of_isGap P hP hab
  have hn1 : -a ≠ a := fun h => gapMassEnds_argCCW_ne12 hs (by rw [h])
  have hn2 : -a ≠ b := fun h => gapMassEnds_argCCW_ne13 hs (by rw [h])
  have hab' : a ≠ b := hab.2.2.1
  let G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ := fun r =>
    if r = b then Gb else if r = a then Ga else Gm
  have hS : ({-a, a, b} : Set (Plane →L[ℝ] ℝ)).Countable := (Set.toFinite _).countable
  have hG : ∀ r ∈ ({-a, a, b} : Set (Plane →L[ℝ] ℝ)), IsCanonicalFamily P (G r) r := by
    intro r hr
    rcases hr with rfl | rfl | rfl
    · simpa only [G, hn2, hn1, ite_false] using hGm
    · simpa only [G, hab', ite_false, ite_true] using hGa
    · simpa only [G, ite_true] using hGb
  filter_upwards [canonicalFamily_cyclic_order P hP _ hS G hG] with ω hω x
  have := (hω x (-a) (by simp) a (by simp) b (by simp)).2 hs
  simpa only [G, hn2, hn1, hab', ite_false, ite_true] using this

end AhlbergHoffman.A2.PartD
