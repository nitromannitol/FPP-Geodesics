/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Core.Colors
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Helpers for the three-colour area as an integrated bond count

Measurability, boundedness and the half-plane localisation of the set of offsets giving three strict
colours, and the identification of the bond sum with the signed transition count along a closed list
(Part II, Section 5.1 and (5.3)).
-/

public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.Faces

/-- Each offset score is a measurable function of the offset `(s, t)`. -/
theorem areaCount_measurable_offsetScores (φa φb φd : ℤ × ℤ → ℝ) (k : Fin 3) (w : ℤ × ℤ) :
    Measurable fun p : ℝ × ℝ => offsetScores φa φb φd p.1 p.2 k w := by
  fin_cases k
  · exact measurable_const
  · exact measurable_const.sub measurable_fst
  · exact measurable_const.add measurable_snd

/-- The offsets at which colour `i` is the strict winner at `w` form a measurable set. -/
theorem areaCount_measurableSet_isStrictColor (φa φb φd : ℤ × ℤ → ℝ) (i : Fin 3) (w : ℤ × ℤ) :
    MeasurableSet {p : ℝ × ℝ | IsStrictColor (offsetScores φa φb φd p.1 p.2) i w} := by
  have h : {p : ℝ × ℝ | IsStrictColor (offsetScores φa φb φd p.1 p.2) i w} =
      ⋂ j : Fin 3, ⋂ _ : j ≠ i,
        {p : ℝ × ℝ | offsetScores φa φb φd p.1 p.2 j w < offsetScores φa φb φd p.1 p.2 i w} := by
    ext p
    simp [IsStrictColor]
  rw [h]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (areaCount_measurable_offsetScores φa φb φd j w)
      (areaCount_measurable_offsetScores φa φb φd i w)

/-- The set of offsets giving three strict colours on a vertex list is measurable. -/
theorem areaCount_measurableSet_hasThreeStrictColors (φa φb φd : ℤ × ℤ → ℝ) (W : List (ℤ × ℤ)) :
    MeasurableSet {p : ℝ × ℝ | HasThreeStrictColors (offsetScores φa φb φd p.1 p.2) W} := by
  have h : {p : ℝ × ℝ | HasThreeStrictColors (offsetScores φa φb φd p.1 p.2) W} =
      ⋂ i : Fin 3, ⋃ w ∈ {x | x ∈ W},
        {p : ℝ × ℝ | IsStrictColor (offsetScores φa φb φd p.1 p.2) i w} := by
    ext p
    simp [HasThreeStrictColors]
  rw [h]
  exact MeasurableSet.iInter fun i => MeasurableSet.biUnion (List.finite_toSet W).countable
    fun w _ => areaCount_measurableSet_isStrictColor φa φb φd i w

/-- If the vertex list carries three strict colours, the offsets lie in a bounded box. -/
theorem areaCount_subset_box (φa φb φd : ℤ × ℤ → ℝ) (W : List (ℤ × ℤ)) :
    ∃ M : ℝ, {p : ℝ × ℝ | HasThreeStrictColors (offsetScores φa φb φd p.1 p.2) W} ⊆
      Icc (-M) M ×ˢ Icc (-M) M := by
  classical
  refine ⟨∑ w ∈ W.toFinset, (|φb w - φa w| + |φa w - φd w|), ?_⟩
  intro p hp
  have hle : ∀ w ∈ W, |φb w - φa w| + |φa w - φd w| ≤
      ∑ w ∈ W.toFinset, (|φb w - φa w| + |φa w - φd w|) := fun w hw =>
    Finset.single_le_sum (f := fun w => |φb w - φa w| + |φa w - φd w|)
      (fun w _ => by positivity) (List.mem_toFinset.mpr hw)
  obtain ⟨w0, hw0, h0⟩ := hp 0
  obtain ⟨w1, hw1, h1⟩ := hp 1
  obtain ⟨w2, hw2, h2⟩ := hp 2
  have a01 := h0 1 (by decide)
  have a02 := h0 2 (by decide)
  have b10 := h1 0 (by decide)
  have c20 := h2 0 (by decide)
  simp only [offsetScores_zero_apply, offsetScores_one_apply, offsetScores_two_apply] at a01 a02 b10 c20
  have e0 := hle w0 hw0
  have e1 := hle w1 hw1
  have e2 := hle w2 hw2
  have := abs_nonneg (φb w0 - φa w0)
  have := abs_nonneg (φa w0 - φd w0)
  have := abs_nonneg (φb w1 - φa w1)
  have := abs_nonneg (φa w1 - φd w1)
  have := abs_nonneg (φb w2 - φa w2)
  have := abs_nonneg (φa w2 - φd w2)
  have := neg_abs_le (φb w0 - φa w0)
  have := le_abs_self (φb w1 - φa w1)
  have := neg_abs_le (φa w2 - φd w2)
  have := le_abs_self (φa w0 - φd w0)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- The set of offsets giving three strict colours has finite area. -/
theorem areaCount_volume_lt_top (φa φb φd : ℤ × ℤ → ℝ) (W : List (ℤ × ℤ)) :
    volume {p : ℝ × ℝ | HasThreeStrictColors (offsetScores φa φb φd p.1 p.2) W} < ⊤ := by
  obtain ⟨M, hM⟩ := areaCount_subset_box φa φb φd W
  exact lt_of_le_of_lt (measure_mono hM) (isCompact_Icc.prod isCompact_Icc).measure_lt_top

/-- If the third potential plus `t₀` stays below the first at every vertex, three strict colours
force the offset `t` to be at least `t₀` (the third colour needs `t` above `φa - φd`). -/
theorem areaCount_subset_halfPlane (φa φb φd : ℤ × ℤ → ℝ) (W : List (ℤ × ℤ)) (t₀ : ℝ)
    (h : ∀ w ∈ W, t₀ ≤ φa w - φd w) :
    {p : ℝ × ℝ | HasThreeStrictColors (offsetScores φa φb φd p.1 p.2) W} ⊆
      {p : ℝ × ℝ | t₀ ≤ p.2} := by
  intro p hp
  obtain ⟨w, hw, hs⟩ := hp 2
  have h20 := hs 0 (by decide)
  simp only [offsetScores_zero_apply, offsetScores_two_apply] at h20
  have := h w hw
  show t₀ ≤ p.2
  linarith

/-- Off the tie set, the bond sum of the statement is the signed transition count of any strict
winner function along the closed vertex list, as a real number. -/
theorem areaCount_bondSum_eq_signedTransitions (φa φb φd : ℤ × ℤ → ℝ) (p : ℝ × ℝ)
    (W : List (ℤ × ℤ)) (col : ℤ × ℤ → Fin 3)
    (hcol : ∀ w ∈ W, IsStrictColor (offsetScores φa φb φd p.1 p.2) (col w) w)
    (I : ℤ × ℤ → ℤ × ℤ → ℝ × ℝ → ℝ)
    (hI : ∀ x y p, I x y p =
      Set.indicator {q : ℝ × ℝ | IsStrictColor (offsetScores φa φb φd q.1 q.2) 0 x ∧
        IsStrictColor (offsetScores φa φb φd q.1 q.2) 1 y} (fun _ => (1 : ℝ)) p -
      Set.indicator {q : ℝ × ℝ | IsStrictColor (offsetScores φa φb φd q.1 q.2) 1 x ∧
        IsStrictColor (offsetScores φa φb φd q.1 q.2) 0 y} (fun _ => (1 : ℝ)) p) :
    ((W.zip (W.rotate 1)).map fun q => I q.1 q.2 p).sum = (signedTransitions col 0 1 W : ℝ) := by
  classical
  have e : ∀ i : Fin 3, ∀ x ∈ W,
      IsStrictColor (offsetScores φa φb φd p.1 p.2) i x ↔ col x = i := fun i x hx =>
    ⟨fun h => (hcol x hx).eq h, fun h => h ▸ hcol x hx⟩
  unfold signedTransitions
  rw [Int.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun q hq => ?_
  have hx : q.1 ∈ W := (List.of_mem_zip hq).1
  have hy : q.2 ∈ W := List.mem_rotate.mp (List.of_mem_zip hq).2
  simp only [Function.comp_apply]
  rw [hI, Set.indicator_apply, Set.indicator_apply]
  simp only [Set.mem_ofPred_eq, e 0 _ hx, e 1 _ hy, e 1 _ hx, e 0 _ hy]
  split_ifs <;> simp_all

end AhlbergHoffman.A2.Faces
