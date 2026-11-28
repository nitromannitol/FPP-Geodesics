/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.ConeMonotone
public import AhlbergHoffman.A2.PartA.TheoremC.GeometryAux
public import AhlbergHoffman.A2.PartA.CyclicOrderAuxPlanar

/-!
# The end order of a downward ray, an eastward ray and an upward ray

Helper lemmas for the two sides of `Υ`: if the vertices of `a` lie in the lower cone
`Q⁻(x, H)` and those of `b` in the upper cone `Q⁺(x, H)`, then the horizontal ray `y + (j, 0)` from a vertex `y` with
`y₂ = x₂`, `y₁ ≥ x₁` lies strictly between them in the counterclockwise order of ends: `EndsCCW a (y + (j, 0)) b`. The
tails of `a` and `b` are far from the apex and have heights tending to `∓∞`; two positive determinants of the unscaled
points (`argCCW_of_pos_dets`) give the order of the three arguments.
-/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace ConeMonotoneAux

/-- The lattice points of a bounded box form a finite set. -/
theorem finite_box_real (A B R₁ R₂ : ℝ) :
    {w : Vertex | |(w.1 : ℝ) - A| ≤ R₁ ∧ |(w.2 : ℝ) - B| ≤ R₂}.Finite := by
  refine ((Set.finite_Icc ⌊A - R₁⌋ ⌈A + R₁⌉).prod (Set.finite_Icc ⌊B - R₂⌋ ⌈B + R₂⌉)).subset ?_
  rintro w ⟨h1, h2⟩
  rw [abs_le] at h1 h2
  have c1 := Int.floor_le (A - R₁)
  have c2 := Int.le_ceil (A + R₁)
  have c3 := Int.floor_le (B - R₂)
  have c4 := Int.le_ceil (B + R₂)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have : ((⌊A - R₁⌋ : ℤ) : ℝ) ≤ (w.1 : ℝ) := by linarith
    exact_mod_cast this
  · have : (w.1 : ℝ) ≤ ((⌈A + R₁⌉ : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  · have : ((⌊B - R₂⌋ : ℤ) : ℝ) ≤ (w.2 : ℝ) := by linarith
    exact_mod_cast this
  · have : (w.2 : ℝ) ≤ ((⌈B + R₂⌉ : ℤ) : ℝ) := by linarith
    exact_mod_cast this

/-- An injective ray in the lower cone of `x` eventually lies below any given depth. -/
theorem eventually_depth_qminus {a : Ray} (ha : Function.Injective a) {x : Vertex} {H : ℝ}
    (hA : ∀ k, a k ∈ Qminus x H) (V : ℝ) : ∀ᶠ i in atTop, V ≤ (x.2 : ℝ) - (a i).2 := by
  have hfin : {w : Vertex | w ∈ Qminus x H ∧ (x.2 : ℝ) - w.2 < V}.Finite := by
    refine (finite_box_real x.1 x.2 (3 * (V + H)) (|V| + |H|)).subset ?_
    rintro w ⟨hw, hV⟩
    rw [mem_Qminus] at hw
    have e0 := abs_nonneg ((w.1 : ℝ) - x.1)
    have hs : sJ = 1 / 3 := rfl
    rw [hs] at hw
    refine ⟨?_, ?_⟩
    · rw [abs_le]
      constructor <;> linarith [neg_abs_le ((w.1 : ℝ) - x.1), le_abs_self ((w.1 : ℝ) - x.1)]
    · rw [abs_le]
      constructor <;> linarith [neg_abs_le V, le_abs_self V, neg_abs_le H, le_abs_self H]
  have ht : Tendsto a atTop cofinite := Nat.cofinite_eq_atTop ▸ ha.tendsto_cofinite
  filter_upwards [ht.eventually hfin.eventually_cofinite_notMem] with i hi
  by_contra h
  exact hi ⟨hA i, not_le.1 h⟩

/-- An injective ray in the upper cone of `x` eventually lies above any given height. -/
theorem eventually_depth_qplus {b : Ray} (hb : Function.Injective b) {x : Vertex} {H : ℝ}
    (hB : ∀ k, b k ∈ Qplus x H) (V : ℝ) : ∀ᶠ i in atTop, V ≤ (b i).2 - (x.2 : ℝ) := by
  have hfin : {w : Vertex | w ∈ Qplus x H ∧ (w.2 : ℝ) - x.2 < V}.Finite := by
    refine (finite_box_real x.1 x.2 (3 * (V + H)) (|V| + |H|)).subset ?_
    rintro w ⟨hw, hV⟩
    rw [mem_Qplus] at hw
    have e0 := abs_nonneg ((w.1 : ℝ) - x.1)
    have hs : sJ = 1 / 3 := rfl
    rw [hs] at hw
    refine ⟨?_, ?_⟩
    · rw [abs_le]
      constructor <;> linarith [neg_abs_le ((w.1 : ℝ) - x.1), le_abs_self ((w.1 : ℝ) - x.1)]
    · rw [abs_le]
      constructor <;> linarith [neg_abs_le V, le_abs_self V, neg_abs_le H, le_abs_self H]
  have ht : Tendsto b atTop cofinite := Nat.cofinite_eq_atTop ▸ hb.tendsto_cofinite
  filter_upwards [ht.eventually hfin.eventually_cofinite_notMem] with i hi
  by_contra h
  exact hi ⟨hB i, not_le.1 h⟩

/-- The arithmetic of the two determinants. -/
theorem key_ineq {X Y Hh t d : ℝ} (hHh : 0 ≤ Hh) (ht : |Y| + 1 ≤ t)
    (hd : |X| + |Y| * |X| + 3 * |Y| + 3 * Y ^ 2 + 3 * |Y| * Hh + 1 ≤ d) :
    0 < t * (X + d - 3 * |Y|) - |Y| * d - 3 * |Y| * Hh := by
  have hY := abs_nonneg Y
  have hX := abs_nonneg X
  have hXX : 0 ≤ X + |X| := by linarith [neg_abs_le X]
  have hYX := mul_nonneg hY hXX
  have hsq : |Y| * |Y| = Y ^ 2 := by rw [← sq, sq_abs]
  have hYH := mul_nonneg hY hHh
  have hYY := mul_nonneg hY hY
  have hYXa := mul_nonneg hY hX
  have hT : 0 ≤ X + d - 3 * |Y| := by nlinarith
  have h1 := mul_le_mul_of_nonneg_right ht hT
  nlinarith

theorem det_lower_pos {X Y Hh t d s : ℝ} (hHh : 0 ≤ Hh) (ht : |Y| + 1 ≤ t)
    (hd : |X| + |Y| * |X| + 3 * |Y| + 3 * Y ^ 2 + 3 * |Y| * Hh + 1 ≤ d)
    (hs : |s| ≤ 3 * (t + Hh)) : 0 < (X + s) * Y - (Y - t) * (X + d) := by
  have hk := key_ineq hHh ht hd
  have hY := abs_nonneg Y
  have hX := abs_nonneg X
  have hd0 : 0 ≤ d := by nlinarith [mul_nonneg hY hX, mul_nonneg hY hY, mul_nonneg hY hHh]
  have h1 : -(3 * (t + Hh) * |Y|) ≤ s * Y := by
    have := mul_le_mul_of_nonneg_right hs hY
    have h2 := neg_abs_le (s * Y)
    rw [abs_mul] at h2
    linarith
  have h2 : d * Y ≤ d * |Y| := mul_le_mul_of_nonneg_left (le_abs_self Y) hd0
  nlinarith

theorem det_upper_pos {X Y Hh t d s : ℝ} (hHh : 0 ≤ Hh) (ht : |Y| + 1 ≤ t)
    (hd : |X| + |Y| * |X| + 3 * |Y| + 3 * Y ^ 2 + 3 * |Y| * Hh + 1 ≤ d)
    (hs : |s| ≤ 3 * (t + Hh)) : 0 < (X + d) * (Y + t) - Y * (X + s) := by
  have hk := key_ineq hHh ht hd
  have hY := abs_nonneg Y
  have hX := abs_nonneg X
  have hd0 : 0 ≤ d := by nlinarith [mul_nonneg hY hX, mul_nonneg hY hY, mul_nonneg hY hHh]
  have h1 : s * Y ≤ 3 * (t + Hh) * |Y| := by
    have := mul_le_mul_of_nonneg_right hs hY
    have h2 := le_abs_self (s * Y)
    rw [abs_mul] at h2
    linarith
  have h2 : -(d * |Y|) ≤ d * Y := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le Y) hd0
    linarith
  nlinarith

/-- The eastward ray `y + (j, 0)` is strictly between a ray in the lower cone and a ray in the upper cone of `x`
in the counterclockwise order of ends. -/
theorem endsCCW_east {a b : Ray} (ha : Function.Injective a) (hb : Function.Injective b) {x y : Vertex}
    {H : ℝ} (hA : ∀ k, a k ∈ Qminus x H) (hB : ∀ k, b k ∈ Qplus x H) (hy : y.2 = x.2)
    (hyx : x.1 ≤ y.1) :
    EndsCCW a (fun j : ℕ => ((y.1 + (j : ℤ), y.2) : Vertex)) b := by
  have hinj : Function.Injective (fun j : ℕ => ((y.1 + (j : ℤ), y.2) : Vertex)) := by
    intro i j h
    have := congrArg Prod.fst h
    simp only at this
    omega
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (eventually_depth_qminus ha hA (|(x.2 : ℝ)| + 1))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (eventually_depth_qplus hb hB (|(x.2 : ℝ)| + 1))
  refine PartA.endsCCW_of_eventually_argCCW ha hinj hb
    ⟨max (max N₁ N₂) ⌈|(x.1 : ℝ)| + |(x.2 : ℝ)| * |(x.1 : ℝ)| + 3 * |(x.2 : ℝ)| +
        3 * (x.2 : ℝ) ^ 2 + 3 * |(x.2 : ℝ)| * |H| + 1⌉₊, fun i j k hi hj hk => ?_⟩
  have hi1 := hN₁ i (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hi)
  have hk1 := hN₂ k (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk)
  have hj1 : |(x.1 : ℝ)| + |(x.2 : ℝ)| * |(x.1 : ℝ)| + 3 * |(x.2 : ℝ)| +
      3 * (x.2 : ℝ) ^ 2 + 3 * |(x.2 : ℝ)| * |H| + 1 ≤ (j : ℝ) := by
    have h1 := Nat.le_ceil (|(x.1 : ℝ)| + |(x.2 : ℝ)| * |(x.1 : ℝ)| + 3 * |(x.2 : ℝ)| +
      3 * (x.2 : ℝ) ^ 2 + 3 * |(x.2 : ℝ)| * |H| + 1)
    have h2 : ((⌈|(x.1 : ℝ)| + |(x.2 : ℝ)| * |(x.1 : ℝ)| + 3 * |(x.2 : ℝ)| +
      3 * (x.2 : ℝ) ^ 2 + 3 * |(x.2 : ℝ)| * |H| + 1⌉₊ : ℕ) : ℝ) ≤ (j : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hj
    linarith
  have hyx' : (x.1 : ℝ) ≤ y.1 := by exact_mod_cast hyx
  have hyr : (y.2 : ℝ) = x.2 := by rw [hy]
  have hAi := hA i
  have hBk := hB k
  rw [mem_Qminus] at hAi
  rw [mem_Qplus] at hBk
  have hs : sJ = 1 / 3 := rfl
  rw [hs] at hAi hBk
  set X : ℝ := (x.1 : ℝ) with hX
  set Y : ℝ := (x.2 : ℝ) with hY
  set d : ℝ := ((y.1 : ℝ) - X) + j with hd
  have hd1 : |X| + |Y| * |X| + 3 * |Y| + 3 * Y ^ 2 + 3 * |Y| * |H| + 1 ≤ d := by
    rw [hd]; linarith
  have hsA : |((a i).1 : ℝ) - X| ≤ 3 * ((Y - (a i).2) + |H|) := by
    have := le_abs_self H
    linarith
  have hsB : |((b k).1 : ℝ) - X| ≤ 3 * (((b k).2 - Y) + |H|) := by
    have := le_abs_self H
    linarith
  have d1 := det_lower_pos (X := X) (Y := Y) (Hh := |H|) (t := Y - (a i).2) (d := d)
    (s := ((a i).1 : ℝ) - X) (abs_nonneg H) hi1 hd1 hsA
  have d2 := det_upper_pos (X := X) (Y := Y) (Hh := |H|) (t := (b k).2 - Y) (d := d)
    (s := ((b k).1 : ℝ) - X) (abs_nonneg H) hk1 hd1 hsB
  have hpos : 0 < X + d := by
    rw [hd]; linarith [abs_nonneg X, neg_abs_le X, abs_nonneg Y, mul_nonneg (abs_nonneg Y) (abs_nonneg X),
      sq_nonneg Y, mul_nonneg (abs_nonneg Y) (abs_nonneg H)]
  have ha0 : ((a i).2 : ℝ) < 0 := by
    have := neg_abs_le Y
    have := le_abs_self Y
    linarith
  have hb0 : 0 < ((b k).2 : ℝ) := by
    have := neg_abs_le Y
    linarith
  refine PartA.argCCW_of_pos_dets ?_ ?_ ?_ ?_ ?_ ?_
  · intro h
    have := congrArg Complex.im h
    simp only [Complex.zero_im] at this
    linarith
  · intro h
    have := congrArg Complex.re h
    simp only [Complex.zero_re] at this
    push_cast at this
    linarith
  · intro h
    have := congrArg Complex.im h
    simp only [Complex.zero_im] at this
    linarith
  · unfold PartA.complexDet
    simp only
    push_cast
    rw [hyr]
    nlinarith
  · unfold PartA.complexDet
    simp only
    push_cast
    rw [hyr]
    nlinarith
  · intro c hc h
    have := congrArg Complex.im h
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at this
    nlinarith

end ConeMonotoneAux

end AhlbergHoffman.A2.PartF
