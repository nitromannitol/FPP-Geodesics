/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Obligations.Area.PerimeterBoundAux
public import AhlbergHoffman.A2.Faces.Obligations.Area.ColumnWalk
public import AhlbergHoffman.A2.Faces.Obligations.Order.Variation
public import AhlbergHoffman.R418.Rayb.Busemann

/-!
# The perimeter bound on one counterclockwise list

Part II, Section 5.2. For a counterclockwise list `L` of members of the collection, the
potentials `B_i(0, ·)` are `T`-Lipschitz, their differences at two sites are Busemann values (additivity), the
range of these values is finite, and the cyclic variation of the list is at most that of the collection, hence at
most `4 T`. The comparison of `perimBound_abstract` therefore bounds the sum over the faces of `Q_N` of the list
sums of `L` by the sum over the steps of the perimeter of `(R + 2 S)(4 S)`.
-/

@[expose] public section

namespace AhlbergHoffman.A2.Faces

open AhlbergHoffman.A2

/-- Differences of the potential `B(0, ·)` are Busemann values: `B(0, x) - B(0, y) = B(y, x)`. -/
theorem perimBound_potential_sub {ω : Config} {g : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (h : IsBusemann ω g B) (x y : ℤ × ℤ) : B 0 x - B 0 y = B y x := by
  have := R418.isBusemann_add h 0 y x
  linarith

/-- Differences of the potential `B(0, ·)` are Busemann values: `B(0, y) - B(0, x) = B(x, y)`. -/
theorem perimBound_potential_sub' {ω : Config} {g : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (h : IsBusemann ω g B) (x y : ℤ × ℤ) : B 0 y - B 0 x = B x y := by
  have := R418.isBusemann_add h 0 x y
  linarith

/-- The potential `B(0, ·)` of a Busemann function is `T`-Lipschitz. -/
theorem perimBound_abs_potential_sub_le {ω : Config} {g : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (h : IsBusemann ω g B) (x y : ℤ × ℤ) : |B 0 x - B 0 y| ≤ (passageTime ω x y : ℝ) := by
  rw [perimBound_potential_sub h]
  have := R418.isBusemann_abs_le h y x
  rwa [AhlbergHoffman.Shape.passageTime_symm ω y x] at this

/-- The range of the Busemann values of a collection of Busemann functions is at most `2 T(x, y)`. -/
theorem perimBound_busemannRange_le {ι : Type*} {ω : Config} {H : ι → ℤ × ℤ → ℕ → ℤ × ℤ}
    {B : ι → ℤ × ℤ → ℤ × ℤ → ℝ} (hB : ∀ i, IsBusemann ω (H i 0) (B i)) (x y : ℤ × ℤ) :
    busemannRange B x y ≤ ENNReal.ofReal (2 * (passageTime ω x y : ℝ)) := by
  refine iSup₂_le fun i j => ENNReal.ofReal_le_ofReal ?_
  have h1 := abs_le.mp (R418.isBusemann_abs_le (hB i) x y)
  have h2 := abs_le.mp (R418.isBusemann_abs_le (hB j) x y)
  linarith [h1.1, h1.2, h2.1, h2.2]

/-- The range of the Busemann values of a collection of Busemann functions is finite. -/
theorem perimBound_busemannRange_ne_top {ι : Type*} {ω : Config} {H : ι → ℤ × ℤ → ℕ → ℤ × ℤ}
    {B : ι → ℤ × ℤ → ℤ × ℤ → ℝ} (hB : ∀ i, IsBusemann ω (H i 0) (B i)) (x y : ℤ × ℤ) :
    busemannRange B x y ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (perimBound_busemannRange_le hB x y)

/-- The cyclic variation of one counterclockwise list is at most `4 T(x, y)`. -/
theorem perimBound_variation_le (ω : Config) (hω : IsMetricConfig ω) {ι : Type*}
    (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (L : List ι) (hL : IsCCWEndList (L.map fun i => H i 0)) (x y : ℤ × ℤ) :
    ∑ i : Fin L.length, |B (L.get (finRotate L.length i)) x y - B (L.get i) x y| ≤
      4 * (passageTime ω x y : ℝ) := by
  have h1 := le_cyclicVariation H B x y L hL
  have h2 := h1.trans (cyclicVariation_le_four_mul ω hω H B hH hB x y)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  rw [perimBound_sum_zip_rotate L (fun a b => |B b x y - B a x y|)] at h2
  exact h2

/-- **The perimeter bound for one counterclockwise list**: the sum over the unit faces of `Q_N` of the list sum
of `L` is at most the sum over the steps `xy` of the perimeter of `(R(πx, x) + 2 S)(4 S)`, `S = T(x, y) +
T(πx, πy)`. -/
theorem perimBound_real_bound (ω : Config) (hω : IsMetricConfig ω) {ι : Type*}
    (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (a : ℤ × ℤ) (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) (β : ℝ)
    (hβ : |β| ≤ 1) (N : ℕ) (L : List ι) (hL : IsCCWEndList (L.map fun i => H i 0)) :
    ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        listSum ω (L.map fun i => B i 0) (axisFace a ((j : ℤ) • a + (k : ℤ) • rotZ a)) ≤
      (((squarePerimeter a N).zip ((squarePerimeter a N).rotate 1)).map fun p =>
        ((busemannRange B (columnProj a β p.1) p.1).toReal +
            2 * ((passageTime ω p.1 p.2 : ℝ) +
              (passageTime ω (columnProj a β p.1) (columnProj a β p.2) : ℝ))) *
          (4 * ((passageTime ω p.1 p.2 : ℝ) +
            (passageTime ω (columnProj a β p.1) (columnProj a β p.2) : ℝ)))).sum := by
  rw [perimBound_sum_listSum_axisFace ω _ a ha N, perimBound_listSum_eq]
  rcases Nat.eq_zero_or_pos L.length with hm | hm
  · obtain rfl : L = [] := List.length_eq_zero_iff.mp hm
    simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty]
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (add_nonneg ENNReal.toReal_nonneg (mul_nonneg zero_le_two
      (add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))))
      (mul_nonneg zero_le_four (add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)))
  · refine perimBound_abstract ω hm (fun i => B (L.get i) 0) (squarePerimeter a N)
      (columnProj a β) (fun i x y => perimBound_abs_potential_sub_le (hB _) x y)
      (fun i => loopIntegral_columnProj_squarePerimeter ω _ _ a ha β hβ N)
      (fun x y => (busemannRange B y x).toReal) (fun x y i j => ?_) (fun x y => ?_)
    · simp only [perimBound_potential_sub (hB _)]
      exact (ENNReal.ofReal_le_iff_le_toReal (perimBound_busemannRange_ne_top hB y x)).mp
        (le_busemannRange B y x _ _)
    · simp only [perimBound_potential_sub' (hB _)]
      exact perimBound_variation_le ω hω H B hH hB L hL x y

end AhlbergHoffman.A2.Faces
