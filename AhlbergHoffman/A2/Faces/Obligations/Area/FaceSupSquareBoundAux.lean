/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Obligations.Area.PerimeterBoundAuxMain
public import AhlbergHoffman.A2.Faces.Obligations.Order.Variation

/-!
# The face suprema on the square, with the cyclic variation kept

Part II, (5.5) and Section 5.2. The comparison with a
walk on one column of `perimBound_abstract` is redone with an arbitrary bound `V` for the cyclic variation of one
counterclockwise list, instead of `4 T`. For one counterclockwise list the sum over the unit faces of `Q_N` of the
list sum is at most the sum over the steps of `(R + 2 S)(V(x, y) + V(πx, πy))`, with `V` the real part of the
cyclic variation of the collection (`faceSupSquare_real_bound`). The sum of the face suprema is a directed
supremum over counterclockwise lists (`faceSupSquare_sum_faceSup_le`), and is controlled by the same bound.
-/

@[expose] public section

namespace AhlbergHoffman.A2.Faces

open AhlbergHoffman.A2

/-- **The comparison on one list of potentials, with a general variation bound.** For a cyclic family `F` of
`T`-Lipschitz potentials, a closed walk `P` and a map `π` with vanishing cyclic closed integrals on `π P`, if the
range is bounded by `R` and the cyclic variation by `V` on every pair, the sum of the closed integrals over `P` is
at most the sum over the steps of `(R + 2 S)(V(x, y) + V(πx, πy))`, `S = T(x, y) + T(πx, πy)`. -/
theorem faceSupSquare_abstract (ω : Config) {m : ℕ} (hm : 0 < m) (F : Fin m → ℤ × ℤ → ℝ)
    (P : List (ℤ × ℤ)) (π : ℤ × ℤ → ℤ × ℤ)
    (hF : ∀ i x y, |F i x - F i y| ≤ (passageTime ω x y : ℝ))
    (hwalk : ∀ i, loopIntegral ω (F i) (F (finRotate m i)) (P.map π) = 0)
    (R : ℤ × ℤ → ℤ × ℤ → ℝ) (hR : ∀ x y i j, (F i x - F i y) - (F j x - F j y) ≤ R x y)
    (V : ℤ × ℤ → ℤ × ℤ → ℝ)
    (hV : ∀ x y, ∑ i : Fin m,
      |(F (finRotate m i) y - F (finRotate m i) x) - (F i y - F i x)| ≤ V x y) :
    ∑ i : Fin m, loopIntegral ω (F i) (F (finRotate m i)) P ≤
      ((P.zip (P.rotate 1)).map fun p =>
        (R p.1 (π p.1) + 2 * ((passageTime ω p.1 p.2 : ℝ) +
            (passageTime ω (π p.1) (π p.2) : ℝ))) *
          (V p.1 p.2 + V (π p.1) (π p.2))).sum := by
  have hFid := sum_loopIntegral_sub_eq ω F P π
    (fun i p _ => ⟨hF i p.1 p.2, hF i (π p.1) (π p.2)⟩)
  have hz : ∑ i : Fin m, loopIntegral ω (F i) (F (finRotate m i)) (P.map π) = 0 :=
    Finset.sum_eq_zero fun i _ => hwalk i
  have h1 : ∑ i : Fin m, loopIntegral ω (F i) (F (finRotate m i)) P =
      ∑ i : Fin m, (loopIntegral ω (F i) (F (finRotate m i)) P -
        loopIntegral ω (F i) (F (finRotate m i)) (P.map π)) := by
    rw [Finset.sum_sub_distrib, hz, sub_zero]
  rw [h1, hFid]
  refine List.sum_le_sum fun p _ => ?_
  refine (le_abs_self _).trans ?_
  exact abs_sum_integral_bond_le ω hm F p.1 p.2 (π p.1) (π p.2)
    (fun i => ⟨hF i p.1 p.2, hF i (π p.1) (π p.2)⟩) (R p.1 (π p.1))
    (V p.1 p.2) (V (π p.1) (π p.2))
    (hR p.1 (π p.1)) (hV p.1 p.2) (hV (π p.1) (π p.2))

/-- The cyclic variation of a collection of represented Busemann ends is finite. -/
theorem faceSupSquare_cyclicVariation_ne_top (ω : Config) (hω : IsMetricConfig ω) {ι : Type*}
    (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i)) (x y : ℤ × ℤ) :
    cyclicVariation H B x y ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (cyclicVariation_le_four_mul ω hω H B hH hB x y)

/-- The cyclic variation of one counterclockwise list is at most the real part of that of the collection. -/
theorem faceSupSquare_variation_le (ω : Config) (hω : IsMetricConfig ω) {ι : Type*}
    (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (L : List ι) (hL : IsCCWEndList (L.map fun i => H i 0)) (x y : ℤ × ℤ) :
    ∑ i : Fin L.length, |B (L.get (finRotate L.length i)) x y - B (L.get i) x y| ≤
      (cyclicVariation H B x y).toReal := by
  have h1 := le_cyclicVariation H B x y L hL
  rw [ENNReal.ofReal_le_iff_le_toReal (faceSupSquare_cyclicVariation_ne_top ω hω H B hH hB x y)]
    at h1
  rw [perimBound_sum_zip_rotate L (fun a b => |B b x y - B a x y|)] at h1
  exact h1

/-- **The perimeter bound for one counterclockwise list, with the cyclic variation kept**: the sum over the unit
faces of `Q_N` of the list sum of `L` is at most the sum over the steps `xy` of the perimeter of
`(R(πx, x) + 2 S)(V(x, y) + V(πx, πy))`, `S = T(x, y) + T(πx, πy)`. -/
theorem faceSupSquare_real_bound (ω : Config) (hω : IsMetricConfig ω) {ι : Type*}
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
          ((cyclicVariation H B p.1 p.2).toReal +
            (cyclicVariation H B (columnProj a β p.1) (columnProj a β p.2)).toReal)).sum := by
  rw [perimBound_sum_listSum_axisFace ω _ a ha N, perimBound_listSum_eq]
  rcases Nat.eq_zero_or_pos L.length with hm | hm
  · obtain rfl : L = [] := List.length_eq_zero_iff.mp hm
    simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty]
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (add_nonneg ENNReal.toReal_nonneg (mul_nonneg zero_le_two
      (add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))))
      (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  · refine faceSupSquare_abstract ω hm (fun i => B (L.get i) 0) (squarePerimeter a N)
      (columnProj a β) (fun i x y => perimBound_abs_potential_sub_le (hB _) x y)
      (fun i => loopIntegral_columnProj_squarePerimeter ω _ _ a ha β hβ N)
      (fun x y => (busemannRange B y x).toReal) (fun x y i j => ?_)
      (fun x y => (cyclicVariation H B x y).toReal) (fun x y => ?_)
    · simp only [perimBound_potential_sub (hB _)]
      exact (ENNReal.ofReal_le_iff_le_toReal (perimBound_busemannRange_ne_top hB y x)).mp
        (le_busemannRange B y x _ _)
    · simp only [perimBound_potential_sub' (hB _)]
      exact faceSupSquare_variation_le ω hω H B hH hB L hL x y

/-- One step of the perimeter bound in `ENNReal`, from the real bound, when the range and the variations are
finite. -/
theorem faceSupSquare_ofReal_step (R V₁ V₂ : ENNReal) (S : ℝ) (hS : 0 ≤ S) (hR : R ≠ ⊤)
    (hV₁ : V₁ ≠ ⊤) (hV₂ : V₂ ≠ ⊤) :
    ENNReal.ofReal ((R.toReal + 2 * S) * (V₁.toReal + V₂.toReal)) =
      (R + 2 * ENNReal.ofReal S) * (V₁ + V₂) := by
  have h1 : (0 : ℝ) ≤ R.toReal + 2 * S :=
    add_nonneg ENNReal.toReal_nonneg (mul_nonneg zero_le_two hS)
  rw [ENNReal.ofReal_mul h1, ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg zero_le_two hS),
    ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hR,
    ENNReal.ofReal_toReal hV₁, ENNReal.ofReal_toReal hV₂]

/-- **A bound for every counterclockwise list bounds the sum of the face suprema.** If, for every counterclockwise
list `L` of members, the sum over the unit faces of `Q_N` of the nonnegative-part of the list sum of `L` is at most
`X`, then so is the sum of the face suprema. -/
theorem faceSupSquare_sum_faceSup_le (ω : Config) (hω : IsMetricConfig ω) {ι : Type*}
    (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (a : ℤ × ℤ) (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) (N : ℕ) (X : ENNReal)
    (hX : ∀ L : List ι, IsCCWEndList (L.map fun i => H i 0) →
      ENNReal.ofReal (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        listSum ω (L.map fun i => B i 0) (axisFace a ((j : ℤ) • a + (k : ℤ) • rotZ a))) ≤ X) :
    ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        faceSup ω H B (axisFace a ((j : ℤ) • a + (k : ℤ) • rotZ a)) ≤ X := by
  classical
  -- directedness of the family of counterclockwise lists
  have hdir : ∀ i j : {l : List ι // IsCCWEndList (l.map fun i => H i 0)},
      ∃ k : {l : List ι // IsCCWEndList (l.map fun i => H i 0)}, ∀ q : ℕ × ℕ,
        ENNReal.ofReal (listSum ω (i.1.map fun i => B i 0)
            (axisFace a ((q.1 : ℤ) • a + (q.2 : ℤ) • rotZ a))) ≤
          ENNReal.ofReal (listSum ω (k.1.map fun i => B i 0)
            (axisFace a ((q.1 : ℤ) • a + (q.2 : ℤ) • rotZ a))) ∧
        ENNReal.ofReal (listSum ω (j.1.map fun i => B i 0)
            (axisFace a ((q.1 : ℤ) • a + (q.2 : ℤ) • rotZ a))) ≤
          ENNReal.ofReal (listSum ω (k.1.map fun i => B i 0)
            (axisFace a ((q.1 : ℤ) • a + (q.2 : ℤ) • rotZ a))) := by
    intro i j
    obtain ⟨L, hL, -, hdom⟩ := perimBound_dominated ω hω H B hH hB a ha {i.1, j.1}
      (Set.toFinite _) (by
        intro l hl
        rcases hl with rfl | rfl
        · exact i.2
        · exact j.2)
    exact ⟨⟨L, hL⟩, fun q => ⟨ENNReal.ofReal_le_ofReal (hdom i.1 (by simp) _),
      ENNReal.ofReal_le_ofReal (hdom j.1 (by simp) _)⟩⟩
  have hex : ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      faceSup ω H B (axisFace a ((j : ℤ) • a + (k : ℤ) • rotZ a)) =
      ⨆ l : {l : List ι // IsCCWEndList (l.map fun i => H i 0)},
        ∑ q ∈ Finset.range N ×ˢ Finset.range N, ENNReal.ofReal (listSum ω (l.1.map fun i => B i 0)
          (axisFace a ((q.1 : ℤ) • a + (q.2 : ℤ) • rotZ a))) := by
    rw [← Finset.sum_product' (f := fun j k : ℕ =>
      faceSup ω H B (axisFace a ((j : ℤ) • a + (k : ℤ) • rotZ a)))]
    have hfs : ∀ q : ℕ × ℕ, faceSup ω H B (axisFace a ((q.1 : ℤ) • a + (q.2 : ℤ) • rotZ a)) =
        ⨆ l : {l : List ι // IsCCWEndList (l.map fun i => H i 0)},
          ENNReal.ofReal (listSum ω (l.1.map fun i => B i 0)
            (axisFace a ((q.1 : ℤ) • a + (q.2 : ℤ) • rotZ a))) := fun q => by
      unfold faceSup
      exact iSup_subtype'
    rw [Finset.sum_congr rfl fun q _ => hfs q]
    exact ENNReal.finsetSum_iSup hdir
  rw [hex]
  refine iSup_le fun l => ?_
  obtain ⟨L, hL, hnn, hdom⟩ := perimBound_dominated ω hω H B hH hB a ha {l.1}
    (Set.finite_singleton _) (fun l' hl' => by rw [Set.mem_singleton_iff.mp hl']; exact l.2)
  calc ∑ q ∈ Finset.range N ×ˢ Finset.range N, ENNReal.ofReal (listSum ω (l.1.map fun i => B i 0)
          (axisFace a ((q.1 : ℤ) • a + (q.2 : ℤ) • rotZ a)))
      ≤ ∑ q ∈ Finset.range N ×ˢ Finset.range N, ENNReal.ofReal (listSum ω (L.map fun i => B i 0)
          (axisFace a ((q.1 : ℤ) • a + (q.2 : ℤ) • rotZ a))) :=
        Finset.sum_le_sum fun q _ => ENNReal.ofReal_le_ofReal (hdom l.1 rfl _)
    _ = ENNReal.ofReal (∑ q ∈ Finset.range N ×ˢ Finset.range N, listSum ω (L.map fun i => B i 0)
          (axisFace a ((q.1 : ℤ) • a + (q.2 : ℤ) • rotZ a))) :=
        (ENNReal.ofReal_sum_of_nonneg fun q _ => hnn _).symm
    _ = ENNReal.ofReal (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          listSum ω (L.map fun i => B i 0) (axisFace a ((j : ℤ) • a + (k : ℤ) • rotZ a))) := by
        rw [Finset.sum_product' (f := fun j k : ℕ =>
          listSum ω (L.map fun i => B i 0) (axisFace a ((j : ℤ) • a + (k : ℤ) • rotZ a)))]
    _ ≤ X := hX L hL

/-- **The face suprema are controlled by the perimeter, with the cyclic variation kept** (the statement of
`sum_faceSup_le_perimeter_variation`). -/
theorem faceSupSquare_main (ω : Config) (hω : IsMetricConfig ω) {ι : Type*}
    (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (a : ℤ × ℤ) (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) (β : ℝ)
    (hβ : |β| ≤ 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        faceSup ω H B (axisFace a ((j : ℤ) • a + (k : ℤ) • rotZ a)) ≤
      (((squarePerimeter a N).zip ((squarePerimeter a N).rotate 1)).map fun p =>
        (busemannRange B (columnProj a β p.1) p.1 +
          2 * ENNReal.ofReal ((passageTime ω p.1 p.2 : ℝ) +
            (passageTime ω (columnProj a β p.1) (columnProj a β p.2) : ℝ))) *
        (cyclicVariation H B p.1 p.2 + cyclicVariation H B (columnProj a β p.1)
          (columnProj a β p.2))).sum := by
  have hS0 : ∀ p : (ℤ × ℤ) × (ℤ × ℤ), 0 ≤ (passageTime ω p.1 p.2 : ℝ) +
      (passageTime ω (columnProj a β p.1) (columnProj a β p.2) : ℝ) := fun p =>
    add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  refine faceSupSquare_sum_faceSup_le ω hω H B hH hB a ha N _ fun L hL => ?_
  have hnn : ∀ p : (ℤ × ℤ) × (ℤ × ℤ), 0 ≤
      ((busemannRange B (columnProj a β p.1) p.1).toReal +
          2 * ((passageTime ω p.1 p.2 : ℝ) +
            (passageTime ω (columnProj a β p.1) (columnProj a β p.2) : ℝ))) *
        ((cyclicVariation H B p.1 p.2).toReal +
          (cyclicVariation H B (columnProj a β p.1) (columnProj a β p.2)).toReal) := fun p =>
    mul_nonneg (add_nonneg ENNReal.toReal_nonneg (mul_nonneg zero_le_two (hS0 p)))
      (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  refine (ENNReal.ofReal_le_ofReal
    (faceSupSquare_real_bound ω hω H B hH hB a ha β hβ N L hL)).trans (le_of_eq ?_)
  rw [perimBound_ofReal_list_sum _ _ (fun p _ => hnn p)]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  exact faceSupSquare_ofReal_step _ _ _ _ (hS0 p) (perimBound_busemannRange_ne_top hB _ _)
    (faceSupSquare_cyclicVariation_ne_top ω hω H B hH hB _ _)
    (faceSupSquare_cyclicVariation_ne_top ω hω H B hH hB _ _)

end AhlbergHoffman.A2.Faces
