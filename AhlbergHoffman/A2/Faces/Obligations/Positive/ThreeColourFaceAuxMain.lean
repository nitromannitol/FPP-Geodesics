/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Obligations.Positive.ThreeColourFaceAux
public import AhlbergHoffman.A2.Faces.Obligations.Positive.LineWinding
public import AhlbergHoffman.A2.Faces.Obligations.Positive.GreenWinding
public import AhlbergHoffman.A2.Faces.Obligations.Positive.LineCount
public import AhlbergHoffman.A2.Faces.Obligations.Colors.Balance
public import AhlbergHoffman.Infra.RayGlue

/-!
# A face with three strict colours: the argument

Given a winding pair `(W', lineNet ℓ)` taking the values `0` and `s ≠ 0`, with `W' = s` forcing a
vertex off the line into `V`, apply the discrete Green identity to the edge function
`threeColourFaceIota` supported on `U = V ∪ range ℓ`. The right side is `2` by the line count, so some
face with `W' = s` has a nonzero boundary sum; all its vertices lie in `U`, so the boundary sum is the
signed `0 → 2` count of the face, and the balance of transitions gives three colours.
-/

@[expose] public section

namespace AhlbergHoffman.A2.Faces

open AhlbergHoffman.Planar

/-- A constant shift of a winding pair is a winding pair for the same net traversal numbers. -/
theorem threeColourFaceAux_isWindingPair_sub {W : ℤ × ℤ → ℤ} {N : ℤ × ℤ → ℤ × ℤ → ℤ}
    (h : IsWindingPair W N) (k : ℤ) : IsWindingPair (fun z => W z - k) N where
  up z := by have := h.up z; linarith
  right z := by have := h.right z; linarith
  antisymm := h.antisymm

/-- A vertex of the face with corner `c` has `c` among the four faces at it. -/
theorem threeColourFaceAux_exists_face {c w : ℤ × ℤ} (hw : w ∈ unitFace c) :
    ∃ i : Fin 4, face w i = c := by
  rw [mem_unitFace] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, by simp [face]⟩
  · exact ⟨2, by simp [face]⟩
  · exact ⟨3, by simp [face]⟩

/-- The three-colour argument, for a winding pair of the line taking the values `0` and `s`. -/
theorem threeColourFaceAux_core {ℓ : ℤ → ℤ × ℤ} (hℓ : IsLine squareLattice ℓ)
    (col : ℤ × ℤ → Fin 3) (S : Fin 3 → ℤ × ℤ → ℝ) (hcol : ∀ w, IsStrictColor S (col w) w)
    (hA : ∀ n : ℤ, n ≤ 0 → col (ℓ n) ≠ 1) (hB : ∀ n : ℤ, 1 ≤ n → col (ℓ n) ≠ 0)
    (hAt : ∃ K : ℤ, ∀ n : ℤ, n ≤ -K → col (ℓ n) = 0)
    (hBt : ∃ K : ℤ, ∀ n : ℤ, K ≤ n → col (ℓ n) = 1)
    (hd : col (ℓ 0) = 2 ∨ col (ℓ 1) = 2)
    (V : ℤ × ℤ → Prop) (hfin : {z : ℤ × ℤ | V z ∧ col z = 2}.Finite)
    (W' : ℤ × ℤ → ℤ) (s : ℤ) (hWN : IsWindingPair W' (lineNet ℓ))
    (hvals : ∀ c, W' c = 0 ∨ W' c = s)
    (hside : ∀ w : ℤ × ℤ, w ∉ Set.range ℓ → ∀ i : Fin 4, W' (face w i) = s → V w) :
    ∃ c : ℤ × ℤ, HasThreeStrictColors S (unitFace c) := by
  classical
  obtain ⟨U, hU⟩ : ∃ U : Set (ℤ × ℤ), U = {z | V z} ∪ Set.range ℓ := ⟨_, rfl⟩
  have hUV : ∀ z, V z → z ∈ U := fun z hz => by rw [hU]; exact Or.inl hz
  have hUℓ : ∀ n, ℓ n ∈ U := fun n => by rw [hU]; exact Or.inr ⟨n, rfl⟩
  have hUcases : ∀ z, z ∈ U → V z ∨ z ∈ Set.range ℓ := fun z hz => by
    rw [hU] at hz; exact hz
  have hD : {z : ℤ × ℤ | z ∈ U ∧ col z = 2}.Finite := by
    have hline : {n : ℤ | col (ℓ n) = 2}.Finite := by
      obtain ⟨K1, hK1⟩ := hAt
      obtain ⟨K2, hK2⟩ := hBt
      refine (Set.finite_Ioo (-K1) K2).subset fun n hn => ?_
      have hn : col (ℓ n) = 2 := hn
      refine ⟨?_, ?_⟩
      · by_contra h
        have := hK1 n (not_lt.1 h)
        rw [this] at hn
        exact absurd hn (by decide)
      · by_contra h
        have := hK2 n (not_lt.1 h)
        rw [this] at hn
        exact absurd hn (by decide)
    refine (hfin.union (hline.image ℓ)).subset fun z hz => ?_
    obtain ⟨hzU, hz2⟩ := hz
    rcases hUcases z hzU with hzV | ⟨n, rfl⟩
    · exact Or.inl ⟨hzV, hz2⟩
    · exact Or.inr ⟨n, hz2, rfl⟩
  have hιfin := threeColourFaceIota_finite U col hD
  have hgreen := two_mul_finsum_windingFace_boundary W' (lineNet ℓ) hWN
    (threeColourFaceIota U col) (threeColourFaceIota_antisymm U col)
    (threeColourFaceIota_adj U col) hιfin
  rw [threeColourFaceAux_lineNet_sum hℓ (threeColourFaceIota U col)
    (threeColourFaceIota_antisymm U col) hιfin] at hgreen
  have hline : ∑ᶠ n : ℤ, threeColourFaceIota U col (ℓ n) (ℓ (n + 1)) = 1 := by
    refine Eq.trans (finsum_congr fun n => ?_)
      (finsum_lineTransition_eq_one ℓ col hA hB hAt hBt hd)
    exact threeColourFaceIota_of_mem U col (hℓ.adj n) (hUℓ n) (hUℓ (n + 1))
  rw [hline] at hgreen
  have hsum : ∑ᶠ c : ℤ × ℤ, W' c * (((unitFace c).zip ((unitFace c).rotate 1)).map
      fun q => threeColourFaceIota U col q.1 q.2).sum = 1 := by
    linarith
  have hex : ∃ c : ℤ × ℤ, W' c * (((unitFace c).zip ((unitFace c).rotate 1)).map
      fun q => threeColourFaceIota U col q.1 q.2).sum ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [finsum_eq_zero_of_forall_eq_zero hcon] at hsum
    exact zero_ne_one hsum
  obtain ⟨c, hc⟩ := hex
  have hWc : W' c = s := (hvals c).resolve_left (left_ne_zero_of_mul hc)
  have hBc := right_ne_zero_of_mul hc
  have hall : ∀ w ∈ unitFace c, w ∈ U := by
    intro w hw
    by_cases hwℓ : w ∈ Set.range ℓ
    · obtain ⟨n, rfl⟩ := hwℓ
      exact hUℓ n
    · apply hUV
      obtain ⟨i, hi⟩ := threeColourFaceAux_exists_face hw
      exact hside w hwℓ i (by rw [hi]; exact hWc)
  rw [threeColourFaceIota_boundary U col c hall] at hBc
  obtain ⟨⟨h01, h12⟩, hmiss⟩ := signedTransitions_balance col (unitFace c)
  have h20 : signedTransitions col 2 0 (unitFace c) ≠ 0 := by
    rw [signedTransitions_swap col 0 2]
    exact neg_ne_zero.2 hBc
  have h01ne : signedTransitions col 0 1 (unitFace c) ≠ 0 := by
    rw [h01, h12]
    exact h20
  refine ⟨c, fun i => ?_⟩
  obtain ⟨w, hw, hwi⟩ : ∃ w ∈ unitFace c, col w = i := by
    by_contra hn
    push Not at hn
    exact h01ne (hmiss i hn)
  exact ⟨w, hw, by rw [← hwi]; exact hcol w⟩

/-- **A face with three strict colours**, the argument (see
`exists_face_hasThreeStrictColors_of_finite`). -/
theorem threeColourFaceAux_main (ω : Config) (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {Rm Rp : ℕ → ℤ × ℤ} (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x) (hne : Rm ≠ Rp)
    (S : Fin 3 → ℤ × ℤ → ℝ) (col : ℤ × ℤ → Fin 3) (hcol : ∀ w, IsStrictColor S (col w) w)
    (hA : ∀ n : ℤ, n ≤ 0 → col (lineOfRays Rm Rp n) ≠ 1)
    (hB : ∀ n : ℤ, 1 ≤ n → col (lineOfRays Rm Rp n) ≠ 0)
    (hAt : ∃ K : ℤ, ∀ n : ℤ, n ≤ -K → col (lineOfRays Rm Rp n) = 0)
    (hBt : ∃ K : ℤ, ∀ n : ℤ, K ≤ n → col (lineOfRays Rm Rp n) = 1)
    (hd : col (lineOfRays Rm Rp 0) = 2 ∨ col (lineOfRays Rm Rp 1) = 2)
    (V : ℤ × ℤ → Prop)
    (hV : (∀ z, V z ↔ IsRightOf (lineOfRays Rm Rp) z) ∨
      (∀ z, V z ↔ IsLeftOf (lineOfRays Rm Rp) z))
    (hfin : {z : ℤ × ℤ | V z ∧ col z = 2}.Finite) :
    ∃ c : ℤ × ℤ, HasThreeStrictColors S (unitFace c) := by
  obtain ⟨W, v, hWN, hvals, hside⟩ := exists_windingPair_lineOfRays ω hω hRm hRp hne
  have hℓ : IsLine squareLattice (lineOfRays Rm Rp) :=
    isLine_lineOfRays (Glue.isRay_planar hω.1 hRm.2) (Glue.isRay_planar hω.1 hRp.2)
      (hRm.1.trans hRp.1.symm) (Glue.treeLike_of_mem_rays hω.2.2 hRm hRp) hne
  rcases hV with hV | hV
  · refine threeColourFaceAux_core hℓ col S hcol hA hB hAt hBt hd V hfin (fun c => W c - v) (-1)
      (threeColourFaceAux_isWindingPair_sub hWN v) ?_ ?_
    · intro c
      rcases hvals c with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · intro w hw i h
      rcases isLeftOf_or_isRightOf hℓ hw with hl | hr
      · have := (hside w hw i).1 hl
        omega
      · exact (hV w).2 hr
  · refine threeColourFaceAux_core hℓ col S hcol hA hB hAt hBt hd V hfin (fun c => W c - (v - 1)) 1
      (threeColourFaceAux_isWindingPair_sub hWN (v - 1)) ?_ ?_
    · intro c
      rcases hvals c with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    · intro w hw i h
      rcases isLeftOf_or_isRightOf hℓ hw with hl | hr
      · exact (hV w).2 hl
      · have := (hside w hw i).2 hr
        omega

end AhlbergHoffman.A2.Faces
