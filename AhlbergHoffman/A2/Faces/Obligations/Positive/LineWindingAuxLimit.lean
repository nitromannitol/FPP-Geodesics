/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Obligations.Positive.LineWindingAuxGeometry

public section

open Filter SimpleGraph

namespace AhlbergHoffman.A2.Faces

open AhlbergHoffman.Planar

/-- A finite-valued limit preserves the local winding equations. -/
theorem lineWinding_limit {ℓ : ℤ → ℤ × ℤ}
    {F : ℕ → ℤ × ℤ → ℤ} {N : ℕ → ℤ × ℤ → ℤ × ℤ → ℤ}
    (hP : ∀ n, IsWindingPair (F n) (N n))
    (hF : ∀ n z, F n z = 0 ∨ F n z = -1)
    (hN : ∀ z i, ∀ᶠ n in atTop, N n z (z + unitVec i) = lineNet ℓ z (z + unitVec i))
    (hzero : ∀ᶠ n in atTop, F n (leftFace (ℓ 0) (ℓ 1)) = 0) :
    ∃ W : ℤ × ℤ → ℤ, IsWindingPair W (lineNet ℓ) ∧
      (∀ z, W z = 0 ∨ W z = -1) ∧ W (leftFace (ℓ 0) (ℓ 1)) = 0 := by
  classical
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hex : ∀ z, ∃ v : ℤ, (v = 0 ∨ v = -1) ∧ ∀ᶠ n in U, F n z = v := by
    intro z
    have h : ∀ᶠ n in U, F n z = 0 ∨ F n z = -1 := Eventually.of_forall (fun n => hF n z)
    rcases Ultrafilter.eventually_or.mp h with h | h
    · exact ⟨0, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, h⟩
  choose W hvals hlim using hex
  refine ⟨W, ⟨?_, ?_, ?_⟩, hvals, ?_⟩
  · intro z
    have hnet := hU (hN (z + (1, 1)) 2)
    have he : z + (1, 1) + unitVec 2 = z + (0, 1) := by
      ext <;> simp [unitVec]
    rw [he] at hnet
    obtain ⟨n, hn₁, hn₂, hn₃⟩ := ((hlim z).and ((hlim (z + (0, 1))).and hnet)).exists
    rw [← hn₁, ← hn₂, (hP n).up, hn₃]
  · intro z
    have hnet := hU (hN (z + (1, 0)) 1)
    have he : z + (1, 0) + unitVec 1 = z + (1, 1) := by
      ext <;> simp [unitVec]
    rw [he] at hnet
    obtain ⟨n, hn₁, hn₂, hn₃⟩ := ((hlim z).and ((hlim (z + (1, 0))).and hnet)).exists
    rw [← hn₁, ← hn₂, (hP n).right, hn₃]
  · intro x y
    unfold lineNet
    calc
      _ = ∑ᶠ n, -stepNet y x (ℓ n) (ℓ (n + 1)) :=
        finsum_congr (fun n => stepNet_swap y x (ℓ n) (ℓ (n + 1)))
      _ = _ := finsum_neg_distrib _
  · obtain ⟨n, hn, hn'⟩ := ((hlim _).and (hU hzero)).exists
    exact hn.symm.trans hn'

/-- A winding pair has a constant value on the faces immediately left of a simple line. -/
theorem lineWinding_left_const {ℓ : ℤ → ℤ × ℤ} (hℓ : IsLine squareLattice ℓ)
    {W : ℤ × ℤ → ℤ} (hW : IsWindingPair W (lineNet ℓ)) (n : ℤ) :
    W (leftFace (ℓ n) (ℓ (n + 1))) = W (leftFace (ℓ 0) (ℓ 1)) := by
  have hs : ∀ n : ℤ, W (leftFace (ℓ n) (ℓ (n + 1))) =
      W (leftFace (ℓ (n + 1)) (ℓ (n + 1 + 1))) := by
    intro n
    have hne : dirIndex (ℓ n - ℓ (n + 1)) ≠ dirIndex (ℓ (n + 1 + 1) - ℓ (n + 1)) := by
      intro h
      have e := eq_of_dirIndex_sub_eq (adj_pred_of_adj hℓ.adj (n + 1)) (hℓ.adj (n + 1))
        (by rw [add_sub_cancel_right]; exact h)
      rw [add_sub_cancel_right] at e
      have := hℓ.injective e
      omega
    refine hW.leftFace_eq_of_turn (hℓ.adj n) hne ?_
    intro i
    rw [lineNet_unitVec hℓ, add_sub_cancel_right]
  induction n using Int.induction_on with
  | zero => rfl
  | succ n ih => rw [← ih]; exact (hs n).symm
  | pred n ih =>
    rw [← ih, hs (-(n : ℤ) - 1)]
    congr 3 <;> ring

/-- The side clauses depend only on the winding equations and the left-face normalization. -/
theorem lineWinding_sides {ℓ : ℤ → ℤ × ℤ} (hℓ : IsLine squareLattice ℓ)
    {W : ℤ × ℤ → ℤ} (hW : IsWindingPair W (lineNet ℓ))
    (hzero : W (leftFace (ℓ 0) (ℓ 1)) = 0) (w : ℤ × ℤ)
    (hw : w ∉ Set.range ℓ) (i : Fin 4) :
    (IsLeftOf ℓ w → W (face w i) = 0) ∧
    (IsRightOf ℓ w → W (face w i) = -1) := by
  have hneighbor : ∀ {m : ℤ} {y : ℤ × ℤ}, squareLattice.Adj (ℓ m) y →
      y ∉ Set.range ℓ →
      W y = if CcwSBtw (ℓ (m + 1) - ℓ m) (y - ℓ m) (ℓ (m - 1) - ℓ m) then 0 else -1 := by
    intro m y hy hyℓ
    have hne : dirIndex (ℓ (m - 1) - ℓ m) ≠ dirIndex (ℓ (m + 1) - ℓ m) := by
      intro h
      have := hℓ.injective (eq_of_dirIndex_sub_eq (adj_pred_of_adj hℓ.adj m) (hℓ.adj m) h)
      omega
    rw [hW.neighbor_eq_of_turn (hℓ.adj m) hne (lineNet_unitVec hℓ m) hy
      (fun i => lineNet_eq_zero_of_notMem hyℓ _) (fun h => hyℓ ⟨m + 1, h.symm⟩),
      lineWinding_left_const hℓ hW, hzero]
    rfl
  rw [hW.face_eq_of_untouched (fun i => lineNet_eq_zero_of_notMem hw _) i]
  constructor
  · rintro ⟨n, y, ⟨h1, h2, h3⟩, p, hp⟩
    rw [hW.eq_of_walk p (fun v hv _ => lineNet_eq_zero_of_notMem (hp v hv) _),
      hneighbor h1 h2, ite_eq_left h3]
  · rintro ⟨n, y, ⟨h1, h2, h3⟩, p, hp⟩
    rw [hW.eq_of_walk p (fun v hv _ => lineNet_eq_zero_of_notMem (hp v hv) _),
      hneighbor h1 h2, ite_eq_right]
    intro h4
    exact not_sbtw_and_sbtw_fin4 _ _ _ ⟨h4, h3⟩

end AhlbergHoffman.A2.Faces
