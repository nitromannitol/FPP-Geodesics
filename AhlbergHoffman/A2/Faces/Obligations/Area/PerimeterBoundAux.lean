/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Obligations.Area.InteriorCancel
public import AhlbergHoffman.A2.Faces.Obligations.Area.FiniteIdentity
public import AhlbergHoffman.A2.Faces.Obligations.Area.BondBound

/-!
# Auxiliary steps for the perimeter bound

Part II, Section 5.2. The deterministic part of the comparison with a walk on one column,
for one fixed finite family of potentials:

* cyclic sums over a list as sums over `Fin`;
* the list sums over the faces of `Q_N` add up to the list sum over the perimeter, a face in signed axes has the
  list sums of a unit face;
* `perimBound_abstract`: for a cyclic family of potentials that are `T`-Lipschitz, with bounded range and
  variation on every step, the closed integrals over a closed walk are bounded by the sum over the steps of
  `(R + 2 S) 4 S`, once the walk on the projection integrates to zero.
-/

@[expose] public section

namespace AhlbergHoffman.A2.Faces

open AhlbergHoffman.A2

/-- The sum over the cyclic pairs of the image of a list is a sum over `Fin`. -/
theorem perimBound_sum_zip_rotate_map {α β : Type*} (l : List α) (f : α → β) (φ : β → β → ℝ) :
    (((l.map f).zip ((l.map f).rotate 1)).map fun p => φ p.1 p.2).sum =
      ∑ i : Fin l.length, φ (f (l.get i)) (f (l.get (finRotate l.length i))) := by
  rw [← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  rcases l with _ | ⟨x, t⟩
  · simp at h2
  · simp only [List.getElem_map, List.getElem_zip, List.getElem_rotate, List.getElem_ofFn,
      List.length_cons, List.length_map, List.get_eq_getElem]
    congr 3
    simp only [finRotate_apply, Fin.val_add_one]
    have hk : k < t.length + 1 := by simpa using h2
    split_ifs with h
    · have : k = t.length := by simpa [Fin.ext_iff] using h
      subst this
      simp
    · have : k ≠ t.length := fun hh => h (by simp [Fin.ext_iff, hh])
      rw [Nat.mod_eq_of_lt (by omega)]

/-- The sum over the cyclic pairs of a list is a sum over `Fin`. -/
theorem perimBound_sum_zip_rotate {α : Type*} (l : List α) (φ : α → α → ℝ) :
    ((l.zip (l.rotate 1)).map fun p => φ p.1 p.2).sum =
      ∑ i : Fin l.length, φ (l.get i) (l.get (finRotate l.length i)) := by
  simpa using perimBound_sum_zip_rotate_map l id φ

/-- The list sum of the potentials `B_i(0, ·)` of a list of members, as a cyclic sum over `Fin`. -/
theorem perimBound_listSum_eq (ω : Config) {ι : Type*} (L : List ι)
    (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ) (W : List (ℤ × ℤ)) :
    listSum ω (L.map fun i => B i 0) W =
      ∑ i : Fin L.length,
        loopIntegral ω (B (L.get i) 0) (B (L.get (finRotate L.length i)) 0) W := by
  unfold listSum
  exact perimBound_sum_zip_rotate_map L (fun i => B i 0) (fun f g => loopIntegral ω f g W)

/-- Exchanging a finite sum with the sum over a list. -/
theorem perimBound_finset_sum_list_sum {α β : Type*} (s : Finset β) (ps : List α) (g : α → β → ℝ) :
    ∑ b ∈ s, (ps.map fun a => g a b).sum = (ps.map fun a => ∑ b ∈ s, g a b).sum := by
  induction ps with
  | nil => simp
  | cons a ps ih => simp [Finset.sum_add_distrib, ih]

/-- The list sums over the faces of `Q_N` add up to the list sum over the perimeter. -/
theorem perimBound_sum_listSum_axisFace (ω : Config) (fs : List (ℤ × ℤ → ℝ)) (a : ℤ × ℤ)
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) (N : ℕ) :
    ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        listSum ω fs (axisFace a ((j : ℤ) • a + (k : ℤ) • rotZ a)) =
      listSum ω fs (squarePerimeter a N) := by
  unfold listSum
  simp_rw [perimBound_finset_sum_list_sum]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  exact sum_loopIntegral_axisFace ω p.1 p.2 a ha N

/-- Rotating a closed list of four vertices does not change the closed integral. -/
theorem perimBound_loopIntegral_rotate (ω : Config) (f g : ℤ × ℤ → ℝ) (p q r s : ℤ × ℤ) :
    loopIntegral ω f g [q, r, s, p] = loopIntegral ω f g [p, q, r, s] := by
  simp [loopIntegral, List.rotate]
  ring

/-- Rotating a closed list of four vertices does not change the list sum. -/
theorem perimBound_listSum_rotate (ω : Config) (fs : List (ℤ × ℤ → ℝ)) (p q r s : ℤ × ℤ) :
    listSum ω fs [q, r, s, p] = listSum ω fs [p, q, r, s] := by
  simp only [listSum, perimBound_loopIntegral_rotate]

/-- A face in the signed axes `a`, `Rot a` has the list sums of the unit face at its lower left corner. -/
theorem perimBound_exists_unitFace (a : ℤ × ℤ)
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) (c : ℤ × ℤ) :
    ∃ c' : ℤ × ℤ, ∀ (ω : Config) (fs : List (ℤ × ℤ → ℝ)),
      listSum ω fs (axisFace a c) = listSum ω fs (unitFace c') := by
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨c, fun _ _ => rfl⟩
  · refine ⟨c + (-1, -1), fun ω fs => ?_⟩
    have h1 : axisFace (-1, 0) c =
        [c + (-1, -1) + (1, 1), c + (-1, -1) + (0, 1), c + (-1, -1), c + (-1, -1) + (1, 0)] := by
      simp only [axisFace, rotZ, List.cons.injEq, and_true, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
      omega
    rw [h1, unitFace_eq, perimBound_listSum_rotate, perimBound_listSum_rotate]
  · refine ⟨c + (-1, 0), fun ω fs => ?_⟩
    have h1 : axisFace (0, 1) c =
        [c + (-1, 0) + (1, 0), c + (-1, 0) + (1, 1), c + (-1, 0) + (0, 1), c + (-1, 0)] := by
      simp only [axisFace, rotZ, List.cons.injEq, and_true, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
      omega
    rw [h1, unitFace_eq, perimBound_listSum_rotate]
  · refine ⟨c + (0, -1), fun ω fs => ?_⟩
    have h1 : axisFace (0, -1) c =
        [c + (0, -1) + (0, 1), c + (0, -1), c + (0, -1) + (1, 0), c + (0, -1) + (1, 1)] := by
      simp only [axisFace, rotZ, List.cons.injEq, and_true, true_and, Prod.ext_iff, Prod.fst_add,
        Prod.snd_add]
      omega
    rw [h1, unitFace_eq, perimBound_listSum_rotate, perimBound_listSum_rotate,
      perimBound_listSum_rotate]

/-- **The comparison on one list of potentials.** For a cyclic family `F` of potentials that are `T`-Lipschitz,
a closed walk `P` and a map `π` such that the walk `π P` has vanishing cyclic closed integrals, if the range
(`R x y`) and the cyclic variation (at most `4 T(x, y)`) are bounded on every pair, the sum of the closed
integrals over `P` is at most the sum over the steps of `(R + 2 S)(4 S)`, `S = T(x, y) + T(π x, π y)`. -/
theorem perimBound_abstract (ω : Config) {m : ℕ} (hm : 0 < m) (F : Fin m → ℤ × ℤ → ℝ)
    (P : List (ℤ × ℤ)) (π : ℤ × ℤ → ℤ × ℤ)
    (hF : ∀ i x y, |F i x - F i y| ≤ (passageTime ω x y : ℝ))
    (hwalk : ∀ i, loopIntegral ω (F i) (F (finRotate m i)) (P.map π) = 0)
    (R : ℤ × ℤ → ℤ × ℤ → ℝ) (hR : ∀ x y i j, (F i x - F i y) - (F j x - F j y) ≤ R x y)
    (hV : ∀ x y, ∑ i : Fin m,
      |(F (finRotate m i) y - F (finRotate m i) x) - (F i y - F i x)| ≤
        4 * (passageTime ω x y : ℝ)) :
    ∑ i : Fin m, loopIntegral ω (F i) (F (finRotate m i)) P ≤
      ((P.zip (P.rotate 1)).map fun p =>
        (R p.1 (π p.1) + 2 * ((passageTime ω p.1 p.2 : ℝ) +
            (passageTime ω (π p.1) (π p.2) : ℝ))) *
          (4 * ((passageTime ω p.1 p.2 : ℝ) + (passageTime ω (π p.1) (π p.2) : ℝ)))).sum := by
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
  refine (abs_sum_integral_bond_le ω hm F p.1 p.2 (π p.1) (π p.2)
    (fun i => ⟨hF i p.1 p.2, hF i (π p.1) (π p.2)⟩) (R p.1 (π p.1))
    (4 * (passageTime ω p.1 p.2 : ℝ)) (4 * (passageTime ω (π p.1) (π p.2) : ℝ))
    (hR p.1 (π p.1)) (hV p.1 p.2) (hV (π p.1) (π p.2))).trans (le_of_eq ?_)
  ring

end AhlbergHoffman.A2.Faces
