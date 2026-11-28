/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Access.Sparse
public import AhlbergHoffman.Strict.R415.Geometry.Halo
public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Bad
import Mathlib.Tactic

/-! # The retained centers form a thin sequence

The cut positions `x i` are in the `(A,B)` frame coordinates of the scaled walk; the
site of a piece is the unit cell `siteOf (x i) = (⌊x i 0⌋, ⌊x i 1⌋)` of access's
lattice. `eCoord E a w = (E⁻¹ w) a` are the coordinates in the basis of the boundary
generators of the outer cone (the columns of the plan's thin-shape matrix `E`).

The lemmas below are steps of the following argument. If every non-bad piece advances by at
least `κK` in both `E`-coordinates, every piece moves by at most `CK`, the halo density
satisfies `(C+κ)θ ≤ κ/2` on every interval containing a retained piece, and the endpoints lie
in the stated boxes, then the chronological list of the sites of the retained pieces is
a thin sequence for `(E, H, c, m₀, N, δ)`: all-pairs `E`-order up to `H`, thin box,
multiplicity at most `m₀`, and a visiting tour of length at most `c(N+1)`
(`P4.IsThinSequence`, i.e. `Access.IsSelectedList` on the sites). Only the interval
density is used, so every halo removal set qualifies. The progress over an interval is
`interval_progress` and the tour bound is `latticeVisitLength_le`; the argument is carried out
for the extraction in the modules `Closure.Proofs.PilotRecords.Thin` and
`Closure.Proofs.PilotRecords.Multiplicity`.
-/

@[expose] public noncomputable section

open Finset Matrix
open scoped Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Extraction

/-- Coordinates in the basis of the columns of `E`. -/
def eCoord (E : P4.PlaneMatrix) (a : Fin 2) (w : Fin 2 → ℝ) : ℝ := (E⁻¹ *ᵥ w) a

theorem eCoord_sub (E : P4.PlaneMatrix) (a : Fin 2) (v w : Fin 2 → ℝ) :
    eCoord E a (v - w) = eCoord E a v - eCoord E a w := by
  unfold eCoord; rw [mulVec_sub]; rfl

/-- The sum of the absolute values of the entries of a matrix. -/
def matAbsSum (M : P4.PlaneMatrix) : ℝ := ∑ i, ∑ j, |M i j|

theorem matAbsSum_nonneg (M : P4.PlaneMatrix) : 0 ≤ matAbsSum M :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

theorem abs_mulVec_apply_le (M : P4.PlaneMatrix) (w : Fin 2 → ℝ) (a : Fin 2) :
    |(M *ᵥ w) a| ≤ matAbsSum M * ‖w‖ := by
  rw [mulVec, dotProduct]
  calc |∑ j, M a j * w j| ≤ ∑ j, |M a j * w j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |M a j| * ‖w‖ := sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w j) (abs_nonneg _)
    _ = (∑ j, |M a j|) * ‖w‖ := (sum_mul _ _ _).symm
    _ ≤ matAbsSum M * ‖w‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact single_le_sum (f := fun i => ∑ j, |M i j|) (fun i _ => sum_nonneg fun _ _ =>
          abs_nonneg _) (mem_univ a)

/-- A vector is controlled by its `E`-coordinates. -/
theorem norm_le_matAbsSum_eCoord {E : P4.PlaneMatrix} (hE : E * E⁻¹ = 1) (w : Fin 2 → ℝ) :
    ‖w‖ ≤ matAbsSum E * (|eCoord E 0 w| + |eCoord E 1 w|) := by
  have hw : w = E *ᵥ (E⁻¹ *ᵥ w) := by rw [mulVec_mulVec, hE, one_mulVec]
  have hM := matAbsSum_nonneg E
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  rw [Real.norm_eq_abs]
  conv_lhs => rw [hw]
  rw [mulVec, dotProduct, Fin.sum_univ_two]
  have h0 : |E k 0| ≤ matAbsSum E := (single_le_sum (f := fun j => |E k j|)
    (fun _ _ => abs_nonneg _) (mem_univ 0)).trans (single_le_sum (f := fun i => ∑ j, |E i j|)
      (fun i _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ k))
  have h1 : |E k 1| ≤ matAbsSum E := (single_le_sum (f := fun j => |E k j|)
    (fun _ _ => abs_nonneg _) (mem_univ 1)).trans (single_le_sum (f := fun i => ∑ j, |E i j|)
      (fun i _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ k))
  calc |E k 0 * (E⁻¹ *ᵥ w) 0 + E k 1 * (E⁻¹ *ᵥ w) 1|
      ≤ |E k 0| * |eCoord E 0 w| + |E k 1| * |eCoord E 1 w| := by
        unfold eCoord; rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ matAbsSum E * |eCoord E 0 w| + matAbsSum E * |eCoord E 1 w| :=
        add_le_add (mul_le_mul_of_nonneg_right h0 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
    _ = _ := by ring

/-- The unit cell of access's site lattice containing a point. -/
def siteOf (w : Fin 2 → ℝ) : Access.Site := Access.siteOfInt fun k => ⌊w k⌋

theorem norm_siteOf_sub_le (w : Fin 2 → ℝ) : ‖((siteOf w : Access.Site) : Fin 2 → ℝ) - w‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
  rw [siteOf, Access.coe_siteOfInt, Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor
  · linarith [Int.lt_floor_add_one (w k)]
  · linarith [Int.floor_le (w k)]

theorem sum_Ico_sub_eq (v : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j) :
    (∑ k ∈ Ico i j, (v (k + 1) - v k)) = v j - v i := by
  rw [sum_Ico_eq_sub _ hij, sum_range_sub, sum_range_sub]; ring

/-- **Progress over an interval of bounded bad density.** -/
theorem interval_progress (B : Finset ℕ) (v : ℕ → ℝ) {κ C K θ : ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hK : 0 ≤ K) {i j : ℕ} (hij : i ≤ j)
    (hgood : ∀ k ∈ Ico i j, k ∉ B → κ * K ≤ v (k + 1) - v k)
    (hbad : ∀ k ∈ Ico i j, -C * K ≤ v (k + 1) - v k)
    (hdens : ((Ico i j ∩ B).card : ℝ) ≤ θ * (Ico i j).card) (hθ : (C + κ) * θ ≤ κ / 2) :
    κ * K * ((j - i : ℕ) : ℝ) / 2 ≤ v j - v i := by
  have h := Geometry.increment_sum_lower_bound (Ico i j) B (fun k => v (k + 1) - v k) hκ hC hK
    hgood hbad hdens hθ
  rw [sum_Ico_sub_eq v hij, Nat.card_Ico] at h
  exact h

/-- A relation between each element of a list and its predecessor (the first element
and a start point). -/
def ConsecOK {α : Type*} (R : α → α → Prop) : α → List α → Prop
  | _, [] => True
  | u, w :: l => R u w ∧ ConsecOK R w l

theorem consecOK_of_pairwise {α : Type*} {R : α → α → Prop} :
    ∀ (l : List α) (start : α), (∀ w ∈ l, R start w) → l.Pairwise R → ConsecOK R start l
  | [], _, _, _ => trivial
  | w :: l, _, hs, hp => ⟨hs w List.mem_cons_self,
      consecOK_of_pairwise l w (fun v hv => (List.pairwise_cons.1 hp).1 v hv)
        (List.pairwise_cons.1 hp).2⟩

/-- Along a list whose consecutive `E`-coordinate increments are at least `-D`, the
visit length is at most `matAbsSum E` times the final coordinates plus `4D` per step. -/
theorem latticeVisitLength_le {E : P4.PlaneMatrix} (hE : E * E⁻¹ = 1) {D : ℝ} (hD : 0 ≤ D) :
    ∀ (l : List Access.Site) (start : Access.Site),
      ConsecOK (fun u w : Access.Site => ∀ a, -D ≤ eCoord E a ((w : Fin 2 → ℝ) - u)) start l →
      P4.latticeVisitLength start l ≤ matAbsSum E *
        ((eCoord E 0 ((l.getLastD start : Access.Site) : Fin 2 → ℝ) -
            eCoord E 0 (start : Fin 2 → ℝ)) +
          (eCoord E 1 ((l.getLastD start : Access.Site) : Fin 2 → ℝ) -
            eCoord E 1 (start : Fin 2 → ℝ)) + 4 * D * l.length)
  | [], start, _ => by simp [P4.latticeVisitLength]
  | w :: l, start, h => by
    obtain ⟨hw, hl⟩ := h
    have ih := latticeVisitLength_le hE hD l w hl
    have hM := matAbsSum_nonneg E
    have hstep : ‖(w : Fin 2 → ℝ) - start‖ ≤ matAbsSum E *
        (eCoord E 0 ((w : Fin 2 → ℝ) - start) + eCoord E 1 ((w : Fin 2 → ℝ) - start) + 4 * D) := by
      refine (norm_le_matAbsSum_eCoord hE _).trans (mul_le_mul_of_nonneg_left ?_ hM)
      have h0 := hw 0
      have h1 := hw 1
      have a0 : |eCoord E 0 ((w : Fin 2 → ℝ) - start)| ≤
          eCoord E 0 ((w : Fin 2 → ℝ) - start) + 2 * D := by
        rcases abs_cases (eCoord E 0 ((w : Fin 2 → ℝ) - start)) with ⟨e, _⟩ | ⟨e, _⟩ <;>
          rw [e] <;> linarith
      have a1 : |eCoord E 1 ((w : Fin 2 → ℝ) - start)| ≤
          eCoord E 1 ((w : Fin 2 → ℝ) - start) + 2 * D := by
        rcases abs_cases (eCoord E 1 ((w : Fin 2 → ℝ) - start)) with ⟨e, _⟩ | ⟨e, _⟩ <;>
          rw [e] <;> linarith
      linarith
    have hlast : (w :: l).getLastD start = l.getLastD w := by
      cases l <;> simp [List.getLastD]
    simp only [P4.latticeVisitLength, hlast, List.length_cons]
    rw [eCoord_sub, eCoord_sub] at hstep
    push_cast
    nlinarith

theorem abs_eCoord_le (E : P4.PlaneMatrix) (a : Fin 2) (w : Fin 2 → ℝ) :
    |eCoord E a w| ≤ matAbsSum E⁻¹ * ‖w‖ := abs_mulVec_apply_le E⁻¹ w a

theorem eCoord_zero (E : P4.PlaneMatrix) (a : Fin 2) : eCoord E a 0 = 0 := by
  simp [eCoord]

theorem getLastD_mem {α : Type*} {l : List α} (h : l ≠ []) (d : α) : l.getLastD d ∈ l := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h]
  exact List.getLast_mem h

/-- If the elements of a finite set of naturals with the same image lie in windows of
length `m`, every value occurs at most `m` times along the sorted list. -/
theorem count_map_sort_le {β : Type*} [BEq β] [LawfulBEq β] (s : Finset ℕ) (f : ℕ → β) (b : β)
    {m : ℕ} (hm : 0 < m) (h : ∀ i ∈ s, ∀ j ∈ s, f i = b → f j = b → i < j → j < i + m) :
    ((s.sort (· ≤ ·)).map f).count b ≤ m := by
  classical
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  set L := (s.sort (· ≤ ·)).filter ((· == b) ∘ f) with hL
  have hnd : L.Nodup := (Finset.sort_nodup s _).filter _
  have hmem : ∀ i ∈ L.toFinset, i ∈ s ∧ f i = b := by
    intro i hi
    rw [List.mem_toFinset, hL, List.mem_filter, Finset.mem_sort] at hi
    exact ⟨hi.1, by simpa using hi.2⟩
  rw [← List.toFinset_card_of_nodup hnd]
  by_cases hne : L.toFinset.Nonempty
  · have hi₀ := Finset.min'_mem _ hne
    have hsub : L.toFinset ⊆ Finset.Ico (L.toFinset.min' hne) (L.toFinset.min' hne + m) := by
      intro j hj
      have hle : L.toFinset.min' hne ≤ j := Finset.min'_le _ _ hj
      rw [Finset.mem_Ico]
      refine ⟨hle, ?_⟩
      rcases hle.lt_or_eq with hlt | heq
      · exact h _ (hmem _ hi₀).1 j (hmem _ hj).1 (hmem _ hi₀).2 (hmem _ hj).2 hlt
      · omega
    exact (Finset.card_le_card hsub).trans (by simp)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty]
    exact Nat.zero_le _

section Cuts

variable {φ : Plane ≃L[ℝ] (Fin 2 → ℝ)} {n : ℝ} {z : ℤ × ℤ} {γ : grid.Walk 0 z} {K H : ℝ}
  {N : ℕ}

end Cuts

end AhlbergHoffman.Strict.R415.Recipes.Extraction
