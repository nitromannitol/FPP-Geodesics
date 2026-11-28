/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.Counting
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! # Finite families of rows with bounded total variation -/

@[expose] public noncomputable section

open Finset

namespace AhlbergHoffman.Strict.R415.P4

def integerTuples (n V : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset (fun _ : Fin n => Icc (-(V : ℤ)) V)).filter
    (fun v => ∑ i, (v i).natAbs ≤ V)

theorem mem_integerTuples {n V : ℕ} (v : Fin n → ℤ) :
    v ∈ integerTuples n V ↔ ∑ i, (v i).natAbs ≤ V := by
  classical
  refine ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨?_, h⟩⟩
  apply Fintype.mem_piFinset.2
  intro i
  apply mem_Icc.2
  apply abs_le.1
  rw [← Int.natCast_natAbs]
  exact_mod_cast (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h

def rowFromIncrements {n : ℕ} (a : ℤ) (v : Fin n → ℤ) : Fin (n + 1) → ℤ :=
  fun i => a + Fin.partialSum v i

def rowIncrements {n : ℕ} (f : Fin (n + 1) → ℤ) : Fin n → ℤ :=
  fun i => f i.succ - f i.castSucc

theorem rowFromIncrements_left_inv {n : ℕ} (f : Fin (n + 1) → ℤ) :
    rowFromIncrements (f 0) (rowIncrements f) = f := by
  funext i
  induction i using Fin.induction with
  | zero => simp only [rowFromIncrements, Fin.partialSum_zero, add_zero]
  | succ i ih =>
    simp only [rowFromIncrements, rowIncrements, Fin.partialSum_succ] at ih ⊢
    omega

theorem rowFromIncrements_zero {n : ℕ} (a : ℤ) (v : Fin n → ℤ) :
    rowFromIncrements a v 0 = a := by simp only [rowFromIncrements, Fin.partialSum_zero, add_zero]

theorem rowIncrements_right_inv {n : ℕ} (a : ℤ) (v : Fin n → ℤ) :
    rowIncrements (rowFromIncrements a v) = v := by
  funext i
  simp only [rowIncrements, rowFromIncrements, Fin.partialSum_succ]
  abel

def rowFamily (n D V : ℕ) : Finset (Fin (n + 1) → ℤ) :=
  ((Icc (-(D : ℤ)) D).product (integerTuples n V)).image
    (fun p => rowFromIncrements p.1 p.2)

theorem mem_rowFamily {n D V : ℕ} (f : Fin (n + 1) → ℤ) :
    f ∈ rowFamily n D V ↔ |f 0| ≤ (D : ℤ) ∧ ∑ i, (rowIncrements f i).natAbs ≤ V := by
  classical
  constructor
  · rintro hf
    obtain ⟨⟨a, v⟩, hp, rfl⟩ := mem_image.1 hf
    obtain ⟨ha, hv⟩ := mem_product.1 hp
    rw [rowFromIncrements_zero, rowIncrements_right_inv]
    exact ⟨abs_le.2 (mem_Icc.1 ha), (mem_integerTuples _).1 hv⟩
  · rintro ⟨ha, hv⟩
    exact mem_image.2 ⟨(f 0, rowIncrements f),
      mem_product.2 ⟨mem_Icc.2 (abs_le.1 ha), (mem_integerTuples _).2 hv⟩,
      rowFromIncrements_left_inv f⟩

/-- Weighted counting replaces stars and bars without weakening the eventual
small exponential rate. -/
theorem rowFamily_card_mul_pow_le (n D V : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ((rowFamily n D V).card : ℝ) * r ^ V ≤
      (2 * D + 1) * ((1 + r) / (1 - r)) ^ n := by
  have hcard : (rowFamily n D V).card ≤ (2 * D + 1) * (integerTuples n V).card := by
    calc (rowFamily n D V).card ≤ _ := card_image_le
      _ = _ := by
        have hp := Finset.card_product (Icc (-(D : ℤ)) D) (integerTuples n V)
        change ((Icc (-(D : ℤ)) D).product (integerTuples n V)).card = _ at hp ⊢
        rw [hp, Int.card_Icc]
        congr 1
        omega
  have hc := int_tuples_card_mul_pow_le (integerTuples n V) hr0 hr1
    (fun v hv => (mem_integerTuples v).1 hv)
  calc ((rowFamily n D V).card : ℝ) * r ^ V
      ≤ ((2 * D + 1) * (integerTuples n V).card : ℕ) * r ^ V :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg hr0.le _)
    _ = (2 * D + 1 : ℝ) * ((integerTuples n V).card * r ^ V) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

end AhlbergHoffman.Strict.R415.P4
