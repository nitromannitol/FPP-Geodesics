/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Fin
public import AhlbergHoffman.A2.Core.Ends
import Mathlib.Tactic

/-!
# A finite cyclic variation estimate

For a cyclically indexed finite real sequence, exclusion of strict four-term
alternation at every level forces its values to rise from a minimum to a
maximum and then fall back to the minimum. The resulting cyclic variation is
bounded by twice the range.
-/

@[expose] public section

open Finset

namespace AhlbergHoffman.A2.PartA

/-- Every cyclic shift of the sequence has no strict low-high-low-high
four-term pattern. -/
def NoStrictFourAlternation {k : ℕ} (v : Fin k → ℝ) : Prop :=
  ∀ (p i j l m : Fin k) (s : ℝ), i < j → j < l → l < m →
    ¬ (v (finCycle p i) < s ∧ s < v (finCycle p j) ∧
      v (finCycle p l) < s ∧ s < v (finCycle p m))

/-- A counterclockwise ordering of an indexed family is preserved when its
indices are cyclically shifted once. -/
theorem endsCCW_finRotate_family {k : ℕ} {R : Fin k → ℕ → ℤ × ℤ}
    (hccw : ∀ i j l : Fin k, i < j → j < l → EndsCCW (R i) (R j) (R l))
    (i j l : Fin k) (hij : i < j) (hjl : j < l) :
    EndsCCW (R (finRotate k i)) (R (finRotate k j)) (R (finRotate k l)) := by
  cases k with
  | zero => exact i.elim0
  | succ n =>
    by_cases hl : l.val < n
    · have hi : i.val < n := by omega
      have hj : j.val < n := by omega
      have hri : finRotate (n + 1) i = ⟨i.val + 1, by omega⟩ := by
        simpa using finRotate_of_lt (n := n) hi
      have hrj : finRotate (n + 1) j = ⟨j.val + 1, by omega⟩ := by
        simpa using finRotate_of_lt (n := n) hj
      have hrl : finRotate (n + 1) l = ⟨l.val + 1, by omega⟩ := by
        simpa using finRotate_of_lt (n := n) hl
      rw [hri, hrj, hrl]
      apply hccw
      · exact Fin.lt_def.2 (by simp; omega)
      · exact Fin.lt_def.2 (by simp; omega)
    · have hlval : l.val = n := by omega
      have hl' : l = Fin.last n := by
        apply Fin.ext
        simpa using hlval
      have hi : i.val < n := by omega
      have hj : j.val < n := by omega
      have hri : finRotate (n + 1) i = ⟨i.val + 1, by omega⟩ := by
        simpa using finRotate_of_lt (n := n) hi
      have hrj : finRotate (n + 1) j = ⟨j.val + 1, by omega⟩ := by
        simpa using finRotate_of_lt (n := n) hj
      have hrl : finRotate (n + 1) l = 0 := by rw [hl', finRotate_last]
      rw [hri, hrj, hrl]
      have hbase : EndsCCW (R 0) (R ⟨i.val + 1, by omega⟩) (R ⟨j.val + 1, by omega⟩) :=
        hccw 0 ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
          (Fin.lt_def.2 (by simp)) (Fin.lt_def.2 (by simp; omega))
      exact hbase.rotate

/-- Every cyclic shift of an indexed family preserves its counterclockwise
order. -/
theorem endsCCW_finCycle_family {k : ℕ} {R : Fin k → ℕ → ℤ × ℤ}
    (hccw : ∀ i j l : Fin k, i < j → j < l → EndsCCW (R i) (R j) (R l))
    (p i j l : Fin k) (hij : i < j) (hjl : j < l) :
    EndsCCW (R (finCycle p i)) (R (finCycle p j)) (R (finCycle p l)) := by
  have hiter : ∀ m, ∀ i j l : Fin k, i < j → j < l →
      EndsCCW (R ((finRotate k)^[m] i)) (R ((finRotate k)^[m] j))
        (R ((finRotate k)^[m] l)) := by
    intro m
    induction m with
    | zero =>
      intro i j l hij hjl
      simpa using hccw i j l hij hjl
    | succ m ih =>
      intro i j l hij hjl
      exact endsCCW_finRotate_family (fun a b c hab hbc => ih a b c hab hbc)
        i j l hij hjl
  have h := hiter p.val i j l hij hjl
  simpa only [finCycle_eq_finRotate_iterate] using h

theorem sum_abs_finRotate_le_two_mul_range {k : ℕ} {v : Fin k → ℝ}
    (hno : NoStrictFourAlternation v) {lo hi : ℝ}
    (hlohi : lo ≤ hi) (hlo : ∀ i, lo ≤ v i) (hhi : ∀ i, v i ≤ hi) :
    ∑ i : Fin k, |v (finRotate k i) - v i| ≤ 2 * (hi - lo) := by
  cases k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr hlohi)
  | succ n =>
    obtain ⟨p, -, hpmax⟩ :=
      Finset.univ.exists_max_image (fun i : Fin (n + 1) => -v i)
        ⟨⟨0, by omega⟩, by simp⟩
    have hpmin : ∀ i : Fin (n + 1), v p ≤ v i := by
      intro i
      have h := hpmax i (by simp)
      linarith
    let w : Fin (n + 1) → ℝ := fun i => v (finCycle p i)
    have hwmin : ∀ i, w 0 ≤ w i := by
      intro i
      rw [show w 0 = v p by simp [w, finCycle_apply]]
      exact hpmin (finCycle p i)
    obtain ⟨q, -, hqmax⟩ :=
      Finset.univ.exists_max_image w ⟨⟨0, by omega⟩, by simp⟩
    have hwmax : ∀ i, w i ≤ w q := by
      intro i
      exact hqmax i (by simp)
    have hw0 : w 0 = v p := by simp [w, finCycle_apply]
    have hqrange : w q - w 0 ≤ hi - lo := by
      have hqhi : w q ≤ hi := hhi (finCycle p q)
      have h0lo : lo ≤ w 0 := by
        rw [hw0]
        exact hlo p
      linarith
    by_cases heq : w 0 = w q
    · have hall : ∀ i, w i = w 0 := by
        intro i
        apply le_antisymm
        · calc
            w i ≤ w q := hwmax i
            _ = w 0 := heq.symm
        · exact hwmin i
      have hshift : ∀ i, v (finRotate (n + 1) (finCycle p i)) =
          v (finCycle p (finRotate (n + 1) i)) := by
        intro i
        apply congrArg v
        simp only [finCycle_apply, finRotate_apply]
        exact add_right_comm i p 1
      calc
        ∑ i : Fin (n + 1), |v (finRotate (n + 1) i) - v i|
            = ∑ i : Fin (n + 1), |v (finRotate (n + 1) (finCycle p i)) -
                v (finCycle p i)| := by
                  symm
                  exact Equiv.sum_comp (finCycle p)
                    (fun i : Fin (n + 1) => |v (finRotate (n + 1) i) - v i|)
        _ = ∑ i : Fin (n + 1), |w (finRotate (n + 1) i) - w i| := by
              apply Finset.sum_congr rfl
              intro i hi
              change |v (finRotate (n + 1) (finCycle p i)) - v (finCycle p i)| =
                |v (finCycle p (finRotate (n + 1) i)) - v (finCycle p i)|
              rw [hshift i]
        _ = 0 := by
              apply Finset.sum_eq_zero
              intro i hi
              rw [hall (finRotate (n + 1) i), hall i]
              simp
        _ ≤ 2 * (hi - lo) := by nlinarith [hlohi]
    · have hwlt : w 0 < w q := lt_of_le_of_ne (hwmin q) heq
      have hqpos : 0 < q.val := by
        have hqne : q ≠ 0 := by
          intro h
          subst q
          exact (lt_irrefl (w 0)) hwlt
        exact Fin.pos_iff_ne_zero.mpr hqne
      let W : ℕ → ℝ := fun a => if ha : a ≤ n then w ⟨a, by omega⟩ else w 0
      have hWzero : W 0 = w 0 := by simp [W]
      have hWend : W (n + 1) = w 0 := by simp [W]
      have hW_of_le {a : ℕ} (ha : a ≤ n) : W a = w ⟨a, by omega⟩ := by
        simp [W, ha]
      have hinc : ∀ a, a < q.val → W a ≤ W (a + 1) := by
        intro a haq
        have haN : a ≤ n := by omega
        have habN : a + 1 ≤ n := by omega
        let i : Fin (n + 1) := ⟨a, by omega⟩
        let j : Fin (n + 1) := ⟨a + 1, by omega⟩
        have hWi : W a = w i := by simpa [i] using hW_of_le haN
        have hWj : W (a + 1) = w j := by simpa [j] using hW_of_le habN
        rw [hWi, hWj]
        by_cases ha0 : a = 0
        · subst a
          simpa [i] using hwmin j
        by_cases haj : a + 1 = q.val
        · have hjq : j = q := Fin.ext (by simpa [j] using haj)
          rw [hjq]
          exact hwmax i
        · have h0i : (0 : Fin (n + 1)) < i := Fin.lt_def.2 (by simp [i]; omega)
          have hij : i < j := Fin.lt_def.2 (by simp [i, j])
          have hjq : j < q := Fin.lt_def.2 (by simp [j]; omega)
          by_contra hnot
          have hji : w j < w i := lt_of_not_ge hnot
          let s : ℝ := (w j + w i) / 2
          have hlow : w 0 < s := by dsimp [s]; linarith [hwmin j, hji]
          have hhigh : s < w i := by dsimp [s]; linarith
          have hlow' : w j < s := by dsimp [s]; linarith
          have hhigh' : s < w q := by dsimp [s]; linarith [hwmax i, hji]
          have hno' : ¬ (w 0 < s ∧ s < w i ∧ w j < s ∧ s < w q) := by
            simpa [w, finCycle_apply] using hno p 0 i j q s h0i hij hjq
          exact hno' ⟨hlow, hhigh, hlow', hhigh'⟩
      have hdec : ∀ a, q.val ≤ a → a ≤ n → W (a + 1) ≤ W a := by
        intro a haq haN
        by_cases han : a = n
        · subst a
          rw [hWend]
          have hWn : W n = w (Fin.last n) := by
            calc
              W n = w (⟨n, by omega⟩ : Fin (n + 1)) := hW_of_le (a := n) le_rfl
              _ = w (Fin.last n) := by rfl
          rw [hWn]
          exact hwmin (Fin.last n)
        · have han' : a < n := by omega
          let i : Fin (n + 1) := ⟨a, by omega⟩
          let j : Fin (n + 1) := ⟨a + 1, by omega⟩
          have hWi : W a = w i := by simpa [i] using hW_of_le haN
          have hWj : W (a + 1) = w j := by
            simpa [j] using hW_of_le (a := a + 1) (by omega)
          rw [hWi, hWj]
          by_cases haq' : a = q.val
          · have hiq : i = q := Fin.ext (by simpa [i] using haq')
            rw [hiq]
            exact hwmax j
          · have hqi : q < i := Fin.lt_def.2 (by simp [i]; omega)
            have hij : i < j := Fin.lt_def.2 (by simp [i, j])
            by_contra hnot
            have hij' : w i < w j := lt_of_not_ge hnot
            let s : ℝ := (w i + w j) / 2
            have hlow : w 0 < s := by dsimp [s]; linarith [hwmin i, hij']
            have hhigh : s < w q := by dsimp [s]; linarith [hwmax j, hij']
            have hlow' : w i < s := by dsimp [s]; linarith
            have hhigh' : s < w j := by dsimp [s]; linarith
            have h0q : (0 : Fin (n + 1)) < q := Fin.lt_def.2 (by simpa using hqpos)
            have hno' : ¬ (w 0 < s ∧ s < w q ∧ w i < s ∧ s < w j) := by
              simpa [w, finCycle_apply] using hno p 0 q i j s h0q hqi hij
            exact hno' ⟨hlow, hhigh, hlow', hhigh'⟩
      have hshift (i : Fin (n + 1)) :
          finRotate (n + 1) (finCycle p i) = finCycle p (finRotate (n + 1) i) := by
        simp only [finCycle_apply, finRotate_apply]
        exact add_right_comm i p 1
      have hsumShift :
          (∑ i : Fin (n + 1), |v (finRotate (n + 1) i) - v i|) =
            ∑ i : Fin (n + 1), |W (i.val + 1) - W i.val| := by
        calc
          _ = ∑ i : Fin (n + 1), |v (finRotate (n + 1) (finCycle p i)) -
                v (finCycle p i)| := by
                  symm
                  exact Equiv.sum_comp (finCycle p)
                    (fun i : Fin (n + 1) => |v (finRotate (n + 1) i) - v i|)
          _ = ∑ i : Fin (n + 1), |w (finRotate (n + 1) i) - w i| := by
                apply Finset.sum_congr rfl
                intro i hi
                change |v (finRotate (n + 1) (finCycle p i)) - v (finCycle p i)| =
                  |v (finCycle p (finRotate (n + 1) i)) - v (finCycle p i)|
                rw [hshift]
          _ = ∑ i : Fin (n + 1), |W (i.val + 1) - W i.val| := by
                apply Finset.sum_congr rfl
                intro i hi
                have hWi : W i.val = w i := by
                  have h := hW_of_le (a := i.val) (Nat.le_of_lt_succ i.isLt)
                  simpa using h
                by_cases hi' : i.val < n
                · have hrot : finRotate (n + 1) i = ⟨i.val + 1, by omega⟩ := by
                    simpa using (finRotate_of_lt (n := n) hi')
                  have hWnext : W (i.val + 1) = w ⟨i.val + 1, by omega⟩ := by
                    apply hW_of_le
                    omega
                  rw [hrot, hWi, hWnext]
                · have hlast : i = Fin.last n := by
                    have hiv : i.val = n := by omega
                    exact Fin.ext (by simpa using hiv)
                  have hiend : i.val + 1 = n + 1 := by simp [hlast]
                  have hWn : W n = w (Fin.last n) := by
                    calc
                      W n = w (⟨n, by omega⟩ : Fin (n + 1)) := hW_of_le (a := n) le_rfl
                      _ = w (Fin.last n) := by rfl
                  rw [hlast, finRotate_last]
                  simp only [Fin.val_last]
                  rw [hWend, hWn]
      have hsumRange :
          (∑ i : Fin (n + 1), |W (i.val + 1) - W i.val|) =
            ∑ a ∈ Finset.range (n + 1), |W (a + 1) - W a| :=
        by
          simpa only using
            (Fin.sum_univ_eq_sum_range (fun a : ℕ => |W (a + 1) - W a|) (n + 1))
      have hsplit := Finset.sum_range_add (fun a => |W (a + 1) - W a|)
        q.val (n + 1 - q.val)
      have hN : q.val + (n + 1 - q.val) = n + 1 := by omega
      have hsplit' :
          (∑ a ∈ Finset.range (n + 1), |W (a + 1) - W a|) =
            (∑ a ∈ Finset.range q.val, |W (a + 1) - W a|) +
              ∑ a ∈ Finset.range (n + 1 - q.val), |W (q.val + a + 1) - W (q.val + a)| := by
        have hlen := congrArg (fun m => ∑ a ∈ Finset.range m, |W (a + 1) - W a|) hN.symm
        exact hlen.trans hsplit
      have hfirst :
          (∑ a ∈ Finset.range q.val, |W (a + 1) - W a|) = W q.val - W 0 := by
        calc
          _ = ∑ a ∈ Finset.range q.val, (W (a + 1) - W a) := by
                apply Finset.sum_congr rfl
                intro a ha
                rw [abs_of_nonneg (sub_nonneg.mpr (hinc a (Finset.mem_range.mp ha)))]
          _ = W q.val - W 0 := Finset.sum_range_sub W q.val
      have hsecond :
          (∑ a ∈ Finset.range (n + 1 - q.val),
            |W (q.val + a + 1) - W (q.val + a)|) = W q.val - W (n + 1) := by
        calc
          _ = ∑ a ∈ Finset.range (n + 1 - q.val),
                (W (q.val + a) - W (q.val + (a + 1))) := by
                  apply Finset.sum_congr rfl
                  intro a ha
                  have hbound : q.val + a ≤ n := by
                    have := Finset.mem_range.mp ha
                    omega
                  have hmono := hdec (q.val + a) (by omega) hbound
                  rw [abs_of_nonpos (sub_nonpos.mpr hmono)]
                  have harg : q.val + a + 1 = q.val + (a + 1) := by omega
                  rw [harg]
                  ring
          _ = W q.val - W (q.val + (n + 1 - q.val)) := by
                simpa [Nat.add_assoc] using
                  (Finset.sum_range_sub' (fun a => W (q.val + a)) (n + 1 - q.val))
          _ = W q.val - W (n + 1) := by rw [hN]
      have hqW : W q.val = w q := by
        simpa using hW_of_le (a := q.val) (Nat.le_of_lt_succ q.isLt)
      have htotal :
          (∑ i : Fin (n + 1), |v (finRotate (n + 1) i) - v i|) =
            2 * (w q - w 0) := by
        rw [hsumShift, hsumRange, hsplit', hfirst, hsecond, hqW, hWzero, hWend]
        ring
      rw [htotal]
      nlinarith [hqrange]

end AhlbergHoffman.A2.PartA
