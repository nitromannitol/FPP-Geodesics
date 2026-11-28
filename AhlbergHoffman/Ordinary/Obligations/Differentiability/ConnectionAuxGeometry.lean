/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Core.Crossing

/-! # Coordinate and level bounds for the continuation paths -/

@[expose] public section

namespace AhlbergHoffman.Ordinary.ConnectionAux

open R413

def unit (e : ℤ × ℤ) : Prop :=
  e = (1, 0) ∨ e = (-1, 0) ∨ e = (0, 1) ∨ e = (0, -1)

theorem unit_bounds {e : ℤ × ℤ} (he : unit e) : |e.1| ≤ 1 ∧ |e.2| ≤ 1 := by
  rcases he with rfl | rfl | rfl | rfl <;> norm_num

theorem unit_adj {e : ℤ × ℤ} (he : unit e) (y : ℤ × ℤ) : grid.Adj y (y + e) := by
  rw [grid_adj_iff]
  rcases he with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl (by ext <;> simp)))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (by ext <;> simp)))

theorem linZ_add (m a b : ℝ) (y q : ℤ × ℤ) :
    linZ m a b (y + q) = linZ m a b y + linZ m a b q := by
  simp only [linZ, Prod.fst_add, Prod.snd_add, Int.cast_add]; ring

theorem rc_add (b : ℝ) (y q : ℤ × ℤ) : rc b (y + q) = rc b y + rc b q := by
  simp only [rc, Prod.fst_add, Prod.snd_add, Int.cast_add]; ring

theorem linZ_nsmul (m a b : ℝ) (k : ℕ) (e : ℤ × ℤ) :
    linZ m a b (k • e) = k * linZ m a b e := by
  change m * ((k • e.1 : ℤ) : ℝ) + a * (((k • e.2 : ℤ) : ℝ) - b * ((k • e.1 : ℤ) : ℝ)) = _
  simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, linZ]; ring

theorem rc_nsmul (b : ℝ) (k : ℕ) (e : ℤ × ℤ) : rc b (k • e) = k * rc b e := by
  change ((k • e.2 : ℤ) : ℝ) - b * ((k • e.1 : ℤ) : ℝ) = _
  simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, rc]; ring

theorem exists_unit_max (m a b : ℝ) (hm : 0 < m) :
    ∃ e : ℤ × ℤ, unit e ∧ linZ m a b e = max |m - a * b| |a| ∧
      0 < max |m - a * b| |a| := by
  have hp : 0 < max |m - a * b| |a| := by
    by_contra h
    have h1 := le_max_left |m - a * b| |a|
    have h2 := le_max_right |m - a * b| |a|
    have ha : a = 0 := abs_eq_zero.mp (le_antisymm (h2.trans (le_of_not_gt h)) (abs_nonneg _))
    simp only [ha, zero_mul, sub_zero, abs_of_pos hm, abs_zero, max_eq_left hm.le] at h
    exact h hm
  refine ⟨?_, ?_, ?_, hp⟩
  · exact if |a| ≤ |m - a * b| then (if 0 ≤ m - a * b then (1, 0) else (-1, 0))
      else (if 0 ≤ a then (0, 1) else (0, -1))
  · split_ifs <;> simp [unit]
  · split_ifs with h hsign hsign
    · rw [max_eq_left h, abs_of_nonneg hsign]; norm_num [linZ]; ring
    · rw [max_eq_left h, abs_of_neg (lt_of_not_ge hsign)]; norm_num [linZ]; ring
    · rw [max_eq_right (le_of_not_ge h), abs_of_nonneg hsign]; norm_num [linZ]
    · rw [max_eq_right (le_of_not_ge h), abs_of_neg (lt_of_not_ge hsign)]; norm_num [linZ]

theorem abs_linZ_sub_le (m a b : ℝ) (y q : ℤ × ℤ) :
    |linZ m a b y - linZ m a b q| ≤
      max |m - a * b| |a| * ((|(y.1 - q.1)| : ℤ) + |y.2 - q.2|) := by
  have heq : linZ m a b y - linZ m a b q =
      (m - a * b) * (y.1 - q.1 : ℤ) + a * (y.2 - q.2 : ℤ) := by
    simp only [linZ, Int.cast_sub]; ring
  rw [heq]
  calc
    _ ≤ |m - a * b| * |((y.1 - q.1 : ℤ) : ℝ)| + |a| * |((y.2 - q.2 : ℤ) : ℝ)| := by
      simpa only [abs_mul] using abs_add_le ((m - a * b) * (y.1 - q.1 : ℤ))
        (a * (y.2 - q.2 : ℤ))
    _ ≤ _ := by
      push_cast
      exact (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))).trans_eq (mul_add _ _ _).symm

theorem abs_rc_sub_le {b : ℝ} (hb : |b| ≤ 1) (y q : ℤ × ℤ) :
    |rc b y - rc b q| ≤ ((|y.1 - q.1| : ℤ) + |y.2 - q.2|) := by
  have heq : rc b y - rc b q = (y.2 - q.2 : ℤ) - b * (y.1 - q.1 : ℤ) := by
    simp only [rc, Int.cast_sub]; ring
  rw [heq]
  calc
    _ ≤ |((y.2 - q.2 : ℤ) : ℝ)| + |b| * |((y.1 - q.1 : ℤ) : ℝ)| := by
      simpa only [abs_mul] using abs_sub ((y.2 - q.2 : ℤ) : ℝ) (b * (y.1 - q.1 : ℤ))
    _ ≤ _ := by
      push_cast
      have := mul_le_mul_of_nonneg_right hb (abs_nonneg (((y.1 - q.1 : ℤ) : ℝ)))
      push_cast at this
      linarith

theorem ray_bounds {b : ℝ} (hb : |b| ≤ 1) {e : ℤ × ℤ} (he : unit e)
    (v : ℤ × ℤ) (k : ℕ) :
    |(((v + k • e).1 - v.1 : ℤ) : ℝ)| ≤ k ∧ |rc b (v + k • e) - rc b v| ≤ k := by
  have h1 := (unit_bounds he).1
  have h2 := adj_rc_sub hb (unit_adj he (0, 0))
  have h2' : |rc b e| ≤ 1 := by simpa [rc] using h2
  constructor
  · have hk : (((v + k • e).1 - v.1 : ℤ) : ℝ) = k * (e.1 : ℝ) := by
      change (((v.1 + k • e.1 - v.1 : ℤ)) : ℝ) = _
      simp
    rw [hk, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    have h1' : |(e.1 : ℝ)| ≤ 1 := by exact_mod_cast h1
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg k)
  · rw [rc_add, rc_nsmul, add_sub_cancel_left, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h2' (Nat.cast_nonneg k)

theorem near_safe (m a b : ℝ) (hb : |b| ≤ 1)
    (hp : 0 < max |m - a * b| |a|) (w : ℕ) (hw : 1 ≤ w) (v q y : ℤ × ℤ)
    (hnear : |y.1 - q.1| + |y.2 - q.2| ≤ 9)
    (hlevel : 10 * max |m - a * b| |a| ≤ linZ m a b q - linZ m a b v)
    (hx : |(((q.1 - v.1 : ℤ)) : ℝ)| ≤ 28 * w)
    (hr : |rc b q - rc b v| ≤ 28 * w) :
    linZ m a b v < linZ m a b y ∧
    |(((y.1 - v.1 : ℤ)) : ℝ)| ≤ 100 * w ∧ |rc b y - rc b v| ≤ 100 * w := by
  have hn : (((|y.1 - q.1| : ℤ) + |y.2 - q.2|) : ℝ) ≤ 9 := by exact_mod_cast hnear
  have hlin := abs_linZ_sub_le m a b y q
  have hlin' : |linZ m a b y - linZ m a b q| ≤ 9 * max |m - a * b| |a| :=
    hlin.trans (by nlinarith only [hn, hp])
  have hrc := (abs_rc_sub_le hb y q).trans hn
  have hxx : |(((y.1 - q.1 : ℤ)) : ℝ)| ≤ 9 := by
    have h := le_trans (le_add_of_nonneg_right (abs_nonneg (y.2 - q.2))) hnear
    exact_mod_cast h
  have hxtri : |(((y.1 - v.1 : ℤ)) : ℝ)| ≤
      |(((y.1 - q.1 : ℤ)) : ℝ)| + |(((q.1 - v.1 : ℤ)) : ℝ)| := by
    simpa only [Int.cast_sub, sub_add_sub_cancel] using
      abs_add_le (((y.1 - q.1 : ℤ)) : ℝ) (((q.1 - v.1 : ℤ)) : ℝ)
  have hrtri := abs_sub_le (rc b y) (rc b q) (rc b v)
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  exact ⟨by have := (abs_le.mp hlin').1; linarith,
    by linarith only [hxtri, hxx, hx, hw'], by linarith only [hrtri, hrc, hr, hw']⟩

theorem ray_safe (m a b : ℝ) (hb : |b| ≤ 1)
    (hp : 0 < max |m - a * b| |a|) {e : ℤ × ℤ} (he : unit e)
    (heF : linZ m a b e = max |m - a * b| |a|)
    (w : ℕ) (hw : 1 ≤ w) (v y : ℤ × ℤ) (k : ℕ) (hk0 : 10 ≤ k) (hk1 : k ≤ 20 * w)
    (hnear : |y.1 - (v + k • e).1| + |y.2 - (v + k • e).2| ≤ 9) :
    linZ m a b v < linZ m a b y ∧
    |(((y.1 - v.1 : ℤ)) : ℝ)| ≤ 100 * w ∧ |rc b y - rc b v| ≤ 100 * w := by
  have hk0' : (10 : ℝ) ≤ k := by exact_mod_cast hk0
  have hk1' : (k : ℝ) ≤ 20 * w := by exact_mod_cast hk1
  have hray := ray_bounds hb he v k
  apply near_safe m a b hb hp w hw v (v + k • e) y hnear
  · rw [linZ_add, linZ_nsmul, heF]
    nlinarith only [hk0', hp]
  · linarith only [hray.1, hk1', (Nat.cast_nonneg w : (0 : ℝ) ≤ w)]
  · linarith only [hray.2, hk1', (Nat.cast_nonneg w : (0 : ℝ) ≤ w)]

theorem column_safe (m a b : ℝ) (hb : |b| ≤ 1)
    (hp : 0 < max |m - a * b| |a|) {e : ℤ × ℤ} (he : unit e)
    (heF : linZ m a b e = max |m - a * b| |a|)
    (w : ℕ) (hw : 1 ≤ w) (v y : ℤ × ℤ) (t : ℤ) (ht : |t| ≤ 8 * w)
    (hnear : |y.1 - (v + (20 * w) • e + (0, t)).1| +
      |y.2 - (v + (20 * w) • e + (0, t)).2| ≤ 9) :
    linZ m a b v < linZ m a b y ∧
    |(((y.1 - v.1 : ℤ)) : ℝ)| ≤ 100 * w ∧ |rc b y - rc b v| ≤ 100 * w := by
  have ht' : |(t : ℝ)| ≤ 8 * w := by exact_mod_cast ht
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hray := ray_bounds hb he v (20 * w)
  have hf : linZ m a b (v + (20 * w) • e + (0, t)) - linZ m a b v =
      20 * w * max |m - a * b| |a| + a * t := by
    rw [linZ_add, linZ_add, linZ_nsmul, heF]
    norm_num [linZ]; ring
  have ha := le_max_right |m - a * b| |a|
  have hat : |a * (t : ℝ)| ≤ max |m - a * b| |a| * (8 * w) := by
    rw [abs_mul]
    exact mul_le_mul ha ht' (abs_nonneg _) (le_trans (abs_nonneg _) ha)
  apply near_safe m a b hb hp w hw v (v + (20 * w) • e + (0, t)) y hnear
  · rw [hf]
    have := (abs_le.mp hat).1
    nlinarith only [this, hw', hp]
  · simpa only [Prod.fst_add, add_zero, Nat.cast_mul, Nat.cast_ofNat] using
      hray.1.trans (by norm_num; linarith only [(Nat.cast_nonneg w : (0 : ℝ) ≤ w)])
  · rw [rc_add]
    have htval : rc b (0, t) = t := by simp [rc]
    rw [htval]
    have htri : |rc b (v + (20 * w) • e) + (t : ℝ) - rc b v| ≤
        |rc b (v + (20 * w) • e) - rc b v| + |(t : ℝ)| := by
      convert abs_add_le (rc b (v + (20 * w) • e) - rc b v) (t : ℝ) using 2
      ring
    push_cast at hray
    linarith only [htri, hray.2, ht']

theorem crossing_control (m a b : ℝ) (hb : |b| ≤ 1) (hm : 0 < m)
    (hp : 0 < max |m - a * b| |a|) {e : ℤ × ℤ} (he : unit e)
    (heF : linZ m a b e = max |m - a * b| |a|)
    (w h n : ℕ) (hw : 1 ≤ w) (hn : n ≤ 2 * h + 20 * w) (v y : ℤ × ℤ)
    (hy : y ∈ crossingWindow b w n) :
    linZ m a b v < linZ m a b (v + (20 * w) • e + y) ∧
    |((((v + (20 * w) • e + y).1 - v.1 : ℤ)) : ℝ)| ≤ 2 * h + 100 * w ∧
    |rc b (v + (20 * w) • e + y) - rc b v| ≤ 100 * w ∧
    m * (y.1 : ℝ) ≤ linZ m a b (v + (20 * w) • e + y) - linZ m a b v := by
  obtain ⟨hy0, hyn, hyr⟩ := hy
  have hx0 : (0 : ℝ) ≤ y.1 := by exact_mod_cast hy0
  have hxn : (y.1 : ℝ) ≤ n := by exact_mod_cast hyn
  have hn' : (n : ℝ) ≤ 2 * h + 20 * w := by exact_mod_cast hn
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hray := ray_bounds hb he v (20 * w)
  push_cast at hray
  have ha := le_max_right |m - a * b| |a|
  have hat : |a * rc b y| ≤ max |m - a * b| |a| * (8 * w) := by
    rw [abs_mul]
    exact mul_le_mul ha hyr (abs_nonneg _) (le_trans (abs_nonneg _) ha)
  have hf : linZ m a b (v + (20 * w) • e + y) - linZ m a b v =
      20 * w * max |m - a * b| |a| + m * y.1 + a * rc b y := by
    rw [linZ_add, linZ_add, linZ_nsmul, heF]
    simp only [linZ, rc, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hF : m * (y.1 : ℝ) < linZ m a b (v + (20 * w) • e + y) - linZ m a b v := by
    rw [hf]
    have := (abs_le.mp hat).1
    have hwp : (0 : ℝ) < w := lt_of_lt_of_le (by norm_num) hw'
    nlinarith only [this, mul_pos hwp hp]
  refine ⟨by have := mul_nonneg hm.le hx0; linarith only [hF, this], ?_, ?_, hF.le⟩
  · have heq : ((((v + (20 * w) • e + y).1 - v.1 : ℤ)) : ℝ) =
        ((((v + (20 * w) • e).1 - v.1 : ℤ)) : ℝ) + (y.1 : ℝ) := by
      simp only [Prod.fst_add, Int.cast_add, Int.cast_sub]; ring
    rw [heq]
    have ht := abs_add_le ((((v + (20 * w) • e).1 - v.1 : ℤ)) : ℝ) (y.1 : ℝ)
    rw [abs_of_nonneg hx0] at ht
    push_cast at ht ⊢
    linarith only [ht, hray.1, hxn, hn', hw']
  · rw [rc_add]
    have ht : |rc b (v + (20 * w) • e) + rc b y - rc b v| ≤
        |rc b (v + (20 * w) • e) - rc b v| + |rc b y| := by
      convert abs_add_le (rc b (v + (20 * w) • e) - rc b v) (rc b y) using 2
      ring
    linarith only [ht, hray.2, hyr, hw']

end AhlbergHoffman.Ordinary.ConnectionAux
