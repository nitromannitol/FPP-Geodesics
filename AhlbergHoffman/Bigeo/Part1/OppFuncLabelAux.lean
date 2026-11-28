/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part1.FiniteModLabelAux

/-!
# Part 1 opposite-functional label helpers

A one-sided bound `B + B' ≤ C` forces `ρ + ρ' = 0` for asymptotic labels, and Busemann functions are
unchanged under an index shift of the sequence.
-/

@[expose] public section

namespace AhlbergHoffman.Bigeo.Part1

open Filter Topology

theorem asymp_sum_le_zero (B B' : ℤ × ℤ → ℝ) (ρ ρ' : Plane →L[ℝ] ℝ) (C : ℝ)
    (hB : Tendsto (fun y : ℤ × ℤ => |B y - ρ (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    (hB' : Tendsto (fun y : ℤ × ℤ => |B' y - ρ' (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    (hC : ∀ y, B y + B' y ≤ C) (p : ℤ × ℤ) (hp : p ≠ 0) :
    ρ (toPlane p) + ρ' (toPlane p) ≤ 0 := by
  have hc : 0 < ‖toPlane p‖ := by
    rw [norm_pos_iff]
    intro h
    apply hp
    have h1 := congrArg (fun v : Plane => v 0) h
    have h2 := congrArg (fun v : Plane => v 1) h
    simp [toPlane] at h1 h2
    exact Prod.ext h1 h2
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℤ × ℤ, ∀ n, q n = (n : ℤ) • p := ⟨fun n => (n : ℤ) • p, fun _ => rfl⟩
  have hq' : ∀ n : ℕ, toPlane (q n) = (n : ℝ) • toPlane p := fun n => by
    rw [hq, toPlane_nsmul]; simp
  have hinj : Function.Injective (q) := by
    intro m n h
    have : (m : ℤ) • p = (n : ℤ) • p := by rw [← hq, ← hq]; exact h
    have h3 := smul_left_injective ℤ hp this
    exact_mod_cast h3
  have hT : Tendsto (q) atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]; exact hinj.tendsto_cofinite
  have a := hB.comp hT
  have b := hB'.comp hT
  have c : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have s := (((a.add b).const_mul ‖toPlane p‖).add c)
  refine ge_of_tendsto (by simpa using s) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [hq', map_smul, norm_smul, Real.norm_natCast, smul_eq_mul]
  have hN : (0 : ℝ) < n * ‖toPlane p‖ := by positivity
  have e1 := hC (q n)
  have h3 : n * (ρ (toPlane p) + ρ' (toPlane p)) ≤
      |B (q n) - n * ρ (toPlane p)| + |B' (q n) - n * ρ' (toPlane p)| + C := by
    have := le_abs_self (-(B (q n) - n * ρ (toPlane p)))
    have := le_abs_self (-(B' (q n) - n * ρ' (toPlane p)))
    rw [abs_neg] at *
    simp only [hq'] at *
    linarith
  have h5 : ρ (toPlane p) + ρ' (toPlane p) ≤
      (|B (q n) - n * ρ (toPlane p)| + |B' (q n) - n * ρ' (toPlane p)| + C) / n := by
    rw [le_div_iff₀ hnr]; linarith
  refine h5.trans (le_of_eq ?_)
  field_simp

theorem eq_neg_of_asymp_sum_le (B B' : ℤ × ℤ → ℝ) (ρ ρ' : Plane →L[ℝ] ℝ) (C : ℝ)
    (hB : Tendsto (fun y : ℤ × ℤ => |B y - ρ (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    (hB' : Tendsto (fun y : ℤ × ℤ => |B' y - ρ' (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    (hC : ∀ y, B y + B' y ≤ C) : ρ' = -ρ := by
  have key : ∀ p : ℤ × ℤ, p ≠ 0 → ρ (toPlane p) + ρ' (toPlane p) ≤ 0 :=
    asymp_sum_le_zero B B' ρ ρ' C hB hB' hC
  have h : ∀ p : ℤ × ℤ, p ≠ 0 → ρ (toPlane p) + ρ' (toPlane p) = 0 := by
    intro p hp
    refine le_antisymm (key p hp) ?_
    have := key (-p) (neg_ne_zero.2 hp)
    have e : toPlane (-p) = -toPlane p := by
      ext i; fin_cases i <;> simp [toPlane]
    rw [e, map_neg, map_neg] at this
    linarith
  have h1 := h (1, 0) (by simp)
  have h2 := h (0, 1) (by simp)
  have e1 : toPlane ((1 : ℤ), (0 : ℤ)) = EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp [toPlane]
  have e2 : toPlane ((0 : ℤ), (1 : ℤ)) = EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [toPlane]
  rw [e1] at h1
  rw [e2] at h2
  ext x
  have hx : x = x 0 • EuclideanSpace.single 0 (1 : ℝ) + x 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  have k1 : ρ' (EuclideanSpace.single 0 1) = -ρ (EuclideanSpace.single 0 1) := by linarith
  have k2 : ρ' (EuclideanSpace.single 1 1) = -ρ (EuclideanSpace.single 1 1) := by linarith
  rw [hx]
  simp only [map_add, map_smul, neg_apply, smul_eq_mul, k1, k2]

theorem isBusemann_shift_nat (ω : Config) (a : ℕ → ℤ × ℤ) (B : ℤ × ℤ → ℤ × ℤ → ℝ) (c : ℕ) :
    IsBusemann ω (fun k => a (k + c)) B ↔ IsBusemann ω a B := by
  unfold IsBusemann
  refine forall_congr' fun x => forall_congr' fun y => ?_
  exact tendsto_add_atTop_iff_nat (f := fun k => (passageTime ω x (a k) : ℝ) - passageTime ω y (a k)) c

theorem isBusemann_upper_shift (ω : Config) (g : ℤ → ℤ × ℤ) (m : ℤ) (B : ℤ × ℤ → ℤ × ℤ → ℝ) :
    IsBusemann ω (upperArm fun n => g (n + m)) B ↔ IsBusemann ω (upperArm g) B := by
  rcases le_total 0 m with h | h
  · obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [← isBusemann_shift_nat ω (upperArm g) B c]
    have e : (upperArm fun n => g (n + (c : ℤ))) = fun k => upperArm g (k + c) := by
      funext k; simp [upperArm]
    rw [e]
  · obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
    have hm : m = -(c : ℤ) := by omega
    subst hm
    rw [← isBusemann_shift_nat ω (upperArm g) B 0]
    rw [← isBusemann_shift_nat ω (upperArm fun n => g (n + -(c : ℤ))) B c]
    have e : (upperArm g) = fun k => (upperArm fun n => g (n + -(c : ℤ))) (k + c) := by
      funext k; simp [upperArm]
    rw [e]
    simp [upperArm]

theorem isBusemann_lower_shift (ω : Config) (g : ℤ → ℤ × ℤ) (m : ℤ) (B : ℤ × ℤ → ℤ × ℤ → ℝ) :
    IsBusemann ω (lowerArm fun n => g (n + m)) B ↔ IsBusemann ω (lowerArm g) B := by
  rcases le_total 0 m with h | h
  · obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [← isBusemann_shift_nat ω (lowerArm fun n => g (n + (c : ℤ))) B c]
    have e : (lowerArm g) = fun k => (lowerArm fun n => g (n + (c : ℤ))) (k + c) := by
      funext k; simp [lowerArm]
    rw [e]
  · obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
    have hm : m = -(c : ℤ) := by omega
    subst hm
    rw [← isBusemann_shift_nat ω (lowerArm g) B c]
    have e : (lowerArm fun n => g (n + -(c : ℤ))) = fun k => lowerArm g (k + c) := by
      funext k; simp [lowerArm]; ring_nf
    rw [e]

end AhlbergHoffman.Bigeo.Part1
