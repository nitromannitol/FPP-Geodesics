/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.LowerGeometry
public import AhlbergHoffman.Strict.Roads.FiniteRegion
import AhlbergHoffman.Strict.Calibration.BoxAverage
import AhlbergHoffman.R418.Basic.Plane

/-! # Uniform finite-region size near the prescribed face endpoints

Bounding the inverse-frame columns
bounds the size of an oblique region uniformly; the lattice center does not
enter the bound.
-/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.Roads

theorem frameInverse_apply_eq (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (y : Fin 2 → ℝ) :
    frame.symm y = y 0 • frame.symm (Pi.single 0 1) + y 1 • frame.symm (Pi.single 1 1) := by
  apply frame.injective
  rw [frame.apply_symm_apply, map_add, map_smul, map_smul,
    frame.apply_symm_apply, frame.apply_symm_apply]
  ext i
  fin_cases i <;> simp

theorem norm_frameInverse_le_columns (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) :
    ‖frame.symm.toContinuousLinearMap‖ ≤
      ‖frame.symm (Pi.single 0 1)‖ + ‖frame.symm (Pi.single 1 1)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound (f := frame.symm.toContinuousLinearMap)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro y
  rw [show frame.symm.toContinuousLinearMap y = frame.symm y from rfl, frameInverse_apply_eq]
  calc
    _ ≤ ‖y 0 • frame.symm (Pi.single 0 1)‖ + ‖y 1 • frame.symm (Pi.single 1 1)‖ := norm_add_le _ _
    _ = ‖y 0‖ * ‖frame.symm (Pi.single 0 1)‖ + ‖y 1‖ * ‖frame.symm (Pi.single 1 1)‖ := by
      rw [norm_smul, norm_smul]
    _ ≤ ‖y‖ * ‖frame.symm (Pi.single 0 1)‖ + ‖y‖ * ‖frame.symm (Pi.single 1 1)‖ :=
      add_le_add (mul_le_mul_of_nonneg_right (norm_le_pi_norm y 0) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (norm_le_pi_norm y 1) (norm_nonneg _))
    _ = _ := by ring

theorem norm_frameInverse_le_of_near {μ : PlaneNorm} (f : FlatFace μ) (g : RoadGeometry f)
    (ha : ‖g.frame.symm (Pi.single 0 1) - f.a‖ < 1)
    (hb : ‖g.frame.symm (Pi.single 1 1) - f.b‖ < 1) :
    ‖g.frame.symm.toContinuousLinearMap‖ ≤ ‖f.a‖ + ‖f.b‖ + 2 := by
  have h0 : ‖g.frame.symm (Pi.single 0 1)‖ ≤ ‖f.a‖ + 1 := by
    calc
      _ = ‖(g.frame.symm (Pi.single 0 1) - f.a) + f.a‖ := by rw [sub_add_cancel]
      _ ≤ ‖g.frame.symm (Pi.single 0 1) - f.a‖ + ‖f.a‖ := norm_add_le _ _
      _ ≤ _ := by linarith only [ha]
  have h1 : ‖g.frame.symm (Pi.single 1 1)‖ ≤ ‖f.b‖ + 1 := by
    calc
      _ = ‖(g.frame.symm (Pi.single 1 1) - f.b) + f.b‖ := by rw [sub_add_cancel]
      _ ≤ ‖g.frame.symm (Pi.single 1 1) - f.b‖ + ‖f.b‖ := norm_add_le _ _
      _ ≤ _ := by linarith only [hb]
  exact (norm_frameInverse_le_columns g.frame).trans (by linarith only [h0, h1])

theorem card_obliqueBall_le (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (center : ℤ × ℤ)
    (n : ℕ+) {M ρ : ℝ} (hM : 0 ≤ M)
    (hframe : ‖frame.symm.toContinuousLinearMap‖ ≤ M) :
    ((obliqueBall frame center (ρ * n)).card : ℝ) ≤
      (2 * (⌈M * ρ⌉₊ : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 := by
  classical
  let K : ℕ := ⌈M * ρ⌉₊
  have hK : M * ρ ≤ (K : ℝ) := Nat.le_ceil _
  have hcard : (obliqueBall frame center (ρ * n)).card ≤ (Calibration.vertexBox (K * n)).card := by
    apply Finset.card_le_card_of_injOn (fun x => x - center)
    · intro x hx
      apply mem_vertexBox_of_norm_le
      have hx' := (mem_obliqueBall frame center x (ρ * n)).1 hx
      rw [← R418.toPlane_sub] at hx'
      calc
        ‖toPlane (x - center)‖ = ‖frame.symm (frame (toPlane (x - center)))‖ := by rw [frame.symm_apply_apply]
        _ ≤ ‖frame.symm.toContinuousLinearMap‖ * ‖frame (toPlane (x - center))‖ :=
          frame.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ M * (ρ * n) := mul_le_mul hframe hx' (norm_nonneg _) hM
        _ ≤ (K * (n : ℕ) : ℕ) := by
          have hh := mul_le_mul_of_nonneg_right hK (show (0 : ℝ) ≤ n by positivity)
          simpa only [Nat.cast_mul, mul_assoc] using hh
    · intro x _ y _ he
      exact sub_left_injective he
  have hc : ((obliqueBall frame center (ρ * n)).card : ℝ) ≤ (2 * (K * (n : ℕ) : ℕ) + 1 : ℕ) ^ 2 := by
    exact_mod_cast hcard.trans_eq (Calibration.card_vertexBox _)
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast n.pos
  have hs : 2 * (K : ℝ) * n + 1 ≤ (2 * (K : ℝ) + 1) * n := by nlinarith only [hn]
  calc
    _ ≤ (2 * (K : ℝ) * n + 1) ^ 2 := by simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul,
      Nat.cast_one, Nat.cast_ofNat, mul_assoc] using hc
    _ ≤ ((2 * (K : ℝ) + 1) * n) ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
    _ = _ := by dsimp only [K]; ring

theorem exists_uniform_region_card_bound {μ : PlaneNorm} (f : FlatFace μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : RoadGeometry f,
      ‖g.frame.symm (Pi.single 0 1) - f.a‖ < 1 →
      ‖g.frame.symm (Pi.single 1 1) - f.b‖ < 1 →
      ∀ (n : ℕ+) (center : ℤ × ℤ),
        ((obliqueBall g.frame center (3 * n)).card : ℝ) ≤ C * (n : ℝ) ^ 2 := by
  let M := ‖f.a‖ + ‖f.b‖ + 2
  refine ⟨(2 * (⌈M * 3⌉₊ : ℝ) + 1) ^ 2, by positivity, fun g ha hb n center => ?_⟩
  exact card_obliqueBall_le g.frame center n (M := M) (ρ := 3) (by dsimp only [M]; positivity)
    (norm_frameInverse_le_of_near f g ha hb)

end AhlbergHoffman.Strict.Roads
