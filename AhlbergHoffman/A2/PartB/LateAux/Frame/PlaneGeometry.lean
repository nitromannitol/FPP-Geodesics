/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.Frame.Rotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Frames from two unit directions

Coordinate identities for the bisector frame of a sector of angle at most a
right angle.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman

def planeDet (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

def planeDot (u v : Plane) : ℝ := u 0 * v 0 + u 1 * v 1

theorem plane_norm_sq_coords (u : Plane) : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem frame_preserves_dot (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1)
    (x y : Plane) : planeDot (frameRotation a b hab x) (frameRotation a b hab y) =
      planeDot x y := by
  simp only [planeDot, frameRotation_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    (a * x 0 + b * x 1) * (a * y 0 + b * y 1) +
        (-b * x 0 + a * x 1) * (-b * y 0 + a * y 1) =
        (a ^ 2 + b ^ 2) * (x 0 * y 0 + x 1 * y 1) := by ring
    _ = x 0 * y 0 + x 1 * y 1 := by rw [hab]; ring

theorem frame_of_nonobtuse_unit_pair {u v : Plane}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hdot : 0 ≤ planeDot u v) :
    ∃ A : Plane ≃ₗᵢ[ℝ] Plane,
      LinearMap.det A.toLinearMap = 1 ∧
      0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0 ∧
      0 ≤ (A v) 0 ∧ (A v) 1 ≤ 0 ∧
      0 ≤ (A (planeRot u)) 0 ∧ 0 ≤ (A (planeRot u)) 1 ∧
      0 ≤ (A (planeRot v)) 0 ∧ 0 ≤ (A (planeRot v)) 1 ∧
      (∀ x, A (planeRot x) = planeRot (A x)) ∧
      (∀ x y, planeDot (A x) (A y) = planeDot x y) ∧
      (0 < planeDot u v → 0 < (A u) 0 ∧ (A u) 1 < 0 ∧
        0 < (A v) 0 ∧ (A v) 1 < 0) := by
  have huSq := plane_norm_sq_coords u
  have hvSq := plane_norm_sq_coords v
  rw [hu] at huSq
  norm_num at huSq
  rw [hv] at hvSq
  norm_num at hvSq
  let n : ℝ := ‖u + v‖
  have hsum_ne : u + v ≠ 0 := by
    intro hs
    have hv_eq : v = -u := by
      calc
        v = -u + (u + v) := by abel
        _ = -u := by rw [hs]; simp
    have hdot_eq : planeDot u v = -(planeDot u u) := by
      rw [hv_eq]
      simp [planeDot]
      ring
    have huu : planeDot u u = 1 := by
      dsimp [planeDot]
      nlinarith only [huSq]
    rw [hdot_eq, huu] at hdot
    norm_num at hdot
  have hn : 0 < n := by
    dsimp [n]
    exact norm_pos_iff.mpr hsum_ne
  let p : Plane := n⁻¹ • (u + v)
  have hp0 : p 0 = n⁻¹ * (u 0 + v 0) := by simp [p, smul_eq_mul]; ring
  have hp1 : p 1 = n⁻¹ * (u 1 + v 1) := by simp [p, smul_eq_mul]; ring
  have hnp : n • p = u + v := by
    dsimp [p]
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hp_norm : ‖p‖ = 1 := by
    dsimp [p]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)]
    simpa [n] using (inv_mul_cancel₀ hn.ne')
  have hpSq := plane_norm_sq_coords p
  rw [hp_norm] at hpSq
  norm_num at hpSq
  let a : ℝ := (p 0 - p 1) / Real.sqrt 2
  let b : ℝ := (p 0 + p 1) / Real.sqrt 2
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt2sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp [a, b]
    field_simp [hsqrt2.ne']
    nlinarith only [hpSq, hsqrt2sq]
  let A := frameRotation a b hab
  have hAp0 : (A p) 0 = 1 / Real.sqrt 2 := by
    rw [frameRotation_apply]
    simp only [Matrix.cons_val_zero]
    dsimp [a, b]
    field_simp [hsqrt2.ne']
    nlinarith only [hpSq]
  have hAp1 : (A p) 1 = -(1 / Real.sqrt 2) := by
    rw [frameRotation_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp [a, b]
    field_simp [hsqrt2.ne']
    nlinarith only [hpSq]
  have hAsum : A (u + v) = !₂[n / Real.sqrt 2, -(n / Real.sqrt 2)] := by
    calc
      A (u + v) = A (n • p) := by rw [hnp]
      _ = n • A p := A.map_smul n p
      _ = !₂[n / Real.sqrt 2, -(n / Real.sqrt 2)] := by
        ext i
        fin_cases i <;> simp [hAp0, hAp1, smul_eq_mul] <;> ring
  have hDiffDot : planeDot (u + v) (u - v) = 0 := by
    dsimp [planeDot]
    nlinarith only [huSq, hvSq]
  have hAdiffDot : planeDot (A (u + v)) (A (u - v)) = 0 := by
    rw [frame_preserves_dot a b hab]
    exact hDiffDot
  have hA_diff_coord : (A (u - v)) 0 = (A (u - v)) 1 := by
    rw [hAsum] at hAdiffDot
    simp only [planeDot, Matrix.cons_val_zero, Matrix.cons_val_one] at hAdiffDot
    have hnr : 0 < n / Real.sqrt 2 := div_pos hn hsqrt2
    nlinarith only [hAdiffDot, hnr]
  let z : ℝ := (A (u - v)) 0
  let r : ℝ := n / Real.sqrt 2
  have hAdiff : A (u - v) = !₂[z, z] := by
    ext i
    fin_cases i
    · rfl
    · change (A (u - v)) 1 = (A (u - v)) 0
      exact hA_diff_coord.symm
  have hrpos : 0 < r := by dsimp [r]; exact div_pos hn hsqrt2
  have hnSq : ‖u + v‖ ^ 2 = 2 + 2 * planeDot u v := by
    rw [plane_norm_sq_coords]
    dsimp [planeDot]
    nlinarith only [huSq, hvSq]
  have hrSq : r ^ 2 = 1 + planeDot u v := by
    dsimp [r, n]
    rw [div_pow, hnSq, hsqrt2sq]
    ring
  have hzSq : z ^ 2 = 1 - planeDot u v := by
    have hnormdiff : ‖A (u - v)‖ = ‖u - v‖ := A.norm_map (u - v)
    have hnormdiffsq : ‖A (u - v)‖ ^ 2 = ‖u - v‖ ^ 2 := by rw [hnormdiff]
    rw [hAdiff, plane_norm_sq_coords, plane_norm_sq_coords] at hnormdiffsq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hnormdiffsq
    dsimp [planeDot] at hnormdiffsq ⊢
    nlinarith only [hnormdiffsq, huSq, hvSq]
  have hzle : z ^ 2 ≤ r ^ 2 := by rw [hzSq, hrSq]; linarith
  have hcoords_u : A u = !₂[(r + z) / 2, (-r + z) / 2] := by
    have hu_decomp : u = (1 / 2 : ℝ) • ((u + v) + (u - v)) := by
      ext i
      fin_cases i <;> simp <;> ring
    rw [hu_decomp, A.map_smul, A.map_add, hAsum, hAdiff]
    ext i
    fin_cases i <;> simp [r, smul_eq_mul] <;> ring
  have hv_coords : A v = !₂[(r - z) / 2, (-r - z) / 2] := by
    have hv_decomp : v = (1 / 2 : ℝ) • ((u + v) - (u - v)) := by
      ext i
      fin_cases i <;> simp <;> ring
    rw [hv_decomp, A.map_smul, map_sub, hAsum, hAdiff]
    ext i
    fin_cases i <;> simp [r, smul_eq_mul] <;> ring
  have hrz : |z| ≤ r := by
    apply (sq_le_sq₀ (abs_nonneg z) hrpos.le).mp
    simpa only [sq_abs] using hzle
  have hrz' := abs_le.mp hrz
  have hu_pos : 0 ≤ (A u) 0 := by rw [hcoords_u]; change 0 ≤ (r + z) / 2; linarith [hrz'.1]
  have hu_neg : (A u) 1 ≤ 0 := by rw [hcoords_u]; change (-r + z) / 2 ≤ 0; linarith [hrz'.2]
  have hv_pos : 0 ≤ (A v) 0 := by rw [hv_coords]; change 0 ≤ (r - z) / 2; linarith [hrz'.2]
  have hv_neg : (A v) 1 ≤ 0 := by rw [hv_coords]; change (-r - z) / 2 ≤ 0; linarith [hrz'.1]
  have hJu := AhlbergHoffman.A2.PartB.Late.frameRotation_commute_planeRot a b hab u
  have hJv := AhlbergHoffman.A2.PartB.Late.frameRotation_commute_planeRot a b hab v
  have hJuCoord : A (planeRot u) = !₂[-(A u) 1, (A u) 0] := by rw [hJu]; rfl
  have hJvCoord : A (planeRot v) = !₂[-(A v) 1, (A v) 0] := by rw [hJv]; rfl
  refine ⟨A, frameRotation_det a b hab, hu_pos, hu_neg, hv_pos, hv_neg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hJuCoord]; change 0 ≤ -(A u) 1; exact neg_nonneg.mpr hu_neg
  · rw [hJuCoord]; exact hu_pos
  · rw [hJvCoord]; change 0 ≤ -(A v) 1; exact neg_nonneg.mpr hv_neg
  · rw [hJvCoord]; exact hv_pos
  · intro x
    exact frameRotation_commute_planeRot a b hab x
  · intro x y
    exact frame_preserves_dot a b hab x y
  · intro hdotpos
    have hzltSq : z ^ 2 < r ^ 2 := by rw [hzSq, hrSq]; linarith only [hdotpos]
    have habslt : |z| < r := (sq_lt_sq₀ (abs_nonneg z) hrpos.le).1 (by simpa only [sq_abs] using hzltSq)
    have habslt' := abs_lt.mp habslt
    rw [hcoords_u, hv_coords]
    constructor
    · change 0 < (r + z) / 2
      linarith [habslt'.1]
    constructor
    · change (-r + z) / 2 < 0
      linarith [habslt'.2]
    constructor
    · change 0 < (r - z) / 2
      linarith [habslt'.2]
    · change (-r - z) / 2 < 0
      linarith [habslt'.1]

end AhlbergHoffman.A2.PartB.Late
