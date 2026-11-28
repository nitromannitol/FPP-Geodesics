/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericChoice.ScaleGeneric
public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericChoice.ConeMargin
public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericClauses2.WitnessFacts
public import AhlbergHoffman.Infra.Convex.Basic
import Mathlib.Tactic

/-! # The rate inequalities of the witness

Every field of the witness is a let-value of `sourceRequestData`, so it is stated by `rfl`
in terms of the others (`w_*`). The tolerances are nested with slack at least `10`: `V′ ≤ A′/2`,
`V′ ≤ δ/100`, `A′ ≤ a₀/(100(⌈2K⌉+2))`, `A′ ≤ η/(100(q+1)(⌈2K⌉+2))`, `η ≤ c/100`, `ε ≤ e/100, ν/100`,
`3εy/σ = V′/100`, `εf ≤ σV′cμ/(3000(fb+1))`, `εf ≤ A′cμϱ/(1000(fb+1))`. With the chosen frame's
endpoint coordinates (`9/10 ≤ φ(e)₀ ≤ 2`, tilted coordinates at most `3`, the transverse one at
most `2t`, `‖φ‖ ≤ fb`), every rate inequality of `RateFacts` follows (`rateFacts_of`,
`source_rateFacts`).
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.NumericChoice

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Closure
  AhlbergHoffman.Strict.R415.Recipes.Extraction

/-! ### Generic arithmetic -/

section Generic

variable {μ : PlaneNorm}

theorem matAbsSum_nonneg (M : P4.PlaneMatrix) : 0 ≤ matAbsSum M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem matAbsSum_tilted_le {s t : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 10) (ht0 : 0 ≤ t)
    (ht : t ≤ 1 / 100) : matAbsSum (tiltedMatrix s t) ≤ 3 := by
  rw [tiltedMatrix_eq hs0 hs]
  have hu : |-t + -s| = s + t := by rw [abs_of_nonpos (by linarith)]; ring
  simp [matAbsSum, Fin.sum_univ_two]
  linarith

theorem norm_toPlane_unit : ‖toPlane (1, 0)‖ = 1 ∧ ‖toPlane (0, 1)‖ = 1 := by
  have he0 : Convex.e0 = toPlane (1, 0) := by
    apply (Convex.eq_iff _ _).2; simp [Convex.e0, toPlane]
  have he1 : Convex.e1 = toPlane (0, 1) := by
    apply (Convex.eq_iff _ _).2; simp [Convex.e1, toPlane]
  rw [← he0, ← he1]
  simp [Convex.e0, Convex.e1]

theorem frameStepBound_le {φ : Plane ≃L[ℝ] (Fin 2 → ℝ)} {M : ℝ}
    (hφ : ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ ≤ M) : Geometry.frameStepBound φ ≤ 2 * M + 1 := by
  obtain ⟨h0, h1⟩ := norm_toPlane_unit
  have a0 := (φ : Plane →L[ℝ] (Fin 2 → ℝ)).le_opNorm (toPlane (1, 0))
  have a1 := (φ : Plane →L[ℝ] (Fin 2 → ℝ)).le_opNorm (toPlane (0, 1))
  rw [h0, mul_one] at a0
  rw [h1, mul_one] at a1
  have e0 : ‖φ (toPlane (1, 0))‖ = ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ)) (toPlane (1, 0))‖ := rfl
  have e1 : ‖φ (toPlane (0, 1))‖ = ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ)) (toPlane (0, 1))‖ := rfl
  unfold Geometry.frameStepBound
  rw [e0, e1]
  linarith

theorem planeL1_nonneg (x : Plane) : 0 ≤ planeL1 x := by
  unfold planeL1
  positivity

theorem planeL1_orientEnd_le (f : FlatFace μ) (o : Fin 2) :
    planeL1 (orientEnd f o) ≤ planeL1 f.a + planeL1 f.b := by
  have ha := planeL1_nonneg f.a
  have hb := planeL1_nonneg f.b
  unfold orientEnd
  split_ifs <;> linarith

/-- The rounding of `S e` to a lattice point moves `μ - h` by at most `2 μmax + ‖h‖`. -/
theorem B_bound_of (f : FlatFace μ) (o : Fin 2) {B : ℝ} (hB : 2 * muMax μ + ‖f.h‖ ≤ B)
    (S : ℝ) (hS : 0 ≤ S) :
    |μ.1 (toPlane (Geometry.nearestVertex (S • (orientEnd f o)))) -
      f.h (toPlane (Geometry.nearestVertex (S • (orientEnd f o))))| ≤ B := by
  set x := S • orientEnd f o with hx
  set v := toPlane (Geometry.nearestVertex x) with hv
  have hw : ‖v - x‖ ≤ 1 := Geometry.nearestVertex_norm x
  have hμx : μ.1 x = S := by
    rw [hx, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hS, norm_orientEnd, mul_one]
  have hhx : f.h x = S := by
    rw [hx, map_smul, smul_eq_mul, h_orientEnd, mul_one]
  have hμw : μ.1 (v - x) ≤ 2 * muMax μ := by
    have h1 := AllPairs.seminorm_le_muMax μ (v - x)
    have h2 : planeL1 (v - x) ≤ 2 := by
      unfold planeL1
      have := Convex.abs_apply_le_norm (v - x) 0
      have := Convex.abs_apply_le_norm (v - x) 1
      linarith
    nlinarith [AllPairs.muMax_nonneg μ]
  have hhw : |f.h (v - x)| ≤ ‖f.h‖ := by
    have := f.h.le_opNorm (v - x)
    rw [Real.norm_eq_abs] at this
    nlinarith [norm_nonneg f.h]
  have hup : μ.1 v ≤ μ.1 x + μ.1 (v - x) := by
    calc μ.1 v = μ.1 (x + (v - x)) := by rw [add_sub_cancel]
      _ ≤ μ.1 x + μ.1 (v - x) := map_add_le_add _ _ _
  have hlow : μ.1 x ≤ μ.1 v + μ.1 (v - x) := by
    calc μ.1 x = μ.1 (v - (v - x)) := by rw [sub_sub_cancel]
      _ ≤ μ.1 v + μ.1 (v - x) := map_sub_le_add _ _ _
  have hh : f.h v = f.h x + f.h (v - x) := by rw [← map_add, add_sub_cancel]
  rw [hh, hhx]
  rw [hμx] at hup hlow
  have := abs_le.mp hhw
  have hm := AllPairs.muMax_nonneg μ
  rw [abs_le]
  constructor <;> linarith

/-- The row-variation rate of `variationRate` is at most `V/50`. -/
theorem var_rate_le {σ k V cμ fb s nφ εy εf : ℝ} (hσ : 0 < σ) (hk : 0 < k) (hV : 0 < V)
    (hcμ : 0 < cμ) (hfb : 0 ≤ fb) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hnφ0 : 0 ≤ nφ) (hnφ : nφ ≤ fb)
    (hεy : εy = σ * V / (100 * k)) (hεf : εf ≤ σ * V * cμ / (1000 * k * (fb + 1))) :
    k * (εy + (s + 1) * nφ / cμ * εf) / σ ≤ V / 50 := by
  have hF : 0 < fb + 1 := by linarith
  have hT : (s + 1) * nφ / cμ * εf ≤ 2 * σ * V / (1000 * k) := by
    have hA : 0 ≤ (s + 1) * nφ / cμ := by positivity
    have hprod : (s + 1) * nφ ≤ 2 * (fb + 1) :=
      mul_le_mul (by linarith) (by linarith) hnφ0 (by norm_num)
    calc (s + 1) * nφ / cμ * εf ≤ (s + 1) * nφ / cμ * (σ * V * cμ / (1000 * k * (fb + 1))) :=
          mul_le_mul_of_nonneg_left hεf hA
      _ = ((s + 1) * nφ) * (σ * V / (1000 * k * (fb + 1))) := by field_simp
      _ ≤ (2 * (fb + 1)) * (σ * V / (1000 * k * (fb + 1))) :=
          mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = 2 * σ * V / (1000 * k) := by field_simp
  rw [div_le_iff₀ hσ]
  have h1 : k * εy = σ * V / 100 := by rw [hεy]; field_simp
  have h2 : k * ((s + 1) * nφ / cμ * εf) ≤ 2 * σ * V / 1000 := by
    calc k * ((s + 1) * nφ / cμ * εf) ≤ k * (2 * σ * V / (1000 * k)) :=
          mul_le_mul_of_nonneg_left hT hk.le
      _ = 2 * σ * V / 1000 := by field_simp
  have h3 : k * (εy + (s + 1) * nφ / cμ * εf) = k * εy + k * ((s + 1) * nφ / cμ * εf) := by ring
  rw [h3, h1]
  have := mul_pos hσ hV
  nlinarith

/-- The bad fine rate is at most `A/1000`. -/
theorem badFine_le {εf cμ ϱ nφ fb A : ℝ} (hcμ : 0 < cμ) (hϱ : 0 < ϱ) (hfb : 0 ≤ fb)
    (hnφ0 : 0 ≤ nφ) (hnφ : nφ ≤ fb) (hA : 0 ≤ A)
    (hεf : εf ≤ A * cμ * ϱ / (1000 * (fb + 1))) : εf / (cμ * ϱ / nφ) ≤ A / 1000 := by
  have hF : 0 < fb + 1 := by linarith
  rw [div_div_eq_mul_div, div_le_iff₀ (mul_pos hcμ hϱ)]
  have hX : 0 ≤ A * cμ * ϱ / (1000 * (fb + 1)) := by positivity
  calc εf * nφ ≤ (A * cμ * ϱ / (1000 * (fb + 1))) * nφ := mul_le_mul_of_nonneg_right hεf hnφ0
    _ ≤ (A * cμ * ϱ / (1000 * (fb + 1))) * (fb + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hX
    _ = A / 1000 * (cμ * ϱ) := by field_simp

/-- The visit-box inequality with the chosen constants. -/
theorem visit_arith {m x0 x1 F Z Q : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ 3) (hx0 : x0 ≤ 3) (hx1 : x1 ≤ 3)
    (hF : 1 ≤ F) (hQ : 1 ≤ Q) (hZ : Z ≤ 2 * F * Q) :
    m * (x0 + x1 + 40 * F * Z) < 1000000 * (F ^ 4 * Q) := by
  have hF2 : F ^ 2 ≤ F ^ 4 := pow_le_pow_right₀ hF (by norm_num)
  have hFQ : 0 ≤ F ^ 2 * Q := mul_nonneg (sq_nonneg F) (by linarith)
  have hin : x0 + x1 + 40 * F * Z ≤ 6 + 80 * (F ^ 2 * Q) := by
    have := mul_le_mul_of_nonneg_left hZ (by linarith : (0 : ℝ) ≤ 40 * F)
    have e : 40 * F * (2 * F * Q) = 80 * (F ^ 2 * Q) := by ring
    linarith
  have hin0 : 0 ≤ 6 + 80 * (F ^ 2 * Q) := by linarith
  have h1 : m * (x0 + x1 + 40 * F * Z) ≤ 3 * (6 + 80 * (F ^ 2 * Q)) :=
    (mul_le_mul_of_nonneg_left hin hm0).trans (mul_le_mul_of_nonneg_right hm hin0)
  have h2 : F ^ 2 * Q ≤ F ^ 4 * Q := mul_le_mul_of_nonneg_right hF2 (by linarith)
  have h3 : 1 ≤ F ^ 4 * Q := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hF) hQ
  linarith

/-- A tilted coordinate of a vector of norm at most `2` is at most `3`. -/
theorem eCoord_le_three {s t : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 10) (ht0 : 0 ≤ t)
    (ht : t ≤ 1 / 100) (w : Fin 2 → ℝ) (hw : ‖w‖ ≤ 2) (i : Fin 2) :
    eCoord (tiltedMatrix s t) i w ≤ 3 := by
  obtain ⟨e0, e1⟩ := eCoord_tilted hs0 hs ht0 ht w
  have hw0 : |w 0| ≤ 2 := by
    have := norm_le_pi_norm w 0
    rw [Real.norm_eq_abs] at this
    linarith
  have hw1 : |w 1| ≤ 2 := by
    have := norm_le_pi_norm w 1
    rw [Real.norm_eq_abs] at this
    linarith
  have a0 := abs_le.mp hw0
  have a1 := abs_le.mp hw1
  have hu : 0 ≤ s + t := by linarith
  have hu1 : s + t ≤ 11 / 100 := by linarith
  have hD : 98 / 100 ≤ 1 - (s + t) ^ 2 := by nlinarith
  have hD0 : 0 < 1 - (s + t) ^ 2 := by linarith
  have m0 : (s + t) * w 0 ≤ (s + t) * 2 := mul_le_mul_of_nonneg_left a0.2 hu
  have m1 : (s + t) * w 1 ≤ (s + t) * 2 := mul_le_mul_of_nonneg_left a1.2 hu
  have ho : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases ho with rfl | rfl
  · rw [e0, div_le_iff₀ hD0]; nlinarith
  · rw [e1, div_le_iff₀ hD0]; nlinarith

/-- The small tilted coordinate of an endpoint is at most `2t`. -/
theorem small_form {s t Y Z δ : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 10) (ht0 : 0 < t)
    (ht : t ≤ 1 / 100) (hδ : δ ≤ t / 500) (hY : |Y - 1| ≤ δ) (hZ : |Z| ≤ δ) :
    (t * Y + (1 - (s + t) * s) * Z) / ((1 - s ^ 2) * (1 - (s + t) ^ 2)) ≤ 2 * t := by
  have a0 := abs_le.mp hY
  have a1 := abs_le.mp hZ
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hZ
  have h1 : 99 / 100 ≤ 1 - s ^ 2 := by nlinarith
  have h2 : 98 / 100 ≤ 1 - (s + t) ^ 2 := by nlinarith
  have hD : 97 / 100 ≤ (1 - s ^ 2) * (1 - (s + t) ^ 2) := by nlinarith
  have hD0 : 0 < (1 - s ^ 2) * (1 - (s + t) ^ 2) := by linarith
  have hus : 0 ≤ 1 - (s + t) * s := by nlinarith
  have hus1 : 1 - (s + t) * s ≤ 1 := by nlinarith
  rw [div_le_iff₀ hD0]
  have hn1 : t * Y ≤ t * (1 + δ) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
  have hn2 : (1 - (s + t) * s) * Z ≤ (1 - (s + t) * s) * δ := mul_le_mul_of_nonneg_left a1.2 hus
  have hn3 : (1 - (s + t) * s) * δ ≤ δ := by nlinarith
  have hn4 : t * δ ≤ t * (t / 500) := mul_le_mul_of_nonneg_left hδ ht0.le
  have hn5 : 2 * t * (97 / 100) ≤ 2 * t * ((1 - s ^ 2) * (1 - (s + t) ^ 2)) :=
    mul_le_mul_of_nonneg_left hD (by linarith)
  nlinarith

/-- The large frame coordinate of an endpoint is at least `9/10`. -/
theorem A_form_ge {s Y Z δ : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 10) (hδ : δ ≤ 1 / 100)
    (hY : |Y - 1| ≤ δ) (hZ : |Z| ≤ δ) : 9 / 10 ≤ (Y - s * Z) / (1 - s ^ 2) := by
  have a0 := abs_le.mp hY
  have a1 := abs_le.mp hZ
  have hD : 0 < 1 - s ^ 2 := by nlinarith
  have hD1 : 1 - s ^ 2 ≤ 1 := by nlinarith
  rw [le_div_iff₀ hD]
  have : s * Z ≤ s * δ := mul_le_mul_of_nonneg_left a1.2 hs0
  nlinarith

/-- The endpoint coordinates of a chosen frame in the tilted thin box. -/
theorem endpoint_facts {f : FlatFace μ} {g : RoadGeometry f} {s : ℚ} {π t : ℝ}
    (hpred : sourceFramePredicate f s π g) (hs : 0 < s) (hs10 : (s : ℝ) < 1 / 10) (ht : 0 < t)
    (ht1 : t ≤ 1 / 100) (hπt : 2 * (1 + sourceFrameBudget f) * π ≤ t / 500) (o : Fin 2) :
    9 / 10 ≤ orientedFrame g o (orientEnd f o) 0 ∧ orientedFrame g o (orientEnd f o) 0 ≤ 2 ∧
      (∀ i, eCoord (tiltedMatrix (s : ℝ) t) i (orientedFrame g o (orientEnd f o)) ≤ 3) ∧
      eCoord (tiltedMatrix (s : ℝ) t) 1 (orientedFrame g o (orientEnd f o)) ≤ 2 * t := by
  obtain ⟨da0, da1, db0, db1⟩ := endpoint_dev hpred hs10
  have hgs : (g.s : ℝ) = s := by rw [hpred.1]
  have hs0 : (0 : ℝ) ≤ s := by exact_mod_cast hs.le
  have hs' : (s : ℝ) ≤ 1 / 10 := hs10.le
  have hs2 : (1 - (s : ℝ) ^ 2) ≠ 0 := by nlinarith
  have hu2 : (1 - ((s : ℝ) + t) ^ 2) ≠ 0 := by nlinarith
  set δ := 2 * (1 + sourceFrameBudget f) * π with hδdef
  have hδ1 : δ ≤ 1 / 100 := by linarith
  have hoa : orientEnd f 0 = f.a := by simp [orientEnd]
  have hob : orientEnd f 1 = f.b := by simp [orientEnd]
  have ho : o = 0 ∨ o = 1 := by fin_cases o <;> simp
  have hnorm : ‖orientedFrame g o (orientEnd f o)‖ ≤ 2 := by
    refine norm_oriented_endpoint_le hgs hs0 hs' hδ1 o _ ?_
    rcases ho with rfl | rfl
    · rw [hoa]; exact Or.inl ⟨da0, da1⟩
    · rw [hob]; exact Or.inr ⟨db1, db0⟩
  have h3 : ∀ i, eCoord (tiltedMatrix (s : ℝ) t) i (orientedFrame g o (orientEnd f o)) ≤ 3 :=
    eCoord_le_three hs0 hs' ht.le ht1 _ hnorm
  have hup : orientedFrame g o (orientEnd f o) 0 ≤ 2 := by
    have := norm_le_pi_norm (orientedFrame g o (orientEnd f o)) 0
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self (orientedFrame g o (orientEnd f o) 0)]
  have e1 := (eCoord_tilted hs0 hs' ht.le ht1 (orientedFrame g o (orientEnd f o))).2
  rcases ho with rfl | rfl
  · have w0 : orientedFrame g 0 f.a 0 = abFrame g f.a 0 := orientedFrame_zero g 0 f.a
    have w1 : orientedFrame g 0 f.a 1 = abFrame g f.a 1 := by rw [orientedFrame_one]; rfl
    rw [hoa] at e1 h3 hup ⊢
    refine ⟨?_, hup, h3, ?_⟩
    · rw [w0, abFrame_zero, hgs]
      exact A_form_ge hs0 hs' hδ1 da0 da1
    · rw [e1, w0, w1, abFrame_zero, abFrame_one, hgs]
      calc _ = (t * g.frame f.a 0 + (1 - ((s : ℝ) + t) * s) * g.frame f.a 1) /
            ((1 - (s : ℝ) ^ 2) * (1 - ((s : ℝ) + t) ^ 2)) := by field_simp; ring
        _ ≤ 2 * t := small_form hs0 hs' ht ht1 hπt da0 da1
  · have w0 : orientedFrame g 1 f.b 0 = abFrame g f.b 1 := orientedFrame_zero g 1 f.b
    have w1 : orientedFrame g 1 f.b 1 = abFrame g f.b 0 := by rw [orientedFrame_one]; rfl
    rw [hob] at e1 h3 hup ⊢
    refine ⟨?_, hup, h3, ?_⟩
    · rw [w0, abFrame_one, hgs]
      exact A_form_ge hs0 hs' hδ1 db1 db0
    · rw [e1, w0, w1, abFrame_zero, abFrame_one, hgs]
      calc _ = (t * g.frame f.b 1 + (1 - ((s : ℝ) + t) * s) * g.frame f.b 0) /
            ((1 - (s : ℝ) ^ 2) * (1 - ((s : ℝ) + t) ^ 2)) := by field_simp; ring
        _ ≤ 2 * t := small_form hs0 hs' ht ht1 hπt db1 db0

/-- The length-power gap `(L + 1)α < L` for `L = ⌈2/(1-α)⌉ + 2`. -/
theorem lengthPower_gap {α : ℝ} (hα1 : α < 1) :
    (((⌈2 / (1 - α)⌉₊ + 2 : ℕ) : ℝ) + 1) * α < ((⌈2 / (1 - α)⌉₊ + 2 : ℕ) : ℝ) := by
  have hd : 0 < 1 - α := by linarith
  have hceil : 2 / (1 - α) ≤ (⌈2 / (1 - α)⌉₊ : ℝ) := Nat.le_ceil _
  have hmul : 2 / (1 - α) * (1 - α) = 2 := div_mul_cancel₀ _ hd.ne'
  have hprod := mul_le_mul_of_nonneg_right hceil hd.le
  push_cast
  linarith

/-- The rate facts from the witness relations and the endpoint coordinates. -/
theorem rateFacts_of {f : FlatFace μ} {o : Fin 2} {b : Plan f} {θ : Recipes.Access.ThinShape}
    {ch : ExtractionChoices} {φ : Plane ≃L[ℝ] (Fin 2 → ℝ)} {α Klen fb : ℝ}
    (hL : b.lengthPower = ⌈2 / (1 - α)⌉₊ + 2) (hα0 : 0 < α) (hα1 : α < 1) (hKlen : 1 ≤ Klen)
    (hK : 0 < ch.K) (hc₁ : 0 < ch.c₁) (hθh : 0 < ch.θh)
    (hlam : ch.lam = min (ch.c₁ / 2) 1 * ch.θh / 100)
    (hB : ch.B = 100 * (muMax μ + ‖f.h‖ + 1)) (hϱ : 0 < ch.ϱ) (hσ : 0 < ch.σ)
    (hbb : ch.bb = ch.σ) (hcμ : 0 < ch.cμ)
    (hεy : ch.εy = ch.σ * ch.V' / (100 * (1 + ch.σ / (ch.bb - ch.σ / 2))))
    (hεf : ch.εf = min (1 / 100) (min (ch.σ * ch.V' * ch.cμ /
      (1000 * (1 + ch.σ / (ch.bb - ch.σ / 2)) * (fb + 1)))
      (ch.A' * ch.cμ * ch.ϱ / (1000 * (fb + 1)))))
    (hdmod : 0 < ch.dmod) (hV : ch.V' = min (ch.A' / 2) (ch.δ / 100))
    (hA : ch.A' = min (b.a₀ / (100 * ((⌈2 * ch.K⌉₊ : ℝ) + 2)))
      (min (ch.η / (100 * ((b.q : ℝ) + 1) * ((⌈2 * ch.K⌉₊ : ℝ) + 2))) (b.c / 100)))
    (hδp : 0 < ch.δ) (hηp : 0 < ch.η) (hηc : ch.η ≤ b.c / 100)
    (hε : ch.ε = min (b.e / 100) (b.ν / 100))
    (hρs : ch.ρs = 1 + 2 * Geometry.frameStepBound φ)
    (he : 0 < b.e) (hν : 0 < b.ν) (ha₀ : 0 < b.a₀) (hc : b.c = 1 / 4) (hC : b.C = 4)
    (hs0 : 0 ≤ (b.g.s : ℝ)) (hs1 : (b.g.s : ℝ) ≤ 1)
    (hR : ch.R' = 10 * (fb + 1) * (max 0 Klen + 1) * (planeL1 f.a + planeL1 f.b + 1) / ch.σ + 1)
    (hfb : 0 ≤ fb) (hφ : ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ ≤ fb)
    (hH : θ.H = 10 * ch.K * (fb + 1))
    (hθc : θ.c = 1000000 * (fb + 1) ^ 4 * (max 0 Klen + 1) * (planeL1 f.a + planeL1 f.b + 1))
    (hE : matAbsSum θ.E ≤ 3)
    (hx0 : eCoord θ.E 0 (φ (orientEnd f o)) ≤ 3) (hx1 : eCoord θ.E 1 (φ (orientEnd f o)) ≤ 3)
    (hbox1 : eCoord θ.E 1 (φ (orientEnd f o)) < θ.δ)
    (hφe : 9 / 10 ≤ φ (orientEnd f o) 0) (hφe' : φ (orientEnd f o) 0 ≤ 2) :
    RateFacts b o θ ch φ α Klen := by
  have hF : 0 < fb + 1 := by linarith only [hfb]
  have hk3 : 1 + ch.σ / (ch.bb - ch.σ / 2) = 3 := by
    rw [hbb]
    have e : ch.σ - ch.σ / 2 = ch.σ / 2 := by ring
    rw [e, div_div_eq_mul_div, mul_div_cancel_left₀ _ hσ.ne']
    norm_num
  rw [hk3] at hεy hεf
  have hc4 : (0 : ℝ) < b.c := by rw [hc]; norm_num
  have hkk : (0 : ℝ) ≤ (⌈2 * ch.K⌉₊ : ℝ) := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤ (b.q : ℝ) := Nat.cast_nonneg _
  have hAp : 0 < ch.A' := by
    rw [hA]
    exact lt_min (div_pos ha₀ (by positivity))
      (lt_min (div_pos hηp (by positivity)) (div_pos hc4 (by norm_num)))
  have hVp : 0 < ch.V' := by rw [hV]; exact lt_min (half_pos hAp) (div_pos hδp (by norm_num))
  have hVA : ch.V' ≤ ch.A' / 2 := by rw [hV]; exact min_le_left _ _
  have hVδ : ch.V' ≤ ch.δ / 100 := by rw [hV]; exact min_le_right _ _
  have hA1 : ch.A' ≤ b.a₀ / (100 * ((⌈2 * ch.K⌉₊ : ℝ) + 2)) := by rw [hA]; exact min_le_left _ _
  have hA2 : ch.A' ≤ ch.η / (100 * ((b.q : ℝ) + 1) * ((⌈2 * ch.K⌉₊ : ℝ) + 2)) := by
    rw [hA]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hεe : ch.ε ≤ b.e / 100 := by rw [hε]; exact min_le_left _ _
  have hεν : ch.ε ≤ b.ν / 100 := by rw [hε]; exact min_le_right _ _
  have hε0 : 0 ≤ ch.ε := by
    rw [hε]; exact le_min (div_nonneg he.le (by norm_num)) (div_nonneg hν.le (by norm_num))
  have hεf1 : ch.εf ≤ ch.σ * ch.V' * ch.cμ / (1000 * 3 * (fb + 1)) := by
    rw [hεf]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hεf2 : ch.εf ≤ ch.A' * ch.cμ * ch.ϱ / (1000 * (fb + 1)) := by
    rw [hεf]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hεf0 : 0 ≤ ch.εf := by
    rw [hεf]
    refine le_min (by norm_num) (le_min ?_ ?_)
    · exact div_nonneg (mul_nonneg (mul_nonneg hσ.le hVp.le) hcμ.le) (by positivity)
    · exact div_nonneg (mul_nonneg (mul_nonneg hAp.le hcμ.le) hϱ.le) (by positivity)
  have hm : 0 < min (ch.c₁ / 2) 1 := lt_min (half_pos hc₁) one_pos
  have hmθ : 0 < min (ch.c₁ / 2) 1 * ch.θh := mul_pos hm hθh
  have hnφ0 : 0 ≤ ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ := norm_nonneg _
  have hvr : variationRate φ ch.σ ch.bb ch.εy b.g.s ch.cμ ch.εf ≤ ch.V' / 50 := by
    unfold variationRate
    rw [hk3]
    exact var_rate_le hσ (by norm_num) hVp hcμ hfb hs0 hs1 hnφ0 hφ hεy hεf1
  have hbf : badFineRate φ ch.εf ch.cμ ch.ϱ ≤ ch.A' / 1000 := by
    unfold badFineRate
    exact badFine_le hcμ hϱ hfb hnφ0 hφ hAp.le hεf2
  -- sizes
  have hfsb := frameStepBound_le hφ
  have hfsb1 := Geometry.one_le_frameStepBound φ
  have hla := planeL1_orientEnd_le f o
  have hla0 := planeL1_nonneg (orientEnd f o)
  have hPa := planeL1_nonneg f.a
  have hPb := planeL1_nonneg f.b
  have hKl : Klen ≤ max 0 Klen + 1 := by linarith only [le_max_right 0 Klen]
  have hKK : 1 ≤ max 0 Klen + 1 := by linarith only [le_max_left 0 Klen]
  have hPP : 1 ≤ planeL1 f.a + planeL1 f.b + 1 := by linarith only [hPa, hPb]
  have hQ : 1 ≤ (max 0 Klen + 1) * (planeL1 f.a + planeL1 f.b + 1) :=
    one_le_mul_of_one_le_of_one_le hKK hPP
  have hZ1 : Klen * (planeL1 (orientEnd f o) + 1) ≤
      (max 0 Klen + 1) * (planeL1 f.a + planeL1 f.b + 1) :=
    mul_le_mul hKl (by linarith only [hla]) (by linarith only [hla0]) (by linarith only [hKK])
  have hZ0 : 0 ≤ Klen * (planeL1 (orientEnd f o) + 1) :=
    mul_nonneg (by linarith only [hKlen]) (by linarith only [hla0])
  have hZ : Geometry.frameStepBound φ * (Klen * (planeL1 (orientEnd f o) + 1)) ≤
      (2 * fb + 1) * ((max 0 Klen + 1) * (planeL1 f.a + planeL1 f.b + 1)) :=
    mul_le_mul hfsb hZ1 hZ0 (by linarith only [hfb])
  have hZ' : 0 ≤ Geometry.frameStepBound φ * (Klen * (planeL1 (orientEnd f o) + 1)) :=
    mul_nonneg (by linarith only [hfsb1]) hZ0
  have hθcG : θ.c = 1000000 * ((fb + 1) ^ 4 *
      ((max 0 Klen + 1) * (planeL1 f.a + planeL1 f.b + 1))) := by rw [hθc]; ring
  have hG : 1 ≤ (fb + 1) ^ 4 * ((max 0 Klen + 1) * (planeL1 f.a + planeL1 f.b + 1)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hfb])) hQ
  -- the omitted columns
  have hk2 : 0 < (⌈2 * ch.K⌉₊ : ℝ) + 2 := by linarith only [hkk]
  have hcomb : (1 + (b.q : ℝ)) * ((⌈2 * ch.K⌉₊ : ℝ) + 1) * ch.A' ≤ ch.η / 100 := by
    have h1 : (1 + (b.q : ℝ)) * ((⌈2 * ch.K⌉₊ : ℝ) + 1) ≤
        (1 + (b.q : ℝ)) * ((⌈2 * ch.K⌉₊ : ℝ) + 2) :=
      mul_le_mul_of_nonneg_left (by linarith only []) (by linarith only [hq])
    have hpos : 0 < 100 * ((b.q : ℝ) + 1) * ((⌈2 * ch.K⌉₊ : ℝ) + 2) := by positivity
    calc (1 + (b.q : ℝ)) * ((⌈2 * ch.K⌉₊ : ℝ) + 1) * ch.A'
        ≤ (1 + (b.q : ℝ)) * ((⌈2 * ch.K⌉₊ : ℝ) + 2) * ch.A' :=
          mul_le_mul_of_nonneg_right h1 hAp.le
      _ ≤ (1 + (b.q : ℝ)) * ((⌈2 * ch.K⌉₊ : ℝ) + 2) *
          (ch.η / (100 * ((b.q : ℝ) + 1) * ((⌈2 * ch.K⌉₊ : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left hA2 (by positivity)
      _ = ch.η / 100 := by field_simp; ring
  have hφη : ch.η * (9 / 10) ≤ ch.η * φ (orientEnd f o) 0 := mul_le_mul_of_nonneg_left hφe hηp.le
  have hφδ : ch.δ * (9 / 10) ≤ ch.δ * φ (orientEnd f o) 0 := mul_le_mul_of_nonneg_left hφe hδp.le
  have hφε : ch.ε * φ (orientEnd f o) 0 ≤ ch.ε * 2 := mul_le_mul_of_nonneg_left hφe' hε0
  have hBn : 0 ≤ 100 * (muMax μ + ‖f.h‖ + 1) := by
    linarith only [AllPairs.muMax_nonneg μ, norm_nonneg f.h]
  have hBb : 2 * muMax μ + ‖f.h‖ ≤ 100 * (muMax μ + ‖f.h‖ + 1) := by
    linarith only [AllPairs.muMax_nonneg μ, norm_nonneg f.h]
  refine
    { L_ge := by rw [hL]; omega
      α_nonneg := hα0.le
      α_lt := hα1
      Lα := by rw [hL]; exact lengthPower_gap hα1
      Klen_nonneg := by linarith only [hKlen]
      K_pos := hK
      c₁_pos := hc₁
      θh_pos := hθh
      lam_nonneg := by rw [hlam]; exact div_nonneg hmθ.le (by norm_num)
      lam_small := by rw [hlam]; linarith only [hmθ]
      B_nonneg := by rw [hB]; exact hBn
      B_bound := fun S hS => B_bound_of f o (by rw [hB]; exact hBb) S hS
      ϱ_pos := hϱ
      σ_pos := hσ
      bb_gt := by rw [hbb]; linarith only [hσ]
      cμ_pos := hcμ
      εy_nonneg := by rw [hεy]; exact div_nonneg (mul_nonneg hσ.le hVp.le) (by norm_num)
      εf_nonneg := hεf0
      dmod_pos := hdmod
      δ_pos := hδp
      η_pos := hηp
      ε_nonneg := hε0
      ρs_nonneg := by rw [hρs]; linarith only [hfsb1]
      e_pos := he
      s_nonneg := hs0
      H_nonneg := by rw [hH]; exact mul_nonneg (mul_nonneg (by norm_num) hK.le) hF.le
      c_nonneg := by rw [hθcG]; linarith only [hG]
      frame_pos := by linarith only [hφe]
      var_rate := lt_of_le_of_lt hvr (by linarith only [hVp])
      marked_rate := by linarith only [hvr, hVA, hbf, hAp]
      size_rate := ?_
      irr := ?_
      omission := ?_
      var := by linarith only [hVδ, hδp, hφδ]
      count := ?_
      box0 := by rw [hθcG]; linarith only [hx0, hG]
      box1 := hbox1
      visit := ?_
      cols := by rw [hC]; linarith only [hφe']
      εe := by linarith only [hφε, hεe, he]
      εν := by rw [hC]; linarith only [hφε, hεν, hν] }
  · unfold rowSizeRate
    rw [hR]
    have h3 : ((b.g.s : ℝ) + 1) *
        (Geometry.frameStepBound φ * (Klen * (planeL1 (orientEnd f o) + 1))) ≤
        2 * ((2 * fb + 1) * ((max 0 Klen + 1) * (planeL1 f.a + planeL1 f.b + 1))) :=
      mul_le_mul (by linarith only [hs1]) hZ hZ' (by norm_num)
    have hY : 0 ≤ (max 0 Klen + 1) * (planeL1 f.a + planeL1 f.b + 1) := by linarith only [hQ]
    have h4 := mul_le_mul_of_nonneg_right
      (show 2 * (2 * fb + 1) ≤ 10 * (fb + 1) by linarith only [hfb]) hY
    have h5 : ((b.g.s : ℝ) + 1) *
        (Geometry.frameStepBound φ * (Klen * (planeL1 (orientEnd f o) + 1))) ≤
        10 * (fb + 1) * (max 0 Klen + 1) * (planeL1 f.a + planeL1 f.b + 1) := by
      have e : 10 * (fb + 1) * (max 0 Klen + 1) * (planeL1 f.a + planeL1 f.b + 1) =
          10 * (fb + 1) * ((max 0 Klen + 1) * (planeL1 f.a + planeL1 f.b + 1)) := by ring
      rw [e]
      linarith only [h3, h4]
    calc ((b.g.s : ℝ) + 1) *
          (Geometry.frameStepBound φ * (Klen * (planeL1 (orientEnd f o) + 1))) / ch.σ
        ≤ 10 * (fb + 1) * (max 0 Klen + 1) * (planeL1 f.a + planeL1 f.b + 1) / ch.σ :=
          div_le_div_of_nonneg_right h5 hσ.le
      _ < _ := lt_add_one _
  · have h1 : ((⌈2 * ch.K⌉₊ : ℝ) + 2) * ch.A' ≤ b.a₀ / 100 := by
      calc ((⌈2 * ch.K⌉₊ : ℝ) + 2) * ch.A'
          ≤ ((⌈2 * ch.K⌉₊ : ℝ) + 2) * (b.a₀ / (100 * ((⌈2 * ch.K⌉₊ : ℝ) + 2))) :=
            mul_le_mul_of_nonneg_left hA1 hk2.le
        _ = b.a₀ / 100 := by field_simp
    push_cast
    linarith only [h1, ha₀]
  · push_cast
    linarith only [hcomb, hφη, hηp]
  · push_cast
    rw [hc] at hηc ⊢
    linarith only [hcomb, hηc, hφe]
  · have h4 : 4 * θ.H * (Geometry.frameStepBound φ *
        (Klen * (planeL1 (orientEnd f o) + 1)) / ch.K) =
        40 * (fb + 1) * (Geometry.frameStepBound φ * (Klen * (planeL1 (orientEnd f o) + 1))) := by
      rw [hH]; field_simp; ring
    rw [h4, hθcG]
    refine visit_arith (matAbsSum_nonneg _) hE hx0 hx1 (by linarith only [hfb]) hQ ?_
    have := mul_le_mul_of_nonneg_right (show 2 * fb + 1 ≤ 2 * (fb + 1) by linarith only [])
      (by linarith only [hQ] : (0 : ℝ) ≤ (max 0 Klen + 1) * (planeL1 f.a + planeL1 f.b + 1))
    linarith only [hZ, this]

end Generic

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
  (f : FlatFace μ) (r : Request (sourceConstants hPF hp hMoment hμ f)) (o : Fin 2)

/-! ### The witness fields -/

theorem w_bb : ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).bb =
    ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).σ := rfl

theorem w_εy : ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).εy =
    ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).σ *
      ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).V' /
      (100 * (1 + ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).σ /
        (((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).bb -
          ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).σ / 2))) := rfl

theorem w_εf : ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).εf =
    min (1 / 100) (min (((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).σ *
      ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).V' *
      ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).cμ /
      (1000 * (1 + ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).σ /
        (((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).bb -
          ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).σ / 2)) * (sourceFrameBudget f + 1)))
      (((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).A' *
        ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).cμ *
        ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).ϱ / (1000 * (sourceFrameBudget f + 1)))) :=
  rfl

theorem w_V' : ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).V' =
    min (((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).A' / 2)
      (((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).δ / 100) := rfl

theorem w_A' : ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).A' =
    min ((sourceRequestData hPF hp hMoment hμ f r).1.a₀ /
      (100 * ((⌈2 * ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).K⌉₊ : ℝ) + 2)))
    (min (((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).η /
      (100 * (((sourceRequestData hPF hp hMoment hμ f r).1.q : ℝ) + 1) *
        ((⌈2 * ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).K⌉₊ : ℝ) + 2)))
      ((sourceRequestData hPF hp hMoment hμ f r).1.c / 100)) := rfl

theorem w_δ : ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).δ =
    min (rowTolerances (sourceRequestData hPF hp hMoment hμ f r).1.M₀
        (sourceRequestData hPF hp hMoment hμ f r).1.J 2 (rowPeriod 66)
        ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).ε).1
      ((sourceRequestData hPF hp hMoment hμ f r).1.ν / 100) := rfl

theorem w_η : ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).η =
    min (rowTolerances (sourceRequestData hPF hp hMoment hμ f r).1.M₀
        (sourceRequestData hPF hp hMoment hμ f r).1.J 2 (rowPeriod 66)
        ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).ε).2.1
      (min ((sourceRequestData hPF hp hMoment hμ f r).1.ν / 100)
        ((sourceRequestData hPF hp hMoment hμ f r).1.c / 100)) := rfl

theorem w_ε : ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).ε =
    min ((sourceRequestData hPF hp hMoment hμ f r).1.e / 100)
      ((sourceRequestData hPF hp hMoment hμ f r).1.ν / 100) := rfl

theorem w_ϱ : ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).ϱ =
    min ((r.s : ℝ) / 100000) (((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).σ / 1000) := rfl

theorem w_lam : ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).lam =
    min (((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).c₁ / 2) 1 *
      ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).θh / 100 := rfl

theorem w_K : ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).K =
    100 * ((candidateRadius 66 (sourceCandidates p) : ℝ) + 1) := rfl

theorem w_B : ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).B =
    100 * (muMax μ + ‖f.h‖ + 1) := rfl

theorem w_R' : ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).R' =
    10 * (sourceFrameBudget f + 1) * (max 0 (lengthConstant P F μ (min p 2)) + 1) *
      (planeL1 f.a + planeL1 f.b + 1) / ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).σ + 1 :=
  rfl

theorem w_ρs : ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).ρs =
    1 + 2 * Geometry.frameStepBound (orientedFrame (sourceRequestData hPF hp hMoment hμ f r).1.g o) :=
  rfl

theorem w_cμ : ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).cμ =
    Classical.epsilon fun d : ℝ => 0 < d ∧ ∀ x, d * ‖x‖ ≤ μ.1 x := rfl

theorem w_c : (sourceRequestData hPF hp hMoment hμ f r).1.c = 1 / 4 := rfl

theorem w_H : ((sourceRequestData hPF hp hMoment hμ f r).2.1 o).H =
    1000 * ((candidateRadius 66 (sourceCandidates p) : ℝ) + 1) * (sourceFrameBudget f + 1) := rfl

theorem w_thinc : ((sourceRequestData hPF hp hMoment hμ f r).2.1 o).c =
    1000000 * (sourceFrameBudget f + 1) ^ 4 * (max 0 (lengthConstant P F μ (min p 2)) + 1) *
      (planeL1 f.a + planeL1 f.b + 1) := rfl

theorem w_thinδ_pos : 0 < ((sourceRequestData hPF hp hMoment hμ f r).2.1 o).δ :=
  Recipes.Access.AccessConstants.thinWidth_pos _ _

theorem w_θh : ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).θh =
    min (1 / 2) (min (((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).κ' /
      (100 * (4 * matAbsSum ((sourceRequestData hPF hp hMoment hμ f r).2.1 o).E⁻¹ +
        ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).κ' + 1)))
      (1 / (100 * (8 * (|f.h (Recipes.Output.outputDirection
          (sourceRequestData hPF hp hMoment hμ f r).1.g o)| +
        |f.h (Recipes.Output.outputDirection (sourceRequestData hPF hp hMoment hμ f r).1.g
          (Recipes.Gauges.transverse o))|) + 1)))) := rfl

theorem w_H_K : ((sourceRequestData hPF hp hMoment hμ f r).2.1 o).H =
    10 * ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).K * (sourceFrameBudget f + 1) := by
  rw [w_H, w_K]; ring

/-! ### The rate facts of the source witness -/

/-- The row-law tolerances `δ, η` of the witness are positive (design pass 2). -/
theorem w_row_pos (he : 0 < (sourceRequestData hPF hp hMoment hμ f r).1.e)
    (hν : 0 < (sourceRequestData hPF hp hMoment hμ f r).1.ν) :
    0 < ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).δ ∧
      0 < ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).η := by
  have hεp : 0 < ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).ε := by
    rw [w_ε]
    exact lt_min (div_pos he (by norm_num)) (div_pos hν (by norm_num))
  have hM₀ : (1 : ℝ) ≤ (sourceRequestData hPF hp hMoment hμ f r).1.M₀ := le_max_left _ _
  have hrow := rowTolerances_spec (zero_le_one.trans hM₀)
    (sourceRequestData hPF hp hMoment hμ f r).1.J (by norm_num : 0 < 2) (rowPeriod 66) hεp
  constructor
  · rw [w_δ]
    exact lt_min hrow.1 (div_pos hν (by norm_num))
  · rw [w_η, w_c]
    exact lt_min hrow.2.1 (lt_min (div_pos hν (by norm_num)) (by norm_num))

/-- The rate facts of the witness, from the chosen frame (`source_frame_exists`), the positive cone
margins (`source_cone_margin_exists`) and the positive extreme-point modulus
(`source_extreme_modulus_exists`). -/
theorem source_rateFacts
    (hpred : sourceFramePredicate f r.s (sourceFramePrecision hPF hp hMoment hμ f r)
      (sourceRequestData hPF hp hMoment hμ f r).1.g)
    (hc₁ : 0 < ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).c₁)
    (hκ' : 0 < ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).κ')
    (hdmod : 0 < ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).dmod) :
    RateFacts (sourceRequestData hPF hp hMoment hμ f r).1 o
      ((sourceRequestData hPF hp hMoment hμ f r).2.1 o)
      ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o)
      (orientedFrame (sourceRequestData hPF hp hMoment hμ f r).1.g o)
      (Geometry.extractionChi (min p 2)) (lengthConstant P F μ (min p 2)) := by
  have hs10 : (r.s : ℝ) < 1 / 10 := lt_of_lt_of_le r.hsη (min_le_right _ _)
  have hs0 : (0 : ℝ) ≤ (r.s : ℝ) := by exact_mod_cast r.hs.le
  have hsp : (0 : ℝ) < (r.s : ℝ) := by exact_mod_cast r.hs
  have hfb := frameBudget_nonneg f
  have hgs : ((sourceRequestData hPF hp hMoment hμ f r).1.g.s : ℝ) = (r.s : ℝ) := by
    rw [hpred.1]
  have hH : (0 : ℝ) ≤ (sourceConstants hPF hp hMoment hμ f).Hstar := by
    show (0 : ℝ) ≤ 10 * ((sourceRadius hPF hp hMoment hμ : ℝ) + 1) + 1
    positivity
  have he : 0 < (sourceRequestData hPF hp hMoment hμ f r).1.e :=
    NumericClauses2.e_pos (NumericClauses2.zeta_pos r.hε hH) (Nat.cast_nonneg _)
  have hν : 0 < (sourceRequestData hPF hp hMoment hμ f r).1.ν := NumericClauses2.nu_pos he
  have ha₀ : 0 < (sourceRequestData hPF hp hMoment hμ f r).1.a₀ :=
    lt_min (by norm_num) (div_pos he (by positivity))
  have hσ : 0 < ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).σ :=
    one_div_pos.mpr (Nat.cast_pos.mpr (PNat.pos _))
  have hthin := w_thinδ_pos hPF hp hMoment hμ f r o
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = min (1 / 100)
      (((sourceRequestData hPF hp hMoment hμ f r).2.1 o).δ / (1000 * (sourceFrameBudget f + 1))) :=
    ⟨_, rfl⟩
  have ht : 0 < t := by rw [htdef]; exact tilt_pos hthin hfb
  have ht1 : t ≤ 1 / 100 := by rw [htdef]; exact min_le_left _ _
  have htδ : t ≤ ((sourceRequestData hPF hp hMoment hμ f r).2.1 o).δ /
      (1000 * (sourceFrameBudget f + 1)) := by
    rw [htdef]; exact min_le_right _ _
  have hπt : 2 * (1 + sourceFrameBudget f) * sourceFramePrecision hPF hp hMoment hμ f r ≤
      t / 500 := by
    rw [htdef]; exact precision_tilt (tilt_pos hthin hfb) hfb
  have hE : ((sourceRequestData hPF hp hMoment hμ f r).2.1 o).E = tiltedMatrix (r.s : ℝ) t := by
    rw [htdef]; rfl
  obtain ⟨hφe, hφe', hx, hx1⟩ := endpoint_facts hpred r.hs hs10 ht ht1 hπt o
  have hδ1000 : ((sourceRequestData hPF hp hMoment hμ f r).2.1 o).δ /
      (1000 * (sourceFrameBudget f + 1)) ≤ ((sourceRequestData hPF hp hMoment hμ f r).2.1 o).δ /
      1000 :=
    div_le_div_of_nonneg_left hthin.le (by norm_num) (by linarith only [hfb])
  have hbox1 : eCoord ((sourceRequestData hPF hp hMoment hμ f r).2.1 o).E 1
      (orientedFrame (sourceRequestData hPF hp hMoment hμ f r).1.g o (orientEnd f o)) <
      ((sourceRequestData hPF hp hMoment hμ f r).2.1 o).δ := by
    rw [hE]; linarith only [hx1, htδ, hδ1000, hthin]
  have hα := Geometry.extractionChi_bounds (lt_min hp one_lt_two)
  have hεp : 0 < ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).ε := by
    rw [w_ε]
    exact lt_min (div_pos he (by norm_num)) (div_pos hν (by norm_num))
  have hM₀ : (1 : ℝ) ≤ (sourceRequestData hPF hp hMoment hμ f r).1.M₀ := le_max_left _ _
  have hrow := rowTolerances_spec (zero_le_one.trans hM₀)
    (sourceRequestData hPF hp hMoment hμ f r).1.J (by norm_num : 0 < 2) (rowPeriod 66) hεp
  have hδp : 0 < ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).δ := by
    rw [w_δ]
    exact lt_min hrow.1 (div_pos hν (by norm_num))
  have hηp : 0 < ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).η := by
    rw [w_η, w_c]
    exact lt_min hrow.2.1 (lt_min (div_pos hν (by norm_num)) (by norm_num))
  have hηc : ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).η ≤
      (sourceRequestData hPF hp hMoment hμ f r).1.c / 100 := by
    rw [w_η]
    exact (min_le_right _ _).trans (min_le_right _ _)
  exact rateFacts_of (fb := sourceFrameBudget f) rfl hα.1 hα.2.2
    (one_le_lengthConstant P F μ (min p 2))
    (by rw [w_K]; positivity) hc₁
    (by rw [w_θh]; exact NumericClauses2.theta_pos hκ' (matAbsSum_nonneg _))
    (w_lam hPF hp hMoment hμ f r o) (w_B hPF hp hMoment hμ f r o)
    (by rw [w_ϱ]; exact lt_min (div_pos hsp (by norm_num)) (div_pos hσ (by norm_num)))
    hσ (w_bb hPF hp hMoment hμ f r o)
    (by rw [w_cμ]; exact (Classical.epsilon_spec (AhlbergHoffman.Convex.exists_pos_mul_norm_le μ.2)).1)
    (w_εy hPF hp hMoment hμ f r o) (w_εf hPF hp hMoment hμ f r o) hdmod
    (w_V' hPF hp hMoment hμ f r o) (w_A' hPF hp hMoment hμ f r o)
    hδp hηp hηc (w_ε hPF hp hMoment hμ f r o)
    (w_ρs hPF hp hMoment hμ f r o) he hν ha₀ rfl rfl
    (by rw [hgs]; exact hs0) (by rw [hgs]; linarith only [hs10])
    (w_R' hPF hp hMoment hμ f r o) hfb (hpred.2.2.2.2 o).1
    (w_H_K hPF hp hMoment hμ f r o) (w_thinc hPF hp hMoment hμ f r o)
    (by rw [hE]; exact matAbsSum_tilted_le hs0 hs10.le ht.le ht1)
    (by rw [hE]; exact hx 0) (by rw [hE]; exact hx 1) hbox1 hφe hφe'

end AhlbergHoffman.Strict.R415.Closure.Proofs.NumericChoice
