/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.OrderedStages
public import AhlbergHoffman.Strict.R415.Integrator.GeometryChoices
public import AhlbergHoffman.Strict.R415.Integrator.Frames
public import AhlbergHoffman.Strict.R415.Integrator.Templates
import Mathlib.Tactic

/-! # The final rational frame exists

Let `E` be the face matrix (columns `a`, `b`) and `M = ‖E⁻¹‖`. If `‖v − a‖, ‖w − b‖ ≤ η` with
`4ηM ≤ 1`, then `‖y‖ ≤ 2M ‖y₀ v + y₁ w‖` (`norm_le_of_near`): the coordinates of
`y₀ a + y₁ b` are `y`, and the perturbation costs at most `2η‖y‖`. For a geometry whose frame
sends `e₀ ↦ v`, `e₁ ↦ w` (`exists_nearby_geometry`, which also fixes the slope), the frame
therefore has norm at most `2M`, so:
* the transverse coordinate of each endpoint is at most `2M‖a − v‖ < π` (alignment);
* the oriented frames (a sheared frame with permuted coordinates, `‖abFrame x‖ ≤ 2‖frame x‖`)
  have norm at most `4M`, and their inverses at most `(1 + s)(‖v‖ + ‖w‖)`; both are below the
  face budget `100(1 + ‖E‖ + ‖E⁻¹‖)` (`frame_exists_of`).
-/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.NumericChoice

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Closure

variable {μ : PlaneNorm}

/-! ### The face matrix -/

/-- The face matrix, with columns `a` and `b`. -/
abbrev faceMatrix (f : FlatFace μ) : P4.PlaneMatrix := !![f.a 0, f.b 0; f.a 1, f.b 1]

theorem faceMatrix_det_ne (f : FlatFace μ) : (faceMatrix f).det ≠ 0 := by
  rw [Matrix.det_fin_two_of]
  intro hdet
  have ha : f.a ≠ 0 := by
    intro h
    have := f.norm_a
    rw [h, map_zero] at this
    exact zero_ne_one this
  obtain ⟨hha, hhb⟩ := Roads.face_form_endpoints f
  have aux : ∀ c d : ℝ, c ≠ 0 → c • f.b = d • f.a → False := by
    intro c d hc h
    have hb : f.b = (d / c) • f.a := by
      rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hh := congrArg f.h hb
    rw [map_smul, hha, hhb, smul_eq_mul, mul_one] at hh
    rw [← hh, one_smul] at hb
    exact f.a_ne_b hb.symm
  have e1 : f.a 1 • f.b = f.b 1 • f.a := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
      linear_combination -hdet
    · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
      ring
  have e0 : f.a 0 • f.b = f.b 0 • f.a := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
      ring
    · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
      linear_combination hdet
  by_cases h0 : f.a 0 = 0
  · have h1 : f.a 1 ≠ 0 := by
      intro h1
      apply ha
      ext i
      fin_cases i <;> simp [h0, h1]
    exact aux (f.a 1) (f.b 1) h1 e1
  · exact aux (f.a 0) (f.b 0) h0 e0

theorem faceMatrix_isUnit (f : FlatFace μ) : IsUnit (faceMatrix f).det :=
  (faceMatrix_det_ne f).isUnit

/-- Coordinates of a point in the basis `(a, b)`. -/
def faceCoord (f : FlatFace μ) (x : Plane) : Fin 2 → ℝ :=
  (faceMatrix f)⁻¹.mulVec (fun i => x i)

theorem faceMatrix_mulVec (f : FlatFace μ) (y : Fin 2 → ℝ) :
    (faceMatrix f).mulVec y = fun i => (y 0 • f.a + y 1 • f.b) i := by
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, faceMatrix] <;> ring

theorem faceCoord_comb (f : FlatFace μ) (y : Fin 2 → ℝ) :
    faceCoord f (y 0 • f.a + y 1 • f.b) = y := by
  unfold faceCoord
  rw [← faceMatrix_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (faceMatrix_isUnit f),
    Matrix.one_mulVec]

theorem faceCoord_norm_le (f : FlatFace μ) (x : Plane) :
    ‖faceCoord f x‖ ≤ ‖P4.matrixMap (faceMatrix f)⁻¹‖ * ‖x‖ := by
  have h1 : ‖faceCoord f x‖ ≤ ‖P4.matrixMap (faceMatrix f)⁻¹‖ * ‖(fun i => x i : Fin 2 → ℝ)‖ :=
    (P4.matrixMap (faceMatrix f)⁻¹).le_opNorm _
  have h2 : ‖(fun i => x i : Fin 2 → ℝ)‖ ≤ ‖x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => PiLp.norm_apply_le x i
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))

/-- **Perturbed coordinates.** -/
theorem norm_le_of_near (f : FlatFace μ) {v w : Plane} {η : ℝ} (hv : ‖v - f.a‖ ≤ η)
    (hw : ‖w - f.b‖ ≤ η) (hη : 4 * η * ‖P4.matrixMap (faceMatrix f)⁻¹‖ ≤ 1)
    (y : Fin 2 → ℝ) :
    ‖y‖ ≤ 2 * ‖P4.matrixMap (faceMatrix f)⁻¹‖ * ‖y 0 • v + y 1 • w‖ := by
  set M := ‖P4.matrixMap (faceMatrix f)⁻¹‖ with hMdef
  have hM : 0 ≤ M := norm_nonneg _
  have h1 : ‖y‖ ≤ M * ‖y 0 • f.a + y 1 • f.b‖ := by
    have := faceCoord_norm_le f (y 0 • f.a + y 1 • f.b)
    rwa [faceCoord_comb] at this
  have h0 : |y 0| ≤ ‖y‖ := by
    have := norm_le_pi_norm y 0
    rwa [Real.norm_eq_abs] at this
  have h1' : |y 1| ≤ ‖y‖ := by
    have := norm_le_pi_norm y 1
    rwa [Real.norm_eq_abs] at this
  have hdiff : ‖(y 0 • f.a + y 1 • f.b) - (y 0 • v + y 1 • w)‖ ≤ 2 * η * ‖y‖ := by
    have he : (y 0 • f.a + y 1 • f.b) - (y 0 • v + y 1 • w) =
        y 0 • (f.a - v) + y 1 • (f.b - w) := by module
    rw [he]
    calc ‖y 0 • (f.a - v) + y 1 • (f.b - w)‖
        ≤ ‖y 0 • (f.a - v)‖ + ‖y 1 • (f.b - w)‖ := norm_add_le _ _
      _ = |y 0| * ‖f.a - v‖ + |y 1| * ‖f.b - w‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ‖y‖ * η + ‖y‖ * η := by
          rw [norm_sub_rev f.a v, norm_sub_rev f.b w]
          exact add_le_add (mul_le_mul h0 hv (norm_nonneg _) (norm_nonneg _))
            (mul_le_mul h1' hw (norm_nonneg _) (norm_nonneg _))
      _ = 2 * η * ‖y‖ := by ring
  have htri : ‖y 0 • f.a + y 1 • f.b‖ ≤ ‖y 0 • v + y 1 • w‖ + 2 * η * ‖y‖ := by
    calc ‖y 0 • f.a + y 1 • f.b‖
        = ‖(y 0 • v + y 1 • w) + ((y 0 • f.a + y 1 • f.b) - (y 0 • v + y 1 • w))‖ := by
          congr 1
          abel
      _ ≤ ‖y 0 • v + y 1 • w‖ + ‖(y 0 • f.a + y 1 • f.b) - (y 0 • v + y 1 • w)‖ :=
          norm_add_le _ _
      _ ≤ ‖y 0 • v + y 1 • w‖ + 2 * η * ‖y‖ := by linarith
  have h2 := mul_le_mul_of_nonneg_left htri hM
  have h3 := mul_le_mul_of_nonneg_right hη (norm_nonneg y)
  linarith only [h1, h2, h3]

/-! ### Euclidean norms and the face matrix -/

theorem eucl_norm_le (x : Plane) : ‖x‖ ≤ |x 0| + |x 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [sq_abs, sq_abs]
  linarith only [sq_abs (x 0), sq_abs (x 1), mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1))]

theorem abs_endpoint_le (f : FlatFace μ) (i : Fin 2) :
    |f.a i| ≤ ‖P4.matrixMap (faceMatrix f)‖ ∧ |f.b i| ≤ ‖P4.matrixMap (faceMatrix f)‖ := by
  have hcol : ∀ j : Fin 2, ‖P4.matrixMap (faceMatrix f) (Pi.single j 1)‖ ≤
      ‖P4.matrixMap (faceMatrix f)‖ := fun j => by
    have := (P4.matrixMap (faceMatrix f)).le_opNorm (Pi.single j 1)
    have hs : ‖(Pi.single j (1 : ℝ) : Fin 2 → ℝ)‖ = 1 := by
      rw [Pi.norm_single, norm_one]
    rwa [hs, mul_one] at this
  have ha : |f.a i| ≤ ‖P4.matrixMap (faceMatrix f) (Pi.single 0 1)‖ := by
    have := norm_le_pi_norm (P4.matrixMap (faceMatrix f) (Pi.single 0 1)) i
    rw [Real.norm_eq_abs] at this
    refine le_trans (le_of_eq ?_) this
    rw [P4.matrixMap_apply]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, faceMatrix]
  have hb : |f.b i| ≤ ‖P4.matrixMap (faceMatrix f) (Pi.single 1 1)‖ := by
    have := norm_le_pi_norm (P4.matrixMap (faceMatrix f) (Pi.single 1 1)) i
    rw [Real.norm_eq_abs] at this
    refine le_trans (le_of_eq ?_) this
    rw [P4.matrixMap_apply]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, faceMatrix]
  exact ⟨ha.trans (hcol 0), hb.trans (hcol 1)⟩

theorem norm_endpoint_le (f : FlatFace μ) :
    ‖f.a‖ ≤ 2 * ‖P4.matrixMap (faceMatrix f)‖ ∧ ‖f.b‖ ≤ 2 * ‖P4.matrixMap (faceMatrix f)‖ := by
  have h0 := abs_endpoint_le f 0
  have h1 := abs_endpoint_le f 1
  exact ⟨(eucl_norm_le f.a).trans (by linarith [h0.1, h1.1]),
    (eucl_norm_le f.b).trans (by linarith [h0.2, h1.2])⟩

/-! ### Frames -/

variable {f : FlatFace μ}

theorem frame_symm_apply (g : RoadGeometry f) (y : Fin 2 → ℝ) :
    g.frame.symm y = y 0 • g.frame.symm (Pi.single 0 1) + y 1 • g.frame.symm (Pi.single 1 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  funext i
  fin_cases i <;> simp

theorem norm_orientedFrame_le (g : RoadGeometry f) (o : Fin 2) (x : Plane) :
    ‖orientedFrame g o x‖ ≤ ‖abFrame g x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  fin_cases i
  · rw [Fin.zero_eta, orientedFrame_zero]
    exact norm_le_pi_norm _ _
  · rw [Fin.mk_one, orientedFrame_one]
    exact norm_le_pi_norm _ _

theorem norm_abFrame_le_oriented (g : RoadGeometry f) (o : Fin 2) (x : Plane) :
    ‖abFrame g x‖ ≤ ‖orientedFrame g o x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  have h0 := norm_le_pi_norm (orientedFrame g o x) 0
  have h1 := norm_le_pi_norm (orientedFrame g o x) 1
  rw [orientedFrame_zero] at h0
  rw [orientedFrame_one] at h1
  fin_cases o <;> fin_cases i
  · exact h0
  · exact h1
  · exact h1
  · exact h0

theorem norm_frame_le_abFrame (g : RoadGeometry f) (x : Plane) :
    ‖g.frame x‖ ≤ (1 + (g.s : ℝ)) * ‖abFrame g x‖ := by
  have hs0 : (0 : ℝ) ≤ g.s := by exact_mod_cast g.s_pos.le
  have hs1 : (g.s : ℝ) < 1 / 4 := Deterministic.Slots.geometry_s_lt_real g
  have hd : (1 - (g.s : ℝ) ^ 2) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hs0 (hs1.trans (by norm_num)) two_ne_zero)).ne'
  have e0 : g.frame x 0 = abFrame g x 0 + (g.s : ℝ) * abFrame g x 1 := by
    rw [abFrame_zero, abFrame_one]
    field_simp
    ring
  have e1 : g.frame x 1 = (g.s : ℝ) * abFrame g x 0 + abFrame g x 1 := by
    rw [abFrame_zero, abFrame_one]
    field_simp
    ring
  have a0 : |abFrame g x 0| ≤ ‖abFrame g x‖ := by
    have := norm_le_pi_norm (abFrame g x) 0
    rwa [Real.norm_eq_abs] at this
  have a1 : |abFrame g x 1| ≤ ‖abFrame g x‖ := by
    have := norm_le_pi_norm (abFrame g x) 1
    rwa [Real.norm_eq_abs] at this
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  fin_cases i
  · rw [Fin.zero_eta, e0]
    calc |abFrame g x 0 + (g.s : ℝ) * abFrame g x 1| ≤ |abFrame g x 0| + (g.s : ℝ) * |abFrame g x 1| := by
          rw [← abs_of_nonneg hs0, ← abs_mul, abs_of_nonneg hs0]
          exact abs_add_le _ _
      _ ≤ (1 + (g.s : ℝ)) * ‖abFrame g x‖ := by
          linarith only [a0, mul_le_mul_of_nonneg_left a1 hs0]
  · rw [Fin.mk_one, e1]
    calc |(g.s : ℝ) * abFrame g x 0 + abFrame g x 1| ≤ (g.s : ℝ) * |abFrame g x 0| + |abFrame g x 1| := by
          rw [← abs_of_nonneg hs0, ← abs_mul, abs_of_nonneg hs0]
          exact abs_add_le _ _
      _ ≤ (1 + (g.s : ℝ)) * ‖abFrame g x‖ := by
          linarith only [a1, mul_le_mul_of_nonneg_left a0 hs0]

/-! ### Existence of the final frame -/

/-- **A rational frame matching both endpoints within any positive precision, aligned with
them, with bounded norms.** -/
theorem frame_exists_of (f : FlatFace μ) (s : ℚ) (hs : 0 < s) (hs10 : (s : ℝ) < 1 / 10)
    {π : ℝ} (hπ : 0 < π) : ∃ g : RoadGeometry f, sourceFramePredicate f s π g := by
  set M := ‖P4.matrixMap (faceMatrix f)⁻¹‖ with hMdef
  set N := ‖P4.matrixMap (faceMatrix f)‖ with hNdef
  have hM : 0 ≤ M := norm_nonneg _
  have hN : 0 ≤ N := norm_nonneg _
  set π' := min π 1 with hπ'def
  have hπ'0 : 0 < π' := lt_min hπ one_pos
  have hπ'π : π' ≤ π := min_le_left _ _
  have hπ'1 : π' ≤ 1 := min_le_right _ _
  set η := π' / (8 * (M + 1)) with hηdef
  have hη : 0 < η := div_pos hπ'0 (by linarith only [hM])
  have hηM : η * (8 * (M + 1)) = π' := by
    rw [hηdef]
    field_simp
  have hs4 : s < 1 / 4 := by
    have h : ((s : ℚ) : ℝ) < ((1 / 4 : ℚ) : ℝ) := by push_cast; linarith
    exact Rat.cast_lt.mp h
  obtain ⟨g, hgs, hva, hwb⟩ := exists_nearby_geometry f s hs hs4 η hη
  set v := g.frame.symm (Pi.single 0 1) with hvdef
  set w := g.frame.symm (Pi.single 1 1) with hwdef
  have h4 : 4 * η * M ≤ 1 := by linarith only [hπ'1, hη, hηM]
  have key : ∀ y : Fin 2 → ℝ, ‖y‖ ≤ 2 * M * ‖g.frame.symm y‖ := fun y => by
    rw [frame_symm_apply g y]
    exact norm_le_of_near f hva.le hwb.le h4 y
  have hframe : ∀ x : Plane, ‖g.frame x‖ ≤ 2 * M * ‖x‖ := fun x => by
    have := key (g.frame x)
    rwa [g.frame.symm_apply_apply] at this
  have h2Mη : 2 * M * η < π := by linarith only [hπ, hπ'π, hη, hηM]
  have hfb : sourceFrameBudget f = 100 * (1 + N + M) := rfl
  have hηπ : η ≤ π := by linarith only [hπ, hπ'π, hηM, mul_nonneg hM hη.le]
  refine ⟨g, hgs, lt_of_lt_of_le hva hηπ, lt_of_lt_of_le hwb hηπ, ?_, ?_⟩
  · -- alignment of both endpoints
    have halign : ∀ (u z : Plane) (i j : Fin 2), g.frame z = Pi.single i 1 → j ≠ i →
        ‖u - z‖ < η → |g.frame u j| < π := by
      intro u z i j hz hij hu
      have he : g.frame u j = g.frame (u - z) j := by
        rw [map_sub, Pi.sub_apply, hz, Pi.single_eq_of_ne hij, sub_zero]
      rw [he]
      calc |g.frame (u - z) j| ≤ ‖g.frame (u - z)‖ := by
            rw [← Real.norm_eq_abs]
            exact norm_le_pi_norm _ j
        _ ≤ 2 * M * ‖u - z‖ := hframe _
        _ ≤ 2 * M * η := by gcongr
        _ < π := h2Mη
    intro o
    fin_cases o
    · exact halign f.a v 0 1 (g.frame.apply_symm_apply _) (by decide)
        (by rwa [norm_sub_rev])
    · exact halign f.b w 1 0 (g.frame.apply_symm_apply _) (by decide)
        (by rwa [norm_sub_rev])
  · intro o
    have hs0 : (0 : ℝ) ≤ g.s := by exact_mod_cast g.s_pos.le
    have hgs' : (g.s : ℝ) < 1 / 10 := by rw [hgs]; exact hs10
    constructor
    · rw [hfb]
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith only [hM, hN]) fun x => ?_
      calc ‖(orientedFrame g o : Plane →L[ℝ] (Fin 2 → ℝ)) x‖ ≤ ‖abFrame g x‖ :=
            norm_orientedFrame_le g o x
        _ ≤ 2 * ‖g.frame x‖ := norm_abFrame_le_two g x
        _ ≤ 2 * (2 * M * ‖x‖) := by gcongr; exact hframe x
        _ ≤ 100 * (1 + N + M) * ‖x‖ := by
            linarith only [norm_nonneg x, mul_nonneg hM (norm_nonneg x), mul_nonneg hN (norm_nonneg x)]
    · rw [hfb]
      have hv : ‖v‖ ≤ 2 * N + 1 := by
        have := norm_endpoint_le f
        have h1 : ‖v‖ ≤ ‖f.a‖ + ‖v - f.a‖ := by
          calc ‖v‖ = ‖f.a + (v - f.a)‖ := by congr 1; abel
            _ ≤ ‖f.a‖ + ‖v - f.a‖ := norm_add_le _ _
        linarith only [hπ'1, hηM, hva, this.1, h1, mul_nonneg hM hη.le]
      have hw : ‖w‖ ≤ 2 * N + 1 := by
        have := norm_endpoint_le f
        have h1 : ‖w‖ ≤ ‖f.b‖ + ‖w - f.b‖ := by
          calc ‖w‖ = ‖f.b + (w - f.b)‖ := by congr 1; abel
            _ ≤ ‖f.b‖ + ‖w - f.b‖ := norm_add_le _ _
        linarith only [hπ'1, hηM, hwb, this.2, h1, mul_nonneg hM hη.le]
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith only [hM, hN]) fun z => ?_
      set x := (orientedFrame g o).symm z with hxdef
      have hz : orientedFrame g o x = z := (orientedFrame g o).apply_symm_apply z
      change ‖x‖ ≤ 100 * (1 + N + M) * ‖z‖
      set y := g.frame x with hydef
      have hxy : x = y 0 • v + y 1 • w := by
        rw [hydef, ← frame_symm_apply g, g.frame.symm_apply_apply]
      have hy0 : |y 0| ≤ ‖y‖ := by
        have := norm_le_pi_norm y 0
        rwa [Real.norm_eq_abs] at this
      have hy1 : |y 1| ≤ ‖y‖ := by
        have := norm_le_pi_norm y 1
        rwa [Real.norm_eq_abs] at this
      have hx : ‖x‖ ≤ ‖y‖ * (‖v‖ + ‖w‖) := by
        rw [hxy]
        calc ‖y 0 • v + y 1 • w‖ ≤ ‖y 0 • v‖ + ‖y 1 • w‖ := norm_add_le _ _
          _ = |y 0| * ‖v‖ + |y 1| * ‖w‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ ‖y‖ * ‖v‖ + ‖y‖ * ‖w‖ := add_le_add
              (mul_le_mul_of_nonneg_right hy0 (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hy1 (norm_nonneg _))
          _ = ‖y‖ * (‖v‖ + ‖w‖) := by ring
      have hy : ‖y‖ ≤ (1 + (g.s : ℝ)) * ‖z‖ := by
        calc ‖y‖ ≤ (1 + (g.s : ℝ)) * ‖abFrame g x‖ := norm_frame_le_abFrame g x
          _ ≤ (1 + (g.s : ℝ)) * ‖orientedFrame g o x‖ := by
              gcongr
              exact norm_abFrame_le_oriented g o x
          _ = (1 + (g.s : ℝ)) * ‖z‖ := by rw [hz]
      have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
      have hvw : 0 ≤ ‖v‖ + ‖w‖ := by positivity
      have hb : (1 + (g.s : ℝ)) * (4 * N + 2) ≤ 100 * (1 + N + M) := by
        linarith only [hM, hN, hgs', mul_le_mul_of_nonneg_left hgs'.le hN]
      calc ‖x‖ ≤ ‖y‖ * (‖v‖ + ‖w‖) := hx
        _ ≤ ((1 + (g.s : ℝ)) * ‖z‖) * (4 * N + 2) :=
            mul_le_mul hy (by linarith) hvw (by positivity)
        _ = ‖z‖ * ((1 + (g.s : ℝ)) * (4 * N + 2)) := by ring
        _ ≤ ‖z‖ * (100 * (1 + N + M)) := mul_le_mul_of_nonneg_left hb hz0
        _ = 100 * (1 + N + M) * ‖z‖ := by ring

/-! ### Positivity of the source precision -/

theorem epsy_pos {σ V : ℝ} (hσ : 0 < σ) (hV : 0 < V) :
    0 < σ * V / (100 * (1 + σ / (σ - σ / 2))) := by
  have h : 0 < σ - σ / 2 := by linarith
  positivity

theorem tilt_pos {t fb : ℝ} (ht : 0 < t) (hfb : 0 ≤ fb) : 0 < min (1 / 100) (t / (1000 * (fb + 1))) :=
  lt_min (by norm_num) (by positivity)

theorem precision_pos {a b η fb : ℝ} (ha : 0 < a) (hb : 0 < b) (hη : 0 < η) (hfb : 0 ≤ fb) :
    0 < min (min a b) (min η 1) / (10000 * (fb + 1) ^ 6) :=
  div_pos (lt_min (lt_min ha hb) (lt_min hη one_pos)) (by positivity)

theorem frameBudget_nonneg (f : FlatFace μ) : 0 ≤ sourceFrameBudget f := by
  unfold sourceFrameBudget
  positivity

end AhlbergHoffman.Strict.R415.Closure.Proofs.NumericChoice
