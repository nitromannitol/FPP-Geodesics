/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericChoice.FrameExists
public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Thin
public import AhlbergHoffman.Strict.R415.Closure.Defs.UniformDesign
public import AhlbergHoffman.Strict.MI.AllPairs.Geometry
import Mathlib.Tactic

/-! # The chosen frame at the face endpoints

A frame satisfying `sourceFramePredicate f s π g` sends `a` and `b` within `δ = 2(1 + fb)π` of
`e₀` and `e₁` (`endpoint_dev`): the transverse coordinates are aligned within `π`, and
`frame(a) − e₀ = frame(a − v)` with `‖frame‖ ≤ (1 + s) fb`. The tilted matrix
`E = [[1, −u], [−u, 1]]`, `u = s + t`, has `E⁻¹ = [[1, u], [u, 1]]/(1 − u²)` (`eCoord_tilted`).
In the sheared frame `A = (frame − s·swap frame)/(1 − s²)`, the four `E`-coordinates of the
endpoints are `(t y₀ + (1 − us) y₁)/D` and `((1 − us) y₀ + t y₁)/D` with `D = (1 − s²)(1 − u²)`,
so they are at least `t/2` when `δ ≤ t/500` (`coord_lower`), and the oriented endpoint images
have norm at most `2`.
-/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.NumericChoice

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Closure
  AhlbergHoffman.Strict.R415.Recipes.Extraction

variable {μ : PlaneNorm}

/-! ### The tilted matrix -/

theorem tiltedMatrix_eq {s t : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 10) :
    tiltedMatrix s t = !![1, -(s + t); -(s + t), 1] := by
  unfold tiltedMatrix
  rw [max_eq_right hs0, min_eq_right hs]

theorem eCoord_tilted {s t : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 10) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 100)
    (w : Fin 2 → ℝ) :
    eCoord (tiltedMatrix s t) 0 w = (w 0 + (s + t) * w 1) / (1 - (s + t) ^ 2) ∧
      eCoord (tiltedMatrix s t) 1 w = ((s + t) * w 0 + w 1) / (1 - (s + t) ^ 2) := by
  have hu : (1 - (s + t) ^ 2) ≠ 0 := by nlinarith
  set c : Fin 2 → ℝ := ![(w 0 + (s + t) * w 1) / (1 - (s + t) ^ 2),
    ((s + t) * w 0 + w 1) / (1 - (s + t) ^ 2)] with hcdef
  have hE : Matrix.mulVec (tiltedMatrix s t) c = w := by
    rw [tiltedMatrix_eq hs0 hs]
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hcdef] <;> field_simp <;>
      ring
  have hdet : IsUnit (tiltedMatrix s t).det := by
    rw [tiltedMatrix_eq hs0 hs, Matrix.det_fin_two_of]
    exact Ne.isUnit (by nlinarith)
  have hc : Matrix.mulVec (tiltedMatrix s t)⁻¹ w = c := by
    rw [← hE, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  unfold eCoord
  rw [hc]
  exact ⟨rfl, rfl⟩

theorem eCoord_comb (E : P4.PlaneMatrix) (i : Fin 2) (α β : ℝ) (v w : Fin 2 → ℝ) :
    eCoord E i (α • v + β • w) = α * eCoord E i v + β * eCoord E i w := by
  unfold eCoord
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  rfl

/-! ### Coordinate lower bounds -/

theorem coord_lower {s t y0 y1 δ : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 10) (ht0 : 0 < t)
    (ht : t ≤ 1 / 100) (hδ : δ ≤ t / 500) (h0 : |y0 - 1| ≤ δ) (h1 : |y1| ≤ δ) :
    t / 2 ≤ (t * y0 + (1 - (s + t) * s) * y1) / ((1 - s ^ 2) * (1 - (s + t) ^ 2)) ∧
      t / 2 ≤ ((1 - (s + t) * s) * y0 + t * y1) / ((1 - s ^ 2) * (1 - (s + t) ^ 2)) := by
  have a0 := abs_le.mp h0
  have a1 := abs_le.mp h1
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans h1
  have hD0 : 0 < (1 - s ^ 2) * (1 - (s + t) ^ 2) := by
    have : 0 < 1 - s ^ 2 := by nlinarith
    have : 0 < 1 - (s + t) ^ 2 := by nlinarith
    positivity
  have hD1 : (1 - s ^ 2) * (1 - (s + t) ^ 2) ≤ 1 := by
    have h1' : 1 - s ^ 2 ≤ 1 := by nlinarith
    have h2' : 1 - (s + t) ^ 2 ≤ 1 := by nlinarith
    have : 0 ≤ 1 - (s + t) ^ 2 := by nlinarith
    nlinarith
  have hus : 0 ≤ 1 - (s + t) * s := by nlinarith
  have hus1 : 1 - (s + t) * s ≤ 1 := by nlinarith
  constructor
  · rw [le_div_iff₀ hD0]
    have hn : t / 2 ≤ t * y0 + (1 - (s + t) * s) * y1 := by nlinarith
    nlinarith
  · rw [le_div_iff₀ hD0]
    have hn : t / 2 ≤ (1 - (s + t) * s) * y0 + t * y1 := by nlinarith
    nlinarith

theorem coord_upper {s y0 y1 δ : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 10) (hδ : δ ≤ 1 / 100)
    (h0 : |y0 - 1| ≤ δ) (h1 : |y1| ≤ δ) :
    |(y0 - s * y1) / (1 - s ^ 2)| ≤ 2 ∧ |(y1 - s * y0) / (1 - s ^ 2)| ≤ 2 := by
  have a0 := abs_le.mp h0
  have a1 := abs_le.mp h1
  have hD : 0 < 1 - s ^ 2 := by nlinarith
  have hD' : 99 / 100 ≤ 1 - s ^ 2 := by nlinarith
  constructor <;> rw [abs_div, abs_of_pos hD, div_le_iff₀ hD, abs_le] <;> constructor <;> nlinarith

/-! ### Endpoint deviations of a chosen frame -/

variable {f : FlatFace μ}

theorem endpoint_dev {g : RoadGeometry f} {s : ℚ} {π : ℝ}
    (hpred : sourceFramePredicate f s π g) (hs10 : (s : ℝ) < 1 / 10) :
    |g.frame f.a 0 - 1| ≤ 2 * (1 + sourceFrameBudget f) * π ∧
      |g.frame f.a 1| ≤ 2 * (1 + sourceFrameBudget f) * π ∧
      |g.frame f.b 0| ≤ 2 * (1 + sourceFrameBudget f) * π ∧
      |g.frame f.b 1 - 1| ≤ 2 * (1 + sourceFrameBudget f) * π := by
  obtain ⟨hgs, hva, hwb, hal, hnorm⟩ := hpred
  have hfb := frameBudget_nonneg f
  have hs0 : (0 : ℝ) ≤ g.s := by exact_mod_cast g.s_pos.le
  have hgs' : (g.s : ℝ) < 1 / 10 := by rw [hgs]; exact hs10
  have hπ : 0 ≤ π := (norm_nonneg _).trans hva.le
  have hframe : ∀ x : Plane, ‖g.frame x‖ ≤ 2 * (1 + sourceFrameBudget f) * ‖x‖ := fun x => by
    have h1 := norm_frame_le_abFrame g x
    have h2 := norm_abFrame_le_oriented g 0 x
    have h3 : ‖orientedFrame g 0 x‖ ≤ sourceFrameBudget f * ‖x‖ :=
      ((orientedFrame g 0 : Plane →L[ℝ] (Fin 2 → ℝ)).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hnorm 0).1 (norm_nonneg _))
    have hx := norm_nonneg x
    have hc : (1 + (g.s : ℝ)) * sourceFrameBudget f ≤ 2 * (1 + sourceFrameBudget f) := by nlinarith
    calc ‖g.frame x‖ ≤ (1 + (g.s : ℝ)) * ‖abFrame g x‖ := h1
      _ ≤ (1 + (g.s : ℝ)) * (sourceFrameBudget f * ‖x‖) := by gcongr; exact h2.trans h3
      _ = ((1 + (g.s : ℝ)) * sourceFrameBudget f) * ‖x‖ := by ring
      _ ≤ 2 * (1 + sourceFrameBudget f) * ‖x‖ := mul_le_mul_of_nonneg_right hc hx
  have hdev : ∀ (u z : Plane) (i : Fin 2), g.frame z = Pi.single i 1 → ‖z - u‖ < π →
      |g.frame u i - 1| ≤ 2 * (1 + sourceFrameBudget f) * π := by
    intro u z i hz hu
    have he : g.frame u i - 1 = g.frame (u - z) i := by
      rw [map_sub, Pi.sub_apply, hz, Pi.single_eq_same]
    rw [he]
    calc |g.frame (u - z) i| ≤ ‖g.frame (u - z)‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_le_pi_norm _ i
      _ ≤ 2 * (1 + sourceFrameBudget f) * ‖u - z‖ := hframe _
      _ ≤ 2 * (1 + sourceFrameBudget f) * π := by
          gcongr
          rw [norm_sub_rev]
          exact hu.le
  have hπ' : π ≤ 2 * (1 + sourceFrameBudget f) * π := by nlinarith
  refine ⟨hdev f.a _ 0 (g.frame.apply_symm_apply _) hva, ?_, ?_,
    hdev f.b _ 1 (g.frame.apply_symm_apply _) hwb⟩
  · have := hal 0
    simp only [orientEnd, Recipes.Gauges.transverse] at this
    exact (le_of_lt this).trans hπ'
  · have := hal 1
    simp only [orientEnd, Recipes.Gauges.transverse] at this
    exact (le_of_lt this).trans hπ'

end AhlbergHoffman.Strict.R415.Closure.Proofs.NumericChoice
