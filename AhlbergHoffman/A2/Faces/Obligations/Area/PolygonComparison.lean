/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Obligations.Area.PolygonComparisonAux

/-!
# Comparison of a closed integral with the polygon integral of nearby functions
Part III, Lemma 3.1 and Sections 3 and 5.3 (lem:quad, orientation sign: integration by parts compares the boundary integral with that of the affine potentials, error o_P(N^2)).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Comparison of a closed integral with the polygon integral of nearby functions**. Let `f, g`
be dominated along the steps of a closed list `W`, and `u, v` functions within `δ` of them at the vertices whose
increments along the steps are at most `M`. If every step has passage time at most `D_m`, then `∮_W f dg` differs
from the polygon integral `Σ (u(x)(v(y) - v(x)) + (u(y) - u(x))(v(y) - v(x))/2)` of the linear interpolants by at
most `(D_m + δ + M)(Σ T + |W| M)`. -/
theorem abs_loopIntegral_sub_polygon_le (ω : Config) (f g u v : ℤ × ℤ → ℝ) (W : List (ℤ × ℤ))
    (hf : ∀ p ∈ W.zip (W.rotate 1), |f p.1 - f p.2| ≤ (passageTime ω p.1 p.2 : ℝ))
    (hg : ∀ p ∈ W.zip (W.rotate 1), |g p.1 - g p.2| ≤ (passageTime ω p.1 p.2 : ℝ))
    (δ Dm M : ℝ) (hδf : ∀ x ∈ W, |f x - u x| ≤ δ) (hδg : ∀ x ∈ W, |g x - v x| ≤ δ)
    (hD : ∀ p ∈ W.zip (W.rotate 1), (passageTime ω p.1 p.2 : ℝ) ≤ Dm)
    (hu : ∀ p ∈ W.zip (W.rotate 1), |u p.2 - u p.1| ≤ M)
    (hv : ∀ p ∈ W.zip (W.rotate 1), |v p.2 - v p.1| ≤ M) :
    |loopIntegral ω f g W -
        ((W.zip (W.rotate 1)).map fun p =>
          u p.1 * (v p.2 - v p.1) + (u p.2 - u p.1) * (v p.2 - v p.1) / 2).sum| ≤
      (Dm + δ + M) * (((W.zip (W.rotate 1)).map fun p => (passageTime ω p.1 p.2 : ℝ)).sum +
        (W.length : ℝ) * M) := by
  classical
  set S := W.zip (W.rotate 1) with hS
  set φ : ℤ × ℤ → ℝ := fun x => u x * (g x - v x) with hφ
  set P : (ℤ × ℤ) × (ℤ × ℤ) → ℝ := fun p =>
    u p.1 * (v p.2 - v p.1) + (u p.2 - u p.1) * (v p.2 - v p.1) / 2 with hP
  set E : (ℤ × ℤ) × (ℤ × ℤ) → ℝ := fun p =>
    bondIntegral ω f g p.1 p.2 - P p - (φ p.2 - φ p.1) with hE
  have hper : ∀ p ∈ S, |E p| ≤ (Dm + δ + M) * ((passageTime ω p.1 p.2 : ℝ) + M) := by
    intro p hp
    obtain ⟨x, y⟩ := p
    obtain ⟨hx, hy⟩ := List.of_mem_zip hp
    have hxy := polygonAux_bond_error_le (a := f x) (b := f y) (c := g x) (d := g y)
      (D := (passageTime ω x y : ℝ)) (ux := u x) (uy := u y) (vx := v x) (vy := v y)
      (δ := δ) (M := M) (NNReal.coe_nonneg _) (hf _ hp) (hg _ hp) (hδf x hx) (hδg x hx)
      (hu _ hp) (hv _ hp)
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hu _ hp)
    have hD0 : (0 : ℝ) ≤ (passageTime ω x y : ℝ) := NNReal.coe_nonneg _
    have hle : ((passageTime ω x y : ℝ) + δ + M) * ((passageTime ω x y : ℝ) + M) ≤
        (Dm + δ + M) * ((passageTime ω x y : ℝ) + M) :=
      mul_le_mul_of_nonneg_right (by linarith [hD _ hp]) (by linarith)
    refine le_trans ?_ hle
    refine le_of_eq_of_le ?_ hxy
    simp only [hE, hP, hφ, bondIntegral, stepFn]
    congr 1
  have hsum : loopIntegral ω f g W - (S.map P).sum = (S.map E).sum := by
    have h0 : (S.map fun p => φ p.2 - φ p.1).sum = 0 := polygonAux_sum_telescope φ W
    have h1 : (S.map E).sum = (S.map fun p => bondIntegral ω f g p.1 p.2).sum -
        (S.map P).sum - (S.map fun p => φ p.2 - φ p.1).sum := by
      simp only [hE, polygonAux_sum_map_sub]
    rw [h1, h0, sub_zero]
    rfl
  have hlen : S.length = W.length := by simp [hS]
  have hbound := polygonAux_abs_list_sum_le S E
    (fun p => (Dm + δ + M) * ((passageTime ω p.1 p.2 : ℝ) + M)) hper
  rw [hsum]
  refine hbound.trans (le_of_eq ?_)
  rw [List.sum_map_mul_left, List.sum_map_add]
  simp [hlen]

end AhlbergHoffman.A2.Faces
