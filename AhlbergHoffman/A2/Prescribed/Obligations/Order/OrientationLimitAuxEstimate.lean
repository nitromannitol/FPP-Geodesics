/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Obligations.Area.InteriorCancel
public import AhlbergHoffman.A2.Faces.Obligations.Area.PerimeterAffine
public import AhlbergHoffman.A2.Faces.Obligations.Area.PolygonComparison
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.OrientationLimitAuxGeometry

/-!
# The deterministic comparison of the perimeter list sum with the determinant

Helper for `det_nonneg_of_ae_endsCCW`: the sum of the face list sums over `[0, N]²` is the list sum over
the perimeter (interior bonds cancel), and for three dominated potentials within `δ` of linear
functionals at the perimeter sites, it differs from `N²` times the determinant of the slopes by at
most `3 (D_m + δ + M) (T_s + 4 N M)`.
-/

@[expose] public section

open Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

open AhlbergHoffman.A2.Faces

/-- The steps of the counterclockwise perimeter of `[0, N]²`, including the closing step. -/
def orientSteps (N : ℕ) : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (squarePerimeter (1, 0) N).zip ((squarePerimeter (1, 0) N).rotate 1)

/-- The sum of the passage times of the steps of the perimeter of `[0, N]²`. -/
noncomputable def orientTs (ω : Config) (N : ℕ) : ℝ :=
  ((orientSteps N).map fun p => (passageTime ω p.1 p.2 : ℝ)).sum

/-- The sum of the absolute values of the two values of each functional on the coordinate vectors. -/
noncomputable def orientM (r : Fin 3 → Plane →L[ℝ] ℝ) : ℝ :=
  ∑ i, (|r i (toPlane (1, 0))| + |r i (toPlane (0, 1))|)

/-- The determinant of `(n₁ - n₀, n₂ - n₀)` of the normals `n_i = (r i e₁, r i e₂)`. -/
noncomputable def orientDet (r : Fin 3 → Plane →L[ℝ] ℝ) : ℝ :=
  (r 1 (toPlane (1, 0)) - r 0 (toPlane (1, 0))) * (r 2 (toPlane (0, 1)) - r 0 (toPlane (0, 1))) -
    (r 1 (toPlane (0, 1)) - r 0 (toPlane (0, 1))) * (r 2 (toPlane (1, 0)) - r 0 (toPlane (1, 0)))

theorem orientM_nonneg (r : Fin 3 → Plane →L[ℝ] ℝ) : 0 ≤ orientM r :=
  Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem orientTs_nonneg (ω : Config) (N : ℕ) : 0 ≤ orientTs ω N := by
  unfold orientTs
  exact List.sum_nonneg fun x hx => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    exact NNReal.coe_nonneg _

/-- The list sum of three potentials is the sum of the three cyclic closed integrals. -/
theorem listSum_three (ω : Config) (f₀ f₁ f₂ : ℤ × ℤ → ℝ) (W : List (ℤ × ℤ)) :
    listSum ω [f₀, f₁, f₂] W =
      loopIntegral ω f₀ f₁ W + loopIntegral ω f₁ f₂ W + loopIntegral ω f₂ f₀ W := by
  simp [listSum, List.rotate, add_assoc]

/-- Interior bonds cancel: the sum of the three-potential list sums over the unit faces of `[0, N]²` is
the list sum over the perimeter. -/
theorem sum_listSum_unitFace (ω : Config) (f₀ f₁ f₂ : ℤ × ℤ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        listSum ω [f₀, f₁, f₂] (unitFace ((j : ℤ) • (1, 0) + (k : ℤ) • rotZ (1, 0))) =
      listSum ω [f₀, f₁, f₂] (squarePerimeter (1, 0) N) := by
  have h := fun f g => sum_loopIntegral_axisFace ω f g (1, 0) (Or.inl rfl) N
  simp only [listSum_three, Finset.sum_add_distrib]
  rw [← h f₀ f₁, ← h f₁ f₂, ← h f₂ f₀]
  rfl

theorem le_orientM (r : Fin 3 → Plane →L[ℝ] ℝ) (i : Fin 3) :
    |r i (toPlane (1, 0))| + |r i (toPlane (0, 1))| ≤ orientM r :=
  Finset.single_le_sum (f := fun i => |r i (toPlane (1, 0))| + |r i (toPlane (0, 1))|)
    (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)

/-- The comparison for one cyclic pair of potentials. -/
theorem abs_loopIntegral_perimeter_sub_le (ω : Config) (f : Fin 3 → ℤ × ℤ → ℝ)
    (r : Fin 3 → Plane →L[ℝ] ℝ) (hdom : ∀ i x y, |f i x - f i y| ≤ (passageTime ω x y : ℝ))
    (N : ℕ) (δ Dm : ℝ)
    (hδ : ∀ i, ∀ x ∈ squarePerimeter (1, 0) N, |f i x - r i (toPlane x)| ≤ δ)
    (hD : ∀ p ∈ orientSteps N, (passageTime ω p.1 p.2 : ℝ) ≤ Dm) (i j : Fin 3) :
    |loopIntegral ω (f i) (f j) (squarePerimeter (1, 0) N) -
        (N : ℝ) ^ 2 * (r i (toPlane (1, 0)) * r j (toPlane (0, 1)) -
          r i (toPlane (0, 1)) * r j (toPlane (1, 0)))| ≤
      (Dm + δ + orientM r) * (orientTs ω N + 4 * N * orientM r) := by
  have hpoly := sum_perimeter_affine_eq (fun x => r i (toPlane x)) (fun x => r j (toPlane x)) 0
    (r i (toPlane (1, 0))) (r i (toPlane (0, 1))) 0 (r j (toPlane (1, 0))) (r j (toPlane (0, 1)))
    (fun x => map_toPlane_eq (r i) x) (fun x => map_toPlane_eq (r j) x) N
  have hmain := abs_loopIntegral_sub_polygon_le ω (f i) (f j) (fun x => r i (toPlane x))
    (fun x => r j (toPlane x)) (squarePerimeter (1, 0) N)
    (fun p hp => hdom i p.1 p.2) (fun p hp => hdom j p.1 p.2) δ Dm (orientM r)
    (hδ i) (hδ j) hD
    (fun p hp => (abs_map_toPlane_sub_le (r i) (squarePerimeter_step hp).2.2).trans (le_orientM r i))
    (fun p hp => (abs_map_toPlane_sub_le (r j) (squarePerimeter_step hp).2.2).trans (le_orientM r j))
  rw [hpoly] at hmain
  have hlen : ((squarePerimeter (1, 0) N).length : ℝ) = 4 * N := by
    rw [squarePerimeter_length]; push_cast; ring
  rw [hlen] at hmain
  exact hmain

/-- **The perimeter list sum is `N²` times the determinant up to the passage-time error.** -/
theorem abs_listSum_perimeter_sub_le (ω : Config) (f : Fin 3 → ℤ × ℤ → ℝ)
    (r : Fin 3 → Plane →L[ℝ] ℝ) (hdom : ∀ i x y, |f i x - f i y| ≤ (passageTime ω x y : ℝ))
    (N : ℕ) (δ Dm : ℝ)
    (hδ : ∀ i, ∀ x ∈ squarePerimeter (1, 0) N, |f i x - r i (toPlane x)| ≤ δ)
    (hD : ∀ p ∈ orientSteps N, (passageTime ω p.1 p.2 : ℝ) ≤ Dm) :
    |listSum ω [f 0, f 1, f 2] (squarePerimeter (1, 0) N) - (N : ℝ) ^ 2 * orientDet r| ≤
      3 * ((Dm + δ + orientM r) * (orientTs ω N + 4 * N * orientM r)) := by
  have h01 := abs_loopIntegral_perimeter_sub_le ω f r hdom N δ Dm hδ hD 0 1
  have h12 := abs_loopIntegral_perimeter_sub_le ω f r hdom N δ Dm hδ hD 1 2
  have h20 := abs_loopIntegral_perimeter_sub_le ω f r hdom N δ Dm hδ hD 2 0
  rw [listSum_three]
  set X := (Dm + δ + orientM r) * (orientTs ω N + 4 * N * orientM r)
  have hid : loopIntegral ω (f 0) (f 1) (squarePerimeter (1, 0) N) +
        loopIntegral ω (f 1) (f 2) (squarePerimeter (1, 0) N) +
        loopIntegral ω (f 2) (f 0) (squarePerimeter (1, 0) N) - (N : ℝ) ^ 2 * orientDet r =
      (loopIntegral ω (f 0) (f 1) (squarePerimeter (1, 0) N) -
        (N : ℝ) ^ 2 * (r 0 (toPlane (1, 0)) * r 1 (toPlane (0, 1)) -
          r 0 (toPlane (0, 1)) * r 1 (toPlane (1, 0)))) +
      (loopIntegral ω (f 1) (f 2) (squarePerimeter (1, 0) N) -
        (N : ℝ) ^ 2 * (r 1 (toPlane (1, 0)) * r 2 (toPlane (0, 1)) -
          r 1 (toPlane (0, 1)) * r 2 (toPlane (1, 0)))) +
      (loopIntegral ω (f 2) (f 0) (squarePerimeter (1, 0) N) -
        (N : ℝ) ^ 2 * (r 2 (toPlane (1, 0)) * r 0 (toPlane (0, 1)) -
          r 2 (toPlane (0, 1)) * r 0 (toPlane (1, 0)))) := by
    unfold orientDet; ring
  rw [hid]
  calc _ ≤ |_| + |_| + |_| := (abs_add_three _ _ _)
    _ ≤ X + X + X := by gcongr
    _ = 3 * X := by ring

end AhlbergHoffman.A2.Prescribed
