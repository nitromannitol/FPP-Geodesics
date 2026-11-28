/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Statements.LatticeSymmetry

/-!
# Helpers for the invariance of `E_*` under the lattice symmetries

Deterministic ingredient of `extremeSlopes_symmetric` (Part II, (2.1); Part III, Section 5.1):
precomposition with a linear isometry of `μ` preserves the dual ball and its extreme points, and the
quarter turn and the reflection are such maps.
-/

public section

namespace AhlbergHoffman.A2.Prescribed

/-- The quarter turn of the plane as a continuous linear map. -/
@[expose] noncomputable def extremeSymmetricRotL : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := planeRot
      map_add' := fun x y => by
        ext i
        fin_cases i
        · simp [planeRot, add_comm]
        · simp [planeRot]
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp [planeRot] }

/-- The reflection of the plane as a continuous linear map. -/
@[expose] noncomputable def extremeSymmetricReflL : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := planeRefl
      map_add' := fun x y => by
        ext i
        fin_cases i
        · simp [planeRefl]
        · simp [planeRefl, add_comm]
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp [planeRefl] }

theorem extremeSymmetricRotL_apply (x : Plane) : extremeSymmetricRotL x = planeRot x := rfl

theorem extremeSymmetricReflL_apply (x : Plane) : extremeSymmetricReflL x = planeRefl x := rfl

/-- The quarter turn squared is the antipodal map. -/
theorem extremeSymmetric_rot_rot (x : Plane) : planeRot (planeRot x) = -x := by
  ext i
  fin_cases i <;> simp [planeRot]

/-- The reflection is an involution. -/
theorem extremeSymmetric_refl_refl (x : Plane) : planeRefl (planeRefl x) = x := by
  ext i
  fin_cases i <;> simp [planeRefl]

/-- Precomposition with a linear isometry of `μ` preserves the extreme points of the dual ball. -/
theorem extremeSymmetric_comp_mem (μ : PlaneNorm) (T S : Plane →L[ℝ] Plane)
    (hST : ∀ x, S (T x) = x) (hTS : ∀ x, T (S x) = x) (hT : ∀ x, μ.1 (T x) = μ.1 x)
    {r : Plane →L[ℝ] ℝ} (hr : r ∈ extremeSlopes μ) : r.comp T ∈ extremeSlopes μ := by
  have hS : ∀ x, μ.1 (S x) = μ.1 x := fun x => by
    have := hT (S x)
    rw [hTS] at this
    exact this.symm
  have hball : ∀ {ρ : Plane →L[ℝ] ℝ}, ρ ∈ dualBall μ → ρ.comp T ∈ dualBall μ ∧ ρ.comp S ∈ dualBall μ := by
    intro ρ hρ
    refine ⟨fun x => ?_, fun x => ?_⟩
    · simpa [hT x] using hρ (T x)
    · simpa [hS x] using hρ (S x)
  rw [extremeSlopes, mem_extremePoints] at hr ⊢
  obtain ⟨hr1, hr2⟩ := hr
  refine ⟨(hball hr1).1, fun a ha b hb hab => ?_⟩
  obtain ⟨s, t, hs, ht, hst, hlin⟩ := hab
  have hcomp : s • a.comp S + t • b.comp S = r := by
    ext x
    have := congrArg (fun f : Plane →L[ℝ] ℝ => f (S x)) hlin
    simpa [hTS] using this
  obtain ⟨ha', hb'⟩ := hr2 (a.comp S) (hball ha).2 (b.comp S) (hball hb).2 ⟨s, t, hs, ht, hst, hcomp⟩
  have key : ∀ {c : Plane →L[ℝ] ℝ}, c.comp S = r → c = r.comp T := by
    intro c hc
    ext x
    rw [ContinuousLinearMap.comp_apply, ← hc, ContinuousLinearMap.comp_apply, hST]
  exact ⟨key ha', key hb'⟩

end AhlbergHoffman.A2.Prescribed
