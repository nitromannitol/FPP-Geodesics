/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.MomentsAux
public import AhlbergHoffman.Infra.Shape.Norm
public import AhlbergHoffman.Infra.Ergodic.Invariant
public import Mathlib.Analysis.Subadditive

/-!
# Helper: the time constant is the restriction of a norm

Under translation invariance and A2 (ii) the mean passage time `a(z) = E T(0, z)` is
subadditive and symmetric, so (Fekete) `a(n z)/n → μ(z) = inf_{n ≥ 1} a(n z)/n`, and `μ` is
homogeneous, subadditive and symmetric on `ℤ²`, with `μ(z) ≤ (μ(1,0) + μ(0,1)) |z|`; A2 (iii) gives
`μ(z) ≥ c |z|`. The sublinear hull of FPP-variance (`exists_ptNorm_extend`) extends `μ` to a norm on
the plane.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

variable {P : Measure Config}

/-- The mean passage time `a(z) = E T(0, z)`. -/
noncomputable def meanPT (P : Measure Config) (z : ℤ × ℤ) : ℝ :=
  ∫ ω, (passageTime ω 0 z : ℝ) ∂P

theorem meanPT_nonneg (z : ℤ × ℤ) : 0 ≤ meanPT P z :=
  integral_nonneg fun _ => NNReal.coe_nonneg _

theorem integral_passageTime_add_eq_meanPT (hinv : IsTranslationInvariant P) (u z : ℤ × ℤ) :
    ∫ ω, (passageTime ω u (u + z) : ℝ) ∂P = meanPT P z := by
  have h : (fun ω => (passageTime ω u (u + z) : ℝ)) =
      fun ω => (passageTime (latticeShift u ω) 0 z : ℝ) := by
    funext ω
    rw [passageTime_latticeShift, zero_add, add_comm z u]
  rw [h, integral_comp_eq (hinv u) (Shape.measurable_passageTime_real 0 z).aestronglyMeasurable]
  rfl

theorem meanPT_add_le [IsProbabilityMeasure P] (hinv : IsTranslationInvariant P)
    (hm : HasMomentTwoPlus P) (z w : ℤ × ℤ) : meanPT P (z + w) ≤ meanPT P z + meanPT P w := by
  have hI := integrable_passageTime_of_moment' hm
  have hpt : ∀ ω : Config, (passageTime ω 0 (z + w) : ℝ) ≤
      passageTime ω 0 z + passageTime ω z (z + w) := fun ω => by
    exact_mod_cast Shape.passageTime_triangle ω 0 z (z + w)
  calc meanPT P (z + w) ≤ ∫ ω, ((passageTime ω 0 z : ℝ) + passageTime ω z (z + w)) ∂P :=
        integral_mono (hI 0 (z + w)) ((hI 0 z).add (hI z (z + w))) hpt
    _ = meanPT P z + meanPT P w := by
        rw [integral_add (hI 0 z) (hI z (z + w)), integral_passageTime_add_eq_meanPT hinv z w]
        rfl

theorem meanPT_neg (hinv : IsTranslationInvariant P) (z : ℤ × ℤ) : meanPT P (-z) = meanPT P z := by
  have h1 : meanPT P (-z) = ∫ ω, (passageTime ω (-z) (-z + z) : ℝ) ∂P := by
    unfold meanPT
    congr 1
    funext ω
    rw [neg_add_cancel, Shape.passageTime_symm]
  rw [h1, integral_passageTime_add_eq_meanPT hinv]

theorem subadditive_meanPT [IsProbabilityMeasure P] (hinv : IsTranslationInvariant P)
    (hm : HasMomentTwoPlus P) (z : ℤ × ℤ) : Subadditive fun n : ℕ => meanPT P (n • z) :=
  fun m n => by simpa only [add_nsmul] using meanPT_add_le hinv hm (m • z) (n • z)

/-- **Fekete**: `a(n z)/n → μ(z)`. -/
theorem tendsto_meanPT_div [IsProbabilityMeasure P] (hinv : IsTranslationInvariant P)
    (hm : HasMomentTwoPlus P) (z : ℤ × ℤ) :
    Tendsto (fun n : ℕ => meanPT P (n • z) / n) atTop (𝓝 (timeConstant P z)) := by
  have hs := subadditive_meanPT hinv hm z
  have hb : BddBelow (range fun n : ℕ => meanPT P (n • z) / n) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (meanPT_nonneg _) n.cast_nonneg⟩
  have h := hs.tendsto_lim hb
  have e : hs.lim = timeConstant P z := by
    unfold Subadditive.lim timeConstant
    rw [Shape.image_Ici_one_eq_range, sInf_range]
    refine iInf_congr fun n => ?_
    simp only [meanPT]
    push_cast
    rfl
  rwa [e] at h

theorem timeConstant_nonneg (z : ℤ × ℤ) : 0 ≤ timeConstant P z :=
  le_ciInf fun n => div_nonneg (integral_nonneg fun _ => NNReal.coe_nonneg _) (by positivity)

theorem timeConstant_nsmul [IsProbabilityMeasure P] (hinv : IsTranslationInvariant P)
    (hm : HasMomentTwoPlus P) (n : ℕ) (z : ℤ × ℤ) :
    timeConstant P (n • z) = n * timeConstant P z := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h := tendsto_meanPT_div hinv hm ((0 : ℕ) • z)
    have h0 : (fun k : ℕ => meanPT P (k • ((0 : ℕ) • z)) / k) = fun _ => 0 := by
      funext k
      simp [meanPT, Shape.passageTime_self]
    rw [h0] at h
    simpa using (tendsto_nhds_unique h tendsto_const_nhds)
  · have h1 := tendsto_meanPT_div hinv hm (n • z)
    have h2 := ((tendsto_meanPT_div hinv hm z).const_mul (n : ℝ)).comp
      (tendsto_atTop_mono (fun j : ℕ => Nat.le_mul_of_pos_right j hn) tendsto_id :
        Tendsto (fun j : ℕ => j * n) atTop atTop)
    refine tendsto_nhds_unique h1 (h2.congr fun j => ?_)
    simp only [Function.comp, ← mul_nsmul']
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
      push_cast
      field_simp

theorem timeConstant_add_le [IsProbabilityMeasure P] (hinv : IsTranslationInvariant P)
    (hm : HasMomentTwoPlus P) (z w : ℤ × ℤ) :
    timeConstant P (z + w) ≤ timeConstant P z + timeConstant P w := by
  refine le_of_tendsto_of_tendsto' (tendsto_meanPT_div hinv hm (z + w))
    ((tendsto_meanPT_div hinv hm z).add (tendsto_meanPT_div hinv hm w)) fun n => ?_
  rw [← add_div, smul_add]
  gcongr
  exact meanPT_add_le hinv hm _ _

theorem timeConstant_neg [IsProbabilityMeasure P] (hinv : IsTranslationInvariant P)
    (hm : HasMomentTwoPlus P) (z : ℤ × ℤ) : timeConstant P (-z) = timeConstant P z := by
  refine tendsto_nhds_unique (tendsto_meanPT_div hinv hm (-z)) ?_
  refine (tendsto_meanPT_div hinv hm z).congr fun n => ?_
  rw [smul_neg, meanPT_neg hinv]

theorem timeConstant_int_smul [IsProbabilityMeasure P] (hinv : IsTranslationInvariant P)
    (hm : HasMomentTwoPlus P) (k : ℤ) (z : ℤ × ℤ) :
    timeConstant P (k • z) = k.natAbs * timeConstant P z := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [natCast_zsmul, timeConstant_nsmul hinv hm, Int.natAbs_natCast]
  · rw [neg_smul, timeConstant_neg hinv hm, natCast_zsmul, timeConstant_nsmul hinv hm,
      Int.natAbs_neg, Int.natAbs_natCast]

/-- The linear upper bound `μ(z) ≤ (μ(1,0) + μ(0,1)) |z|`. -/
theorem timeConstant_le_mul_norm [IsProbabilityMeasure P] (hinv : IsTranslationInvariant P)
    (hm : HasMomentTwoPlus P) (z : ℤ × ℤ) :
    timeConstant P z ≤ (timeConstant P (1, 0) + timeConstant P (0, 1)) * ‖toPlane z‖ := by
  have hz : z = z.1 • ((1 : ℤ), (0 : ℤ)) + z.2 • ((0 : ℤ), (1 : ℤ)) := by ext <;> simp
  have h1 : ((z.1.natAbs : ℕ) : ℝ) ≤ ‖toPlane z‖ := by
    rw [Nat.cast_natAbs]
    exact_mod_cast Shape.abs_fst_le_norm_toPlane z
  have h2 : ((z.2.natAbs : ℕ) : ℝ) ≤ ‖toPlane z‖ := by
    rw [Nat.cast_natAbs]
    exact_mod_cast Shape.abs_snd_le_norm_toPlane z
  have a1 := timeConstant_nonneg (P := P) ((1 : ℤ), (0 : ℤ))
  have a2 := timeConstant_nonneg (P := P) ((0 : ℤ), (1 : ℤ))
  calc timeConstant P z
      ≤ timeConstant P (z.1 • ((1 : ℤ), (0 : ℤ))) + timeConstant P (z.2 • ((0 : ℤ), (1 : ℤ))) := by
        conv_lhs => rw [hz]
        exact timeConstant_add_le hinv hm _ _
    _ = z.1.natAbs * timeConstant P (1, 0) + z.2.natAbs * timeConstant P (0, 1) := by
        rw [timeConstant_int_smul hinv hm, timeConstant_int_smul hinv hm]
    _ ≤ ‖toPlane z‖ * timeConstant P (1, 0) + ‖toPlane z‖ * timeConstant P (0, 1) := by
        gcongr
    _ = (timeConstant P (1, 0) + timeConstant P (0, 1)) * ‖toPlane z‖ := by ring

/-- **The time constant is the restriction of a norm (helper).** -/
theorem exists_planeNorm_eq_timeConstant' [IsProbabilityMeasure P]
    (hinv : IsTranslationInvariant P) (hm : HasMomentTwoPlus P) (hb : IsShapeBounded P) :
    ∃ μ : PlaneNorm, ∀ z : ℤ × ℤ, μ.1 (toPlane z) = timeConstant P z := by
  obtain ⟨c, hc, hlo⟩ := hb
  set g : CurvatureVariance.Vertex 1 → ℝ := fun v => timeConstant P (Bridge.toVertex.symm v)
    with hg
  have hs_add : ∀ v w : CurvatureVariance.Vertex 1,
      Bridge.toVertex.symm (v + w) = Bridge.toVertex.symm v + Bridge.toVertex.symm w :=
    fun v w => rfl
  have hs_nsmul : ∀ (n : ℕ) (v : CurvatureVariance.Vertex 1),
      Bridge.toVertex.symm (n • v) = n • Bridge.toVertex.symm v := fun n v => by
    ext <;> simp [Bridge.toVertex]
  have hs_neg : ∀ v : CurvatureVariance.Vertex 1,
      Bridge.toVertex.symm (-v) = -Bridge.toVertex.symm v := fun v => rfl
  have hnorm : ∀ v : CurvatureVariance.Vertex 1,
      ‖CurvatureVariance.point v‖ = ‖toPlane (Bridge.toVertex.symm v)‖ := fun v => by
    rw [← Shape.norm_point_toVertex, Equiv.apply_symm_apply]
  obtain ⟨μ', hμ'⟩ := CurvatureVariance.Infra.FPP.exists_ptNorm_extend (g := g)
    (A := timeConstant P (1, 0) + timeConstant P (0, 1)) hc
    (fun n v => by simp only [hg, hs_nsmul, timeConstant_nsmul hinv hm])
    (fun v w => by simp only [hg, hs_add]; exact timeConstant_add_le hinv hm _ _)
    (fun v => by simp only [hg, hs_neg, timeConstant_neg hinv hm])
    (fun v => by rw [hnorm]; exact hlo _)
    (fun v => by rw [hnorm]; exact timeConstant_le_mul_norm hinv hm _)
  refine ⟨⟨μ'.1.comp Shape.planeToPt, fun x hx => Shape.planeToPt_eq_zero (μ'.2 _ hx)⟩,
    fun z => ?_⟩
  show (μ'.1.comp Shape.planeToPt) (toPlane z) = _
  rw [Seminorm.comp_apply, Shape.planeToPt_toPlane, hμ']
  simp only [hg, Equiv.symm_apply_apply]

end AhlbergHoffman.A2
