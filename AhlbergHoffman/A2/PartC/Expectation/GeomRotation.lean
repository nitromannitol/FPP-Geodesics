/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Corners
public import AhlbergHoffman.A2.PartB.LateAux.Rotate
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Rotations
public import AhlbergHoffman.A2.PartC.Barrier.InnerSymmetry
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem

/-! # Active corners are invariant under the quarter turn -/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2.PartC

theorem expectationGeomRot_rot2 (x : Plane) : planeRot (planeRot x) = -x := by
  ext i
  fin_cases i <;> simp [planeRot]

/-- Precomposition with the quarter turn, as a linear equivalence of the dual. -/
noncomputable def expectationGeomRot_T : (Plane →L[ℝ] ℝ) ≃ₗ[ℝ] (Plane →L[ℝ] ℝ) where
  toFun ρ := ρ.comp PartA.planeRotL
  map_add' ρ σ := by ext x; simp
  map_smul' c ρ := by ext x; simp
  invFun ρ := ρ.comp (-PartA.planeRotL)
  left_inv ρ := by
    ext x
    simp [PartA.planeRotL_apply, expectationGeomRot_rot2]
  right_inv ρ := by
    ext x
    simp [PartA.planeRotL_apply, expectationGeomRot_rot2]

theorem expectationGeomRot_T_apply (ρ : Plane →L[ℝ] ℝ) (x : Plane) :
    expectationGeomRot_T ρ x = ρ (planeRot x) := by
  change ρ (PartA.planeRotL x) = _
  rw [PartA.planeRotL_apply]

theorem expectationGeomRot_rot4 (x : Plane) :
    planeRot (planeRot (planeRot (planeRot x))) = x := by
  rw [expectationGeomRot_rot2, expectationGeomRot_rot2, neg_neg]

theorem expectationGeomRot_T4 (ρ : Plane →L[ℝ] ℝ) :
    expectationGeomRot_T (expectationGeomRot_T (expectationGeomRot_T
      (expectationGeomRot_T ρ))) = ρ := by
  ext x
  simp only [expectationGeomRot_T_apply, expectationGeomRot_rot4]

theorem expectationGeomRot_isSupporting_T {μ : PlaneNorm}
    (hμ : ∀ x, μ.1 (planeRot x) = μ.1 x) {ρ : Plane →L[ℝ] ℝ} (h : IsSupporting μ ρ) :
    IsSupporting μ (expectationGeomRot_T ρ) := by
  obtain ⟨p, h1, h2, h3⟩ := h
  refine ⟨planeRot (planeRot (planeRot p)), by rw [hμ, hμ, hμ, h1], ?_, ?_⟩
  · rw [expectationGeomRot_T_apply, expectationGeomRot_rot4, h2]
  · intro q hq
    rw [expectationGeomRot_T_apply]
    exact h3 _ (by rw [hμ]; exact hq)

theorem expectationGeomRot_isSupporting_T_iff {μ : PlaneNorm}
    (hμ : ∀ x, μ.1 (planeRot x) = μ.1 x) {ρ : Plane →L[ℝ] ℝ} :
    IsSupporting μ (expectationGeomRot_T ρ) ↔ IsSupporting μ ρ := by
  refine ⟨fun h => ?_, expectationGeomRot_isSupporting_T hμ⟩
  have := expectationGeomRot_isSupporting_T hμ (expectationGeomRot_isSupporting_T hμ
    (expectationGeomRot_isSupporting_T hμ h))
  rwa [expectationGeomRot_T4] at this

theorem expectationGeomRot_mem_supportSet_iff {μ : PlaneNorm}
    (hμ : ∀ x, μ.1 (planeRot x) = μ.1 x) {ρ : Plane →L[ℝ] ℝ} {p : Plane} :
    ρ ∈ supportSet μ (planeRot p) ↔ expectationGeomRot_T ρ ∈ supportSet μ p := by
  rw [mem_supportSet, mem_supportSet, expectationGeomRot_isSupporting_T_iff hμ,
    expectationGeomRot_T_apply]

theorem expectationGeomRot_image_supportSet {μ : PlaneNorm}
    (hμ : ∀ x, μ.1 (planeRot x) = μ.1 x) (p : Plane) :
    expectationGeomRot_T '' supportSet μ (planeRot p) = supportSet μ p := by
  ext σ
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    exact (expectationGeomRot_mem_supportSet_iff hμ).mp hρ
  · intro hσ
    refine ⟨expectationGeomRot_T.symm σ, ?_, by simp⟩
    rw [expectationGeomRot_mem_supportSet_iff hμ]
    simpa using hσ

theorem expectationGeomRot_mem_extremePoints_iff {μ : PlaneNorm}
    (hμ : ∀ x, μ.1 (planeRot x) = μ.1 x) {ρ : Plane →L[ℝ] ℝ} {p : Plane} :
    ρ ∈ (supportSet μ (planeRot p)).extremePoints ℝ ↔
      expectationGeomRot_T ρ ∈ (supportSet μ p).extremePoints ℝ := by
  rw [← expectationGeomRot_image_supportSet hμ p, ← image_extremePoints]
  exact (expectationGeomRot_T.injective.mem_set_image).symm

theorem expectationGeomRot_mem_supportInterior_iff {μ : PlaneNorm}
    (hμ : ∀ x, μ.1 (planeRot x) = μ.1 x) {ρ : Plane →L[ℝ] ℝ} {p : Plane} :
    ρ ∈ supportInterior μ (planeRot p) ↔ expectationGeomRot_T ρ ∈ supportInterior μ p := by
  unfold supportInterior
  rw [Set.mem_sdiff, Set.mem_sdiff, expectationGeomRot_mem_supportSet_iff hμ,
    expectationGeomRot_mem_extremePoints_iff hμ]

theorem expectationGeomRot_isCorner {μ : PlaneNorm}
    (hμ : ∀ x, μ.1 (planeRot x) = μ.1 x) {p : Plane} (h : IsCorner μ p) :
    IsCorner μ (planeRot p) := by
  obtain ⟨h1, σ, hσ, σ', hσ', hne⟩ := h
  refine ⟨by rw [hμ, h1], expectationGeomRot_T.symm σ, ?_, expectationGeomRot_T.symm σ', ?_, ?_⟩
  · rw [expectationGeomRot_mem_supportSet_iff hμ]; simpa using hσ
  · rw [expectationGeomRot_mem_supportSet_iff hμ]; simpa using hσ'
  · intro h; exact hne (by simpa using congrArg expectationGeomRot_T h)

theorem expectationGeomRot_argCCW_mul {a b c d : ℂ} (hd : d ≠ 0) :
    ArgCCW (a * d) (b * d) (c * d) ↔ ArgCCW a b c := by
  by_cases ha : a = 0
  · simp [ha, ArgCCW]
  by_cases hb : b = 0
  · simp [hb, ArgCCW]
  by_cases hc : c = 0
  · simp [hc, ArgCCW]
  exact PartA.argCCW_mul_right_iff ha hb hc hd

theorem expectationGeomRot_slopeCCW_T (a r b : Plane →L[ℝ] ℝ) :
    SlopeCCW (expectationGeomRot_T a) (expectationGeomRot_T r) (expectationGeomRot_T b) ↔
      SlopeCCW a r b := by
  have hC (c : Plane →L[ℝ] ℝ) :
      (⟨expectationGeomRot_T c (toPlane (1, 0)), expectationGeomRot_T c (toPlane (0, 1))⟩ : ℂ) =
      (⟨c (toPlane (1, 0)), c (toPlane (0, 1))⟩ : ℂ) * (-Complex.I) := by
    have h0 : planeRot (toPlane (1, 0)) = toPlane (0, 1) := by
      ext i; fin_cases i <;> simp [toPlane, planeRot]
    have h1 : planeRot (toPlane (0, 1)) = - toPlane (1, 0) := by
      ext i; fin_cases i <;> simp [toPlane, planeRot]
    apply Complex.ext <;>
      simp [expectationGeomRot_T_apply, h0, h1, Complex.mul_re, Complex.mul_im]
  unfold SlopeCCW
  rw [hC a, hC r, hC b]
  exact expectationGeomRot_argCCW_mul (neg_ne_zero.mpr Complex.I_ne_zero)

theorem expectationGeomRot_slopeCCW_T3 {a b r : Plane →L[ℝ] ℝ}
    (h : SlopeCCW (expectationGeomRot_T a) r (expectationGeomRot_T b)) :
    SlopeCCW a (expectationGeomRot_T (expectationGeomRot_T (expectationGeomRot_T r))) b := by
  have h1 := (expectationGeomRot_slopeCCW_T _ _ _).mpr h
  have h2 := (expectationGeomRot_slopeCCW_T _ _ _).mpr h1
  have h3 := (expectationGeomRot_slopeCCW_T _ _ _).mpr h2
  rwa [expectationGeomRot_T4, expectationGeomRot_T4] at h3

theorem expectationGeomRot_mem_rays_symm {ω : Config} {y : ℤ × ℤ} {g : ℕ → ℤ × ℤ}
    (hg : g ∈ rays ω y) :
    (fun n => gridRot.symm (g n)) ∈ rays (rotateConfig ω) (gridRot.symm y) := by
  refine ⟨by simp [hg.1], ?_⟩
  have h := (R418.Exist.isRay_iff ω g).mp hg.2
  apply (R418.Exist.isRay_iff (rotateConfig ω) _).mpr
  refine ⟨fun k => gridRot.symm.map_adj_iff.mpr (h.1 k), fun i n => ?_⟩
  have h2 := h.2 i n
  simp only [PartC.Barrier.wt_rotateConfig, RelIso.apply_symm_apply]
  rw [show passageTime (rotateConfig ω) (gridRot.symm (g i)) (gridRot.symm (g (i + n))) =
    passageTime ω (gridRot (gridRot.symm (g i))) (gridRot (gridRot.symm (g (i + n)))) from
      passageTime_mapEdgeSet gridRot ω _ _]
  simpa only [RelIso.apply_symm_apply] using h2

theorem expectationGeomRot_gapEmpty_of_T (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ}
    (h : GapEmpty P (expectationGeomRot_T a) (expectationGeomRot_T b)) : GapEmpty P a b := by
  obtain ⟨Ga, Gb, hGa, hGb, hae⟩ := h
  have hq (c : Plane →L[ℝ] ℝ) (x : Plane) :
      c x = expectationGeomRot_T c (planeRot (planeRot (planeRot x))) := by
    rw [expectationGeomRot_T_apply, expectationGeomRot_rot4]
  refine ⟨fun ω x k => gridRot (Ga (rotateConfig ω) (gridRot.symm x) k),
    fun ω x k => gridRot (Gb (rotateConfig ω) (gridRot.symm x) k),
    PartB.Late.isCanonicalFamily_rotate P hP.symmetric hGa (hq a),
    PartB.Late.isCanonicalFamily_rotate P hP.symmetric hGb (hq b), ?_⟩
  filter_upwards [hP.symmetric.1.quasiMeasurePreserving.ae hae] with ω hω x g hg hccw
  refine hω (gridRot.symm x) _ (expectationGeomRot_mem_rays_symm hg) ?_
  have e : (Planar.rot90 ∘ fun k => gridRot.symm (g k)) = g :=
    funext fun k => by simp; exact gridRot.apply_symm_apply (g k)
  refine PartA.endsCCW_rot90_iff.mp ?_
  rw [e]
  exact hccw

theorem expectationGeomRot_sparse_forward (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : ∀ x, μ.1 (planeRot x) = μ.1 x)
    (hA33 : ∀ {r : Plane →L[ℝ] ℝ}, r ∈ slopeSet P →
      ∃ r' ∈ slopeSet P, ∀ x : Plane, r' x = r (planeRot x))
    {q : Plane} (h : IsSparseCorner P μ q) : IsSparseCorner P μ (planeRot q) := by
  obtain ⟨hc, hfin, hgap⟩ := h
  have hT : ∀ {r : Plane →L[ℝ] ℝ}, r ∈ slopeSet P → expectationGeomRot_T r ∈ slopeSet P := by
    intro r hr
    obtain ⟨r', hr', hx⟩ := hA33 hr
    have : r' = expectationGeomRot_T r := by
      ext x; rw [hx, expectationGeomRot_T_apply]
    rwa [← this]
  refine ⟨expectationGeomRot_isCorner hμ hc, ?_, ?_⟩
  · refine Set.Finite.of_finite_image (f := expectationGeomRot_T)
      (hfin.subset ?_) expectationGeomRot_T.injective.injOn
    rintro _ ⟨ρ, ⟨h1, h2⟩, rfl⟩
    exact ⟨hT h1, (expectationGeomRot_mem_supportInterior_iff hμ).mp h2⟩
  · intro a b hgb harc
    obtain ⟨ha, hb, hne, hno⟩ := hgb
    apply expectationGeomRot_gapEmpty_of_T P hP
    refine hgap _ _ ⟨hT ha, hT hb, fun h => hne (expectationGeomRot_T.injective h),
      fun r hr hccw => hno _ (hT (hT (hT hr))) (expectationGeomRot_slopeCCW_T3 hccw)⟩ ?_
    intro r hr hccw
    have h3 := harc _ ?_ (expectationGeomRot_slopeCCW_T3 hccw)
    · have := (expectationGeomRot_mem_supportSet_iff hμ).mp h3
      rwa [expectationGeomRot_T4] at this
    · exact expectationGeomRot_isSupporting_T hμ (expectationGeomRot_isSupporting_T hμ
        (expectationGeomRot_isSupporting_T hμ hr))

theorem expectationGeom_isActiveCorner_planeRot (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (hA33 : ∀ {r : Plane →L[ℝ] ℝ}, r ∈ slopeSet P →
      ∃ r' ∈ slopeSet P, ∀ x : Plane, r' x = r (planeRot x))
    {p : Plane} (hact : IsActiveCorner P μ p) : IsActiveCorner P μ (planeRot p) := by
  have hμ' : ∀ x, μ.1 (planeRot x) = μ.1 x := fun x =>
    (isShapeNorm_symmetric P hP.symmetric hμ x).1
  obtain ⟨hc, hns⟩ := hact
  refine ⟨expectationGeomRot_isCorner hμ' hc, fun hs => hns ?_⟩
  have h := expectationGeomRot_sparse_forward P hP μ hμ' hA33 (
    expectationGeomRot_sparse_forward P hP μ hμ' hA33 (
      expectationGeomRot_sparse_forward P hP μ hμ' hA33 hs))
  rwa [expectationGeomRot_rot4] at h

end AhlbergHoffman.A2.PartC
