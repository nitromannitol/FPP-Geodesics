/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.InnerSystem
public import AhlbergHoffman.A2.PartC.Expectation.GeomRotation
public import AhlbergHoffman.A2.PartC.Barrier.EndIntervals
public import AhlbergHoffman.A2.PartC.MidpointAux.CornerGeometry

/-! # The exterior ray of direction `-w`

Applying the inner barrier system at the antipodal corner `-p`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC

theorem expectationExt_T_T (ρ : Plane →L[ℝ] ℝ) :
    expectationGeomRot_T (expectationGeomRot_T ρ) = -ρ := by
  ext x
  simp only [expectationGeomRot_T_apply, expectationGeomRot_rot2, map_neg, neg_apply]

theorem expectationExt_mem_extremePoints_neg_iff {μ : PlaneNorm}
    (hμ : ∀ x, μ.1 (planeRot x) = μ.1 x) {ρ : Plane →L[ℝ] ℝ} {p : Plane} :
    ρ ∈ (supportSet μ (-p)).extremePoints ℝ ↔ -ρ ∈ (supportSet μ p).extremePoints ℝ := by
  rw [← expectationGeomRot_rot2 p, expectationGeomRot_mem_extremePoints_iff hμ,
    expectationGeomRot_mem_extremePoints_iff hμ, expectationExt_T_T]

theorem expectationExt_mem_supportInterior_neg_iff {μ : PlaneNorm}
    (hμ : ∀ x, μ.1 (planeRot x) = μ.1 x) {ρ : Plane →L[ℝ] ℝ} {p : Plane} :
    ρ ∈ supportInterior μ (-p) ↔ -ρ ∈ supportInterior μ p := by
  rw [← expectationGeomRot_rot2 p, expectationGeomRot_mem_supportInterior_iff hμ,
    expectationGeomRot_mem_supportInterior_iff hμ, expectationExt_T_T]

theorem expectationExt_slopeCCW_neg (a b c : Plane →L[ℝ] ℝ) :
    SlopeCCW (-a) (-b) (-c) ↔ SlopeCCW a b c := by
  rw [← expectationExt_T_T a, ← expectationExt_T_T b, ← expectationExt_T_T c,
    expectationGeomRot_slopeCCW_T, expectationGeomRot_slopeCCW_T]

theorem expectationExt_cornerSupportParam_neg (p : Plane) (r : Plane →L[ℝ] ℝ) :
    cornerSupportParam (-p) (-r) = cornerSupportParam p r := by
  have : planeRot (-p) = -planeRot p := by ext i; fin_cases i <;> simp [planeRot]
  simp [cornerSupportParam, this]

theorem expectationExt_isActiveCorner_neg (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (hA33 : ∀ {r : Plane →L[ℝ] ℝ}, r ∈ slopeSet P →
      ∃ r' ∈ slopeSet P, ∀ x : Plane, r' x = r (planeRot x))
    {p : Plane} (hact : IsActiveCorner P μ p) : IsActiveCorner P μ (-p) := by
  have := expectationGeom_isActiveCorner_planeRot P hP μ hμ hA33
    (expectationGeom_isActiveCorner_planeRot P hP μ hμ hA33 hact)
  rwa [expectationGeomRot_rot2] at this

theorem expectationExt_neg_mem_slopeSet (P : Measure Config) [IsProbabilityMeasure P]
    (hA33 : ∀ {r : Plane →L[ℝ] ℝ}, r ∈ slopeSet P →
      ∃ r' ∈ slopeSet P, ∀ x : Plane, r' x = r (planeRot x))
    {r : Plane →L[ℝ] ℝ} (h : -r ∈ slopeSet P) : r ∈ slopeSet P := by
  obtain ⟨r1, hr1, h1⟩ := hA33 h
  obtain ⟨r2, hr2, h2⟩ := hA33 hr1
  have heq : r2 = r := by
    ext x
    rw [h2, h1, expectationGeomRot_rot2, map_neg, neg_apply, neg_neg]
  exact heq ▸ hr2

theorem expectation_exists_exterior_ray (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (hA15 : ∀ {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G r → ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (G ω x) ⊆ contactArc μ r)
    (hA20 : ∀ {G H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G r → IsCanonicalFamily P H r →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, G ω x = H ω x)
    (hA21 : ∀ {G₁ G₂ G₃ : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r₁ r₂ r₃ : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G₁ r₁ → IsCanonicalFamily P G₂ r₂ → IsCanonicalFamily P G₃ r₃ →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ,
        EndsCCW (G₁ ω x) (G₂ ω x) (G₃ ω x) ↔ SlopeCCW r₁ r₂ r₃)
    (hA31 : ∀ (s : ℕ → Plane →L[ℝ] ℝ) (r : Plane →L[ℝ] ℝ), (∀ n, s n ∈ slopeSet P) →
      ((∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW (s n) (s (n + 1)) r) ∨
        ∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW r (s (n + 1)) (s n)) →
      Tendsto s atTop (𝓝 r) →
      ∀ (Gs : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
        (∀ n, IsCanonicalFamily P (Gs n) (s n)) → IsCanonicalFamily P G r →
        ∀ᵐ ω ∂P, (∀ x : ℤ × ℤ, Tendsto (fun n => Gs n ω x) atTop (𝓝 (G ω x))) ∧
          ∃ (Bs : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ) (B : ℤ × ℤ → ℤ × ℤ → ℝ),
            (∀ n, IsBusemann ω (Gs n ω 0) (Bs n)) ∧ IsBusemann ω (G ω 0) B ∧
            ∀ x y : ℤ × ℤ, ∀ᶠ n in atTop, Bs n x y = B x y)
    (hA33 : ∀ {r : Plane →L[ℝ] ℝ}, r ∈ slopeSet P →
      ∃ r' ∈ slopeSet P, ∀ x : Plane, r' x = r (planeRot x))
    (hB06 : ∀ {a b : Plane →L[ℝ] ℝ}, IsGap (slopeSet P) a b →
      ∀ {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ},
      IsCanonicalFamily P Ga a → IsCanonicalFamily P Gb b →
      ∀ᵐ ω ∂P, (∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (Ga ω x) g (Gb ω x)) ∨
        ∀ x : ℤ × ℤ, {g | g ∈ rays ω x ∧ EndsCCW (Ga ω x) g (Gb ω x)}.Infinite)
    (hDc : IsClosed (slopeSet P)) (hDs : ∀ r ∈ slopeSet P, IsSupporting μ r)
    {p : Plane} (hact : IsActiveCorner P μ p) {rm rp : Plane →L[ℝ] ℝ}
    (hm : rm ∈ (supportSet μ p).extremePoints ℝ)
    (hp : rp ∈ (supportSet μ p).extremePoints ℝ)
    (hparam : cornerSupportParam p rm < cornerSupportParam p rp)
    (horient : ∀ r ∈ supportInterior μ p, SlopeCCW rm r rp)
    {Gm Gn Gnr : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGm : IsCanonicalFamily P Gm rm) (hGn : IsCanonicalFamily P Gn (-rm))
    (hGnr : IsCanonicalFamily P Gnr (-rp)) :
    ∃ E : Config → ℕ → ℤ × ℤ, (∀ k, Measurable fun ω => E ω k) ∧
      ∀ᵐ ω ∂P, E ω ∈ rays ω 0 ∧ dir (E ω) = {-(‖p‖⁻¹ • p)} ∧
        EndsCCW (Gn ω 0) (E ω) (Gnr ω 0) := by
  have hμ' : ∀ x, μ.1 (planeRot x) = μ.1 x := fun x =>
    (isShapeNorm_symmetric P hP.symmetric hμ x).1
  have hact' := expectationExt_isActiveCorner_neg P hP μ hμ hA33 hact
  have hGm' : IsCanonicalFamily P Gm (-(-rm)) := by rwa [neg_neg]
  have hnD : -(-rp) ∈ slopeSet P := by
    rw [neg_neg]; exact expectationExt_neg_mem_slopeSet P hA33 ⟨Gnr, hGnr⟩
  obtain ⟨Km, Kp, hKm, hKp, hord, -⟩ := expectation_exists_inner_barrier_system P hP μ hμ
    hA15 hA20 hA21 hA31 hB06 hDc hDs hact'
    (rm := -rm) (rp := -rp)
    ((expectationExt_mem_extremePoints_neg_iff hμ').mpr (by rwa [neg_neg]))
    ((expectationExt_mem_extremePoints_neg_iff hμ').mpr (by rwa [neg_neg]))
    (by rw [expectationExt_cornerSupportParam_neg, expectationExt_cornerSupportParam_neg]
        exact hparam)
    (fun r hr => by
      have h := horient (-r) ((expectationExt_mem_supportInterior_neg_iff hμ').mp hr)
      rw [← expectationExt_slopeCCW_neg] at h
      simpa using h)
    hnD hGn hGnr hGm'
  refine ⟨Km 0, hKm 0, ?_⟩
  filter_upwards [hord, ae_isMetricConfig P hP, hGn.1.2.1, hGnr.1.2.1] with ω h hω hn hnr
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := h 0
  refine ⟨h1, ?_, Barrier.endsCCW_trans_left hω (hn 0) h1 h2 (hnr 0) h5 h6⟩
  rw [h3, norm_neg, smul_neg]
