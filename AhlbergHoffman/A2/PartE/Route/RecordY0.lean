/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.PartE.Route.ClassBounds
public import AhlbergHoffman.A2.PartE.Route.CrossIterCov
public import AhlbergHoffman.A2.PartE.Route.HitCovariant
public import AhlbergHoffman.A2.PartE.Route.LineCore
public import AhlbergHoffman.A2.PartE.Route.PlusMeasure
public import AhlbergHoffman.A2.PartE.Route.VertexKey

/-!
# `y_0` and `w_n` are Borel, `w_n` lies on the line and satisfies the cocycle identity

* `recordY0_measurableSet_mem_hitSet`: `{χ | v ∈ Λ_*^σ(χ)}` is Borel, a countable union of countable intersections
  of the Borel sets `{χ | v ∈ V(g_n^σ(χ))}`;
* `recordY0_measurable_y0`: `y_0 = firstVertex (Λ_*^σ)` is Borel (`measurable_firstVertex`);
* `recordY0_measurable_wPos`: `w_n = z_n + y_0 ∘ S^n` is Borel (`S^n` is measurable, `z_n` is Borel);
* `recordY0_ae_hitSet_iterate`: almost surely for `P_+`, the covariance `Λ_*^σ(S^m χ) = Λ_*^σ(χ) - z_m(χ)`
  holds along the whole `S`-orbit of `χ` (the iterates `S^n` preserve `P_+`);
* `recordY0_ae_zPos`: the cocycle `z_m(S^n χ) = z_{m+n}(χ) - z_n(χ)` holds `P_+`-almost surely
  (`P_+ ≪ M`);
* `measurable_y0_wPos_route`: the three clauses.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- `{χ | v ∈ Λ_*^σ(χ)}` is Borel: it is `⋃_{N₀ ≥ 1} ⋂_{N ≥ N₀} {χ | v ∈ V(g_{-N}^σ(χ))}`. -/
theorem recordY0_measurableSet_mem_hitSet (P : Measure Config) {Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) (σ : Bool) (v : Vertex) :
    MeasurableSet {ξ : CrossState D | v ∈ hitSet D G ξ σ} := by
  have h : {ξ : CrossState D | v ∈ hitSet D G ξ σ} =
      ⋃ N₀ ∈ Ici (1 : ℕ), ⋂ N ∈ Ici N₀,
        {ξ : CrossState D | v ∈ range (sideRay D G ξ σ (-(N : ℤ)))} := by
    ext ξ
    simp only [hitSet, mem_ofPred_eq, mem_iUnion, mem_iInter]
  rw [h]
  exact MeasurableSet.biUnion (Set.to_countable _) fun N₀ _ =>
    MeasurableSet.biInter (Set.to_countable _) fun N _ =>
      measurableSet_mem_range_sideRay_route P hD hG σ v (-(N : ℤ))

/-- `y_0` is Borel. -/
theorem recordY0_measurable_y0 (P : Measure Config) {Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) (σ : Bool) : Measurable (y0 D G σ) :=
  measurable_firstVertex (A := fun ξ : CrossState D => hitSet D G ξ σ)
    (recordY0_measurableSet_mem_hitSet P hD hG σ)

/-- `w_n = z_n + y_0 ∘ S^n` is Borel, given that `S^n` and `z_n` are. -/
theorem recordY0_measurable_wPos (P : Measure Config) {Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) (σ : Bool) (n : ℤ) (hS : Measurable (crossIter D n)) :
    Measurable fun ξ : CrossState D => wPos D G σ ξ n := by
  have hz : Measurable fun ξ : CrossState D => zPos D ξ n := crossMeas_measurable_zPos hD n
  have hy : Measurable fun ξ : CrossState D => y0 D G σ (crossIter D n ξ) :=
    (recordY0_measurable_y0 P hD hG σ).comp hS
  exact (measurable_of_countable (fun p : Vertex × Vertex => p.1 + p.2)).comp (hz.prodMk hy)

/-- The cocycle of the crossing sequence, `z_m(S^n χ) = z_{m+n}(χ) - z_n(χ)`, holds `P_+`-almost surely. -/
theorem recordY0_ae_zPos (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    (u : Plane) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ n m : ℤ, zPos D (crossIter D n ξ) m = zPos D ξ (m + n) - zPos D ξ n := by
  have hAC : plusMeasure P D Ω u ≪ crossMeasure P D Ω := ProbabilityTheory.cond_absolutelyContinuous
  filter_upwards [hAC.ae_le (ae_crossIter_covariant_route P hP hD hΩ)] with ξ h n m
  exact (h n).2 m |>.1

/-- Almost surely for `P_+`, the covariance of the hit set holds along the whole `S`-orbit of `χ`:
`Λ_*^σ(S^m S^n χ) = Λ_*^σ(S^n χ) - z_m(S^n χ)` for all `n, m`. -/
theorem recordY0_ae_hitSet_iterate (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {u : Plane} (σ : Bool)
    (hτ : ∀ z : ℤ, MeasurePreserving (crossIter D z) (plusMeasure P D Ω u) (plusMeasure P D Ω u)) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ n m : ℤ,
      hitSet D G (crossIter D m (crossIter D n ξ)) σ =
        (fun v => v - zPos D (crossIter D n ξ) m) '' hitSet D G (crossIter D n ξ) σ := by
  have hE := hitSet_crossIter_route P hP hD hΩ u σ
  exact ae_all_iff.2 fun n => ((hτ n).quasiMeasurePreserving.ae hE).mono fun ξ h m => h m

/-- `y_0` and `w_n` are Borel; for `P_+`-almost every `χ ∈ Σ_σ`, `w_n(χ) ∈ Λ_*^σ(χ)` and
`w_{n+m}(χ) = z_n(χ) + w_m(S^n χ)` (`measurable_y0_wPos`). -/
theorem measurable_y0_wPos_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool) :
    Measurable (y0 D G σ) ∧ (∀ n : ℤ, Measurable fun ξ : CrossState D => wPos D G σ ξ n) ∧
      ∀ᵐ ξ ∂(plusMeasure P D Ω u), ξ ∈ sigmaSet D G Gm Ga Gb Ω u σ → ∀ n m : ℤ,
        wPos D G σ ξ n ∈ hitSet D G ξ σ ∧
          wPos D G σ ξ (n + m) = zPos D ξ n + wPos D G σ (crossIter D n ξ) m := by
  obtain ⟨-, hτ, -⟩ := classBounds_hypotheses P hP hab hGa hGb hD hG hΩ hμ hu σ
  refine ⟨recordY0_measurable_y0 P hD hG σ, fun n =>
    recordY0_measurable_wPos P hD hG σ n (hτ n).measurable, ?_⟩
  have hE := hitSet_crossIter_route P hP hD hΩ u σ
  have hE2 := recordY0_ae_hitSet_iterate P hP hD hΩ σ hτ
  have hZ := recordY0_ae_zPos P hP hD hΩ u
  filter_upwards [hE, hE2, hZ] with ξ h1 h2 h3 hξ n m
  have hne : ∀ j : ℤ, (hitSet D G (crossIter D j ξ) σ).Nonempty := fun j => by
    rw [h1 j]; exact hξ.2.image _
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw, hwe⟩ := (h1 n ▸ firstVertex_mem (hne n) :
      y0 D G σ (crossIter D n ξ) ∈ (fun v => v - zPos D ξ n) '' hitSet D G ξ σ)
    have hwe' : w - zPos D ξ n = y0 D G σ (crossIter D n ξ) := hwe
    have : wPos D G σ ξ n = w := by
      rw [wPos, ← hwe']
      exact add_sub_cancel _ _
    rwa [this]
  · have hset : hitSet D G (crossIter D (n + m) ξ) σ =
        hitSet D G (crossIter D m (crossIter D n ξ)) σ := by
      rw [h1 (n + m), h2 n m, h1 n, Set.image_image, h3 n m]
      congr 1
      funext v
      rw [add_comm m n]
      abel
    have hy : y0 D G σ (crossIter D (n + m) ξ) = y0 D G σ (crossIter D m (crossIter D n ξ)) := by
      unfold y0; rw [hset]
    unfold wPos
    rw [hy, h3 n m, add_comm m n]
    abel

end AhlbergHoffman.A2.PartE
