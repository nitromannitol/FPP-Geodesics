/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.GeomLimit
public import AhlbergHoffman.A2.PartC.Expectation.GeomQuarter
public import AhlbergHoffman.A2.PartC.Expectation.GeomRotation
public import AhlbergHoffman.A2.PartC.Expectation.GeomParallelogram
public import AhlbergHoffman.A2.PartC.Expectation.GeomGap
public import AhlbergHoffman.A2.PartC.Expectation.GeomArc
public import AhlbergHoffman.A2.PartC.Barrier.GapEndpoints
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem

/-! # Direction arcs of the minor-gap lemma, one lemma per wedge case -/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartC

open AhlbergHoffman

theorem expectationGeom_arc_of_union {μ : PlaneNorm}
    (hrot : ∀ x : Plane, μ.1 (planeRot x) = μ.1 x) {a r : Plane →L[ℝ] ℝ}
    (ha : IsSupporting μ a) (hr : IsSupporting μ r)
    (hmeet : (contactArc μ a ∩ contactArc μ r).Nonempty)
    (hanti : ∀ u ∈ contactArc μ a, ∀ v ∈ contactArc μ r, v ≠ -u)
    {w : Plane} (hw : w ∈ contactArc μ a ∪ contactArc μ r) :
    ∃ A : Set Plane, A ⊆ Metric.sphere (0 : Plane) 1 ∧ IsCompact A ∧ IsConnected A ∧ w ∈ A ∧
      contactArc μ a ∪ contactArc μ r ⊆ A ∧
      ∃ ξ : ℤ × ℤ, IsPrimitiveVec ξ ∧ ∀ z ∈ A, 0 < (ξ.1 : ℝ) * z 0 + (ξ.2 : ℝ) * z 1 := by
  obtain ⟨ξ, hξ, hpos⟩ := expectationGeom_union_contactArc_primitive_pos hrot ha hr hmeet hanti
  have hK : IsCompact (contactArc μ a ∪ contactArc μ r) :=
    (expectationGeom_isCompact_contactArc μ a).union (expectationGeom_isCompact_contactArc μ r)
  have hKs : contactArc μ a ∪ contactArc μ r ⊆ Metric.sphere (0 : Plane) 1 := by
    rintro x (hx | hx) <;> simpa using hx.1
  obtain ⟨A, h1, h2, h3, h4, h5, h6⟩ := expectationGeom_exists_arc_of_pos hK hKs hw hpos
  exact ⟨A, h1, h2, h3, h4, h5, ξ, hξ, h6⟩

theorem expectationGeom_arc_of_contactArc {μ : PlaneNorm}
    (hrot : ∀ x : Plane, μ.1 (planeRot x) = μ.1 x) {r : Plane →L[ℝ] ℝ} (hr : IsSupporting μ r)
    {w : Plane} (hw : w ∈ contactArc μ r) :
    ∃ A : Set Plane, A ⊆ Metric.sphere (0 : Plane) 1 ∧ IsCompact A ∧ IsConnected A ∧ w ∈ A ∧
      contactArc μ r ⊆ A ∧
      ∃ ξ : ℤ × ℤ, IsPrimitiveVec ξ ∧ ∀ z ∈ A, 0 < (ξ.1 : ℝ) * z 0 + (ξ.2 : ℝ) * z 1 := by
  have := expectationGeom_arc_of_union hrot hr hr ⟨w, hw, hw⟩ ?_ (Or.inl hw)
  · simpa using this
  · intro u hu v hv h
    have := expectationGeom_inner_nonneg_of_mem_contactArc hrot hr hu hv
    have hn : ‖u‖ = 1 := hu.1
    have h0 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have := EuclideanSpace.norm_eq u
      rw [Fin.sum_univ_two] at this
      have h2 : Real.sqrt (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) = 1 := by rw [← this, hn]
      have h3 := (Real.sqrt_eq_one).1 h2
      simpa using h3
    subst h
    simp at this
    nlinarith

theorem expectationGeom_eventually_arc_of_tendsto {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ}
    {s : ℕ → Plane →L[ℝ] ℝ} (hlim : Tendsto s atTop (𝓝 r)) {w : Plane}
    (hw : w ∈ contactArc μ r) :
    ∀ᶠ n in atTop, ∃ A : Set Plane, A ⊆ Metric.sphere (0 : Plane) 1 ∧ IsCompact A ∧
      IsConnected A ∧ w ∈ A ∧ contactArc μ (s n) ∪ contactArc μ r ⊆ A ∧
      ∃ ξ : ℤ × ℤ, IsPrimitiveVec ξ ∧ ∀ z ∈ A, 0 < (ξ.1 : ℝ) * z 0 + (ξ.2 : ℝ) * z 1 := by
  obtain ⟨ξ, hξ, hev⟩ := expectationGeom_eventually_primitive_pos (μ := μ) hlim
  filter_upwards [hev] with n hn
  have hK : IsCompact (contactArc μ (s n) ∪ contactArc μ r) :=
    (expectationGeom_isCompact_contactArc μ _).union (expectationGeom_isCompact_contactArc μ r)
  have hKs : contactArc μ (s n) ∪ contactArc μ r ⊆ Metric.sphere (0 : Plane) 1 := by
    rintro x (hx | hx) <;> simpa using hx.1
  obtain ⟨A, h1, h2, h3, h4, h5, h6⟩ :=
    expectationGeom_exists_arc_of_pos hK hKs (Or.inr hw) hn
  exact ⟨A, h1, h2, h3, h4, h5, ξ, hξ, h6⟩

theorem expectationGeom_arc_of_gapEmpty (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (hA33 : ∀ {r : Plane →L[ℝ] ℝ}, r ∈ slopeSet P →
      ∃ r' ∈ slopeSet P, ∀ x : Plane, r' x = r (planeRot x))
    (hDs : ∀ r ∈ slopeSet P, IsSupporting μ r)
    {p : Plane} (hact : IsActiveCorner P μ p)
    {a b : Plane →L[ℝ] ℝ} (ha : IsSupporting μ a) (hb : IsSupporting μ b)
    (hgap : IsGap (slopeSet P) a b) (hempty : GapEmpty P a b)
    {q : Plane} (hq : μ.1 q = 1)
    (hJ : ∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW a r b → r ∈ supportInterior μ q)
    {w : Plane} (hw : w ∈ contactArc μ a ∪ contactArc μ b) :
    ∃ A : Set Plane, A ⊆ Metric.sphere (0 : Plane) 1 ∧ IsCompact A ∧ IsConnected A ∧ w ∈ A ∧
      contactArc μ a ∪ contactArc μ b ⊆ A ∧
      ∃ ξ : ℤ × ℤ, IsPrimitiveVec ξ ∧ ∀ z ∈ A, 0 < (ξ.1 : ℝ) * z 0 + (ξ.2 : ℝ) * z 1 := by
  have hrot := fun x => (isShapeNorm_symmetric P hP.symmetric hμ x).1
  have hquarter : ∀ {s : Plane →L[ℝ] ℝ}, IsSupporting μ s → ∀ {u v : Plane},
      u ∈ contactArc μ s → v ∈ contactArc μ s → 0 ≤ u 0 * v 0 + u 1 * v 1 :=
    fun hs _ _ hu hv => expectationGeom_inner_nonneg_of_mem_contactArc hrot hs hu hv
  have hanti := expectationGeomGap_not_antipodal P μ
    (fun hp => expectationGeom_isActiveCorner_planeRot P hP μ hμ hA33 hp)
    (fun ha hr _ hmeet _ _ hu hv huv =>
      expectationGeom_parallelogram_of_antipodal_of_quarter hquarter ha hr hmeet hu hv huv)
    hDs hact ha hb hgap hempty hq hJ
  have hab : a ≠ b := hgap.2.2.1
  have hend := Barrier.mem_supportSet_endpoints_of_arc ha hb hab
    (fun r hr hc => (hJ r hr hc).1.2)
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hpos : 0 < ‖q‖ := norm_pos_iff.2 hq0
  have hmeet : (contactArc μ a ∩ contactArc μ b).Nonempty := by
    refine ⟨‖q‖⁻¹ • q, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [norm_smul]; simp [hpos.ne']
    · rw [map_smul_eq_mul]; simp [hq, hend.1.2]
    · rw [norm_smul]; simp [hpos.ne']
    · rw [map_smul_eq_mul]; simp [hq, hend.2.2]
  exact expectationGeom_arc_of_union hrot ha hb hmeet hanti hw

end AhlbergHoffman.A2.PartC
