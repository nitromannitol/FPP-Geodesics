/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.Flux
public import AhlbergHoffman.A2.PartE.Route.CrossFlux
public import AhlbergHoffman.A2.PartC.Barrier.SparseSlopes

/-!
# Corner direction of the mean flux

The order of the interior supports fixes the sign
of the quarter turn, and the mean flux of a level cocycle and the mean canonical cocycles identify its pairings.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace OneCornerCrossingAux

/-- An extreme support is one of the two transverse endpoints. -/
theorem extreme_support_eq_endpoint {μ : PlaneNorm} {p : Plane} (hp : IsCorner μ p)
    {a : Slope} (ha : a ∈ (supportSet μ p).extremePoints ℝ) :
    ∃ l h : Slope, l ∈ (supportSet μ p).extremePoints ℝ ∧
      h ∈ (supportSet μ p).extremePoints ℝ ∧
      (∀ r ∈ supportSet μ p, PartC.cornerSupportParam p l ≤ PartC.cornerSupportParam p r ∧
        PartC.cornerSupportParam p r ≤ PartC.cornerSupportParam p h) ∧ (a = l ∨ a = h) := by
  obtain ⟨l, h, hl, hh, _, hb, hrep⟩ := PartC.corner_supportSet_segment_representation hp
  refine ⟨l, h, hl, hh, hb, ?_⟩
  obtain ⟨c, d, hc, hd, hcd, he⟩ := hrep a ha.1
  by_cases hc0 : c = 0
  · right
    have hd1 : d = 1 := by linarith only [hcd, hc0]
    simpa only [hc0, hd1, zero_smul, one_smul, zero_add] using he
  by_cases hd0 : d = 0
  · left
    have hc1 : c = 1 := by linarith only [hcd, hd0]
    simpa only [hd0, hc1, zero_smul, one_smul, add_zero] using he
  left
  exact (ha.2 hl.1 hh.1 ⟨c, d, lt_of_le_of_ne hc (Ne.symm hc0),
    lt_of_le_of_ne hd (Ne.symm hd0), hcd, he.symm⟩).symm

theorem interior_support_param_lt {μ : PlaneNorm} {p : Plane} (hp : IsCorner μ p)
    {a r₁ r₂ : Slope} (ha : a ∈ (supportSet μ p).extremePoints ℝ)
    (h₁ : r₁ ∈ supportInterior μ p) (h₂ : r₂ ∈ supportInterior μ p)
    (ho : SlopeCCW a r₁ r₂) :
    PartC.cornerSupportParam p r₁ < PartC.cornerSupportParam p r₂ := by
  obtain ⟨l, h, hl, hh, hb, he⟩ := extreme_support_eq_endpoint hp ha
  have hb₁ := PartC.corner_supportInterior_param_between hp.1 hl.1 hh.1
    (fun r hr => (hb r hr).1) (fun r hr => (hb r hr).2) hl hh h₁
  have hb₂ := PartC.corner_supportInterior_param_between hp.1 hl.1 hh.1
    (fun r hr => (hb r hr).1) (fun r hr => (hb r hr).2) hl hh h₂
  have hp0 : p ≠ 0 := by intro he; simpa [he] using hp.1
  have hne : PartC.cornerSupportParam p r₁ ≠ PartC.cornerSupportParam p r₂ := by
    intro heq
    have heq' := PartC.cornerSupportParam_injective hp.1 h₁.1 h₂.1 heq
    subst r₂
    exact ho.not_swap ho
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt
  exfalso
  apply ho.not_swap
  rcases he with rfl | rfl
  · apply PartC.slopeCCW_of_positive_frame_ratios hp0
      (by rw [hl.1.2]; norm_num) (by rw [h₂.1.2]; norm_num) (by rw [h₁.1.2]; norm_num)
    · simpa only [PartC.cornerSupportParam, hl.1.2, h₂.1.2, div_one] using hb₂.1
    · simpa only [PartC.cornerSupportParam, h₂.1.2, h₁.1.2, div_one] using hgt
  · have ho' : SlopeCCW r₂ r₁ a := by
      apply PartC.slopeCCW_of_positive_frame_ratios hp0
        (by rw [h₂.1.2]; norm_num) (by rw [h₁.1.2]; norm_num) (by rw [hh.1.2]; norm_num)
      · simpa only [PartC.cornerSupportParam, h₂.1.2, h₁.1.2, div_one] using hgt
      · simpa only [PartC.cornerSupportParam, h₁.1.2, hh.1.2, div_one] using hb₁.2
    exact ho'.rotate.rotate

end OneCornerCrossingAux

theorem Route.F111 (hF109 : Stmt.F109) (hF110 : Stmt.F110) : Stmt.F111 := by
  intro P _ hP μ hμ C hC p u hu a b r₁ r₂ ha hb hr₁ hr₂ hord
  have hlt := OneCornerCrossingAux.interior_support_param_lt hu.1 ha hr₁.2 hr₂.2 hord.1
  have hne : r₁ ≠ r₂ := by intro he; simp [he] at hlt
  have hgap : PartE.IsGapDirection μ r₁ r₂ u := by
    refine ⟨p, hu.1.1, ?_, hu.2⟩
    intro r hr ho
    exact (PartC.Barrier.mem_supportSet_of_slopeCCW hu.1.1 hr₁.2.1 hr₂.2.1 hlt hr ho).1.2
  have hrot := PartE.crossFlux_neg_rotSlope_eq_norm_smul hr₁.2.1.1 hr₂.2.1.1 hne hgap
  obtain ⟨hi, he⟩ := hF109 P hP hC hr₁.1 hr₂.1
  refine ⟨hi, ?_⟩
  rw [← hrot]
  apply ext_inner_right ℝ
  intro w
  rw [he]
  have hmean (z : Vertex) : Integrable (fun ω => level C r₁ r₂ ω z) P ∧
      ∫ ω, level C r₁ r₂ ω z ∂P = (r₂ - r₁) (toPlane z) := by
    obtain ⟨hi₁, he₁⟩ := hF110 P hP hC hr₁.1 z
    obtain ⟨hi₂, he₂⟩ := hF110 P hP hC hr₂.1 z
    refine ⟨hi₂.sub hi₁, ?_⟩
    change (∫ ω, C.B r₂ ω 0 z - C.B r₁ ω 0 z ∂P) = _
    rw [integral_sub hi₂ hi₁, he₁, he₂, sub_apply]
  rw [integral_add ((hmean (1, 0)).1.mul_const _) ((hmean (0, 1)).1.mul_const _),
    integral_mul_const, integral_mul_const, (hmean (1, 0)).2, (hmean (0, 1)).2]
  rw [real_inner_comm, inner_neg_right]
  simp only [rotSlope, planeRot, inner_plane, toPlane, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end AhlbergHoffman.A2.PartF
