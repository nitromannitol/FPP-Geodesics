/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.Infra.Convex.Basic

/-!
# Auxiliary facts for the compactness of `E_*`

In dimension two the set of extreme points of a closed convex set is closed. We prove this in the
plane of functionals `Plane →L[ℝ] ℝ`, with coordinates `ρ ↦ (ρ e₀, ρ e₁)` and barycentric
coordinates of a triangle given by Cramer's rule. If a limit `x` of extreme points lies in the
relative interior of a segment `[a, b]` of the set, then the extreme points near `x` lie on the
line `ab`, or on one of its two sides. On the line they would lie inside `]a, b[`. On a side, a
fixed extreme point `p` on that side makes every other nearby extreme point on that side a
non-vertex of the triangle `abp`. The dual ball is convex and compact.
-/

@[expose] public section

open Set Filter Topology

namespace AhlbergHoffman.A2.Prescribed

/-! ### Coordinates and determinant on the dual plane -/

/-- The first coordinate `ρ ↦ ρ e₀` of a functional on the plane. -/
noncomputable def extCompactX : (Plane →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ AhlbergHoffman.Convex.e0

/-- The second coordinate `ρ ↦ ρ e₁` of a functional on the plane. -/
noncomputable def extCompactY : (Plane →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ AhlbergHoffman.Convex.e1

@[simp] theorem extCompactX_apply (ρ : Plane →L[ℝ] ℝ) :
    extCompactX ρ = ρ AhlbergHoffman.Convex.e0 := rfl

@[simp] theorem extCompactY_apply (ρ : Plane →L[ℝ] ℝ) :
    extCompactY ρ = ρ AhlbergHoffman.Convex.e1 := rfl

/-- A functional on the plane is determined by its two coordinates. -/
theorem extCompact_ext {ρ σ : Plane →L[ℝ] ℝ} (h0 : extCompactX ρ = extCompactX σ)
    (h1 : extCompactY ρ = extCompactY σ) : ρ = σ := by
  ext x
  rw [AhlbergHoffman.Convex.decomp x]
  simp only [map_add, map_smul]
  rw [extCompactX_apply, extCompactX_apply] at h0
  rw [extCompactY_apply, extCompactY_apply] at h1
  rw [h0, h1]

/-- The cross product of two functionals in coordinates. -/
noncomputable def extCompactDet (u v : Plane →L[ℝ] ℝ) : ℝ :=
  extCompactX u * extCompactY v - extCompactY u * extCompactX v

/-! ### Barycentric coordinates of a triangle -/

/-- Barycentric coordinate of `y` at the vertex `b` of the triangle `a, b, e`. -/
noncomputable def extCompactWb (a b e y : Plane →L[ℝ] ℝ) : ℝ :=
  extCompactDet (y - a) (e - a) / extCompactDet (b - a) (e - a)

/-- Barycentric coordinate of `y` at the vertex `e` of the triangle `a, b, e`. -/
noncomputable def extCompactWe (a b e y : Plane →L[ℝ] ℝ) : ℝ :=
  extCompactDet (b - a) (y - a) / extCompactDet (b - a) (e - a)

/-- Cramer's rule, written with real coordinates. -/
theorem extCompact_alg (a0 a1 b0 b1 e0 e1 y0 y1 D : ℝ)
    (hDd : D = (b0 - a0) * (e1 - a1) - (b1 - a1) * (e0 - a0)) (hD : D ≠ 0) :
    y0 = (1 - ((y0 - a0) * (e1 - a1) - (y1 - a1) * (e0 - a0)) / D
        - ((b0 - a0) * (y1 - a1) - (b1 - a1) * (y0 - a0)) / D) * a0
      + (((y0 - a0) * (e1 - a1) - (y1 - a1) * (e0 - a0)) / D) * b0
      + (((b0 - a0) * (y1 - a1) - (b1 - a1) * (y0 - a0)) / D) * e0 ∧
    y1 = (1 - ((y0 - a0) * (e1 - a1) - (y1 - a1) * (e0 - a0)) / D
        - ((b0 - a0) * (y1 - a1) - (b1 - a1) * (y0 - a0)) / D) * a1
      + (((y0 - a0) * (e1 - a1) - (y1 - a1) * (e0 - a0)) / D) * b1
      + (((b0 - a0) * (y1 - a1) - (b1 - a1) * (y0 - a0)) / D) * e1 := by
  constructor
  · field_simp
    rw [hDd]
    ring
  · field_simp
    rw [hDd]
    ring

theorem extCompact_frame_eq {a b e : Plane →L[ℝ] ℝ} (hD : extCompactDet (b - a) (e - a) ≠ 0)
    (y : Plane →L[ℝ] ℝ) :
    y = (1 - extCompactWb a b e y - extCompactWe a b e y) • a + extCompactWb a b e y • b +
      extCompactWe a b e y • e := by
  have key := extCompact_alg (extCompactX a) (extCompactY a) (extCompactX b) (extCompactY b)
    (extCompactX e) (extCompactY e) (extCompactX y) (extCompactY y)
    (extCompactDet (b - a) (e - a)) (by simp [extCompactDet]) hD
  apply extCompact_ext
  · simpa only [extCompactWb, extCompactWe, extCompactDet, map_sub, map_add, map_smul,
      smul_eq_mul] using key.1
  · simpa only [extCompactWb, extCompactWe, extCompactDet, map_sub, map_add, map_smul,
      smul_eq_mul] using key.2

theorem extCompact_continuous_wb (a b e : Plane →L[ℝ] ℝ) :
    Continuous (extCompactWb a b e) := by
  unfold extCompactWb extCompactDet
  fun_prop

theorem extCompact_continuous_we (a b e : Plane →L[ℝ] ℝ) :
    Continuous (extCompactWe a b e) := by
  unfold extCompactWe extCompactDet
  fun_prop

theorem extCompact_frame_segment {a b e : Plane →L[ℝ] ℝ}
    (hD : extCompactDet (b - a) (e - a) ≠ 0) {u v : ℝ} (huv : u + v = 1) :
    extCompactWb a b e (u • a + v • b) = v ∧ extCompactWe a b e (u • a + v • b) = 0 := by
  obtain rfl : u = 1 - v := by linarith
  constructor
  · unfold extCompactWb
    rw [div_eq_iff hD]
    simp only [extCompactDet, map_sub, map_add, map_smul, smul_eq_mul]
    ring
  · unfold extCompactWe
    rw [show extCompactDet (b - a) ((1 - v) • a + v • b - a) = 0 by
      simp only [extCompactDet, map_sub, map_add, map_smul, smul_eq_mul]
      ring, zero_div]

/-- For `a ≠ b` there is a point `e` with `a, b, e` affinely independent. -/
theorem extCompact_exists_det_ne {a b : Plane →L[ℝ] ℝ} (hab : a ≠ b) :
    ∃ e : Plane →L[ℝ] ℝ, extCompactDet (b - a) (e - a) ≠ 0 := by
  have h00 : extCompactX (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) = 1 := by
    simp [AhlbergHoffman.Convex.e0]
  have h01 : extCompactY (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) = 0 := by
    simp [AhlbergHoffman.Convex.e1]
  have h10 : extCompactX (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ) = 0 := by
    simp [AhlbergHoffman.Convex.e0]
  have h11 : extCompactY (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ) = 1 := by
    simp [AhlbergHoffman.Convex.e1]
  by_cases h0 : extCompactX (b - a) = 0
  · have h1 : extCompactY (b - a) ≠ 0 := by
      intro h1
      apply hab
      have : b - a = 0 := extCompact_ext (by simpa using h0) (by simpa using h1)
      exact (sub_eq_zero.1 this).symm
    refine ⟨a + EuclideanSpace.proj 0, ?_⟩
    simp only [extCompactDet, add_sub_cancel_left, h00, h01]
    intro h
    apply h1
    linarith
  · refine ⟨a + EuclideanSpace.proj 1, ?_⟩
    simp only [extCompactDet, add_sub_cancel_left, h10, h11]
    intro h
    apply h0
    linarith

/-! ### Extreme points near the relative interior of a segment -/

/-- Extreme points of a convex set on the positive side of the line `ab` cannot accumulate at a
point of the open segment `]a, b[`. -/
theorem extCompact_not_mem_closure_pos {K : Set (Plane →L[ℝ] ℝ)} (hK : Convex ℝ K)
    {a b x : Plane →L[ℝ] ℝ} (ha : a ∈ K) (hb : b ∈ K) (hx : x ∈ openSegment ℝ a b) :
    x ∉ closure (K.extremePoints ℝ ∩ {y | 0 < extCompactDet (b - a) (y - a)}) := by
  intro hcl
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hx
  have hne : (K.extremePoints ℝ ∩ {y | 0 < extCompactDet (b - a) (y - a)}).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, closure_empty] at hcl
    exact hcl
  obtain ⟨p, hpe, hpD⟩ := hne
  have hpD' : 0 < extCompactDet (b - a) (p - a) := hpD
  have hD0 : extCompactDet (b - a) (p - a) ≠ 0 := hpD'.ne'
  obtain ⟨hwb, hwe⟩ := extCompact_frame_segment (a := a) (b := b) (e := p) hD0 huv
  have hcb := extCompact_continuous_wb a b p
  have hce := extCompact_continuous_we a b p
  have hev1 : ∀ᶠ y in 𝓝 (u • a + v • b), 0 < extCompactWb a b p y :=
    hcb.continuousAt.eventually (lt_mem_nhds (by rw [hwb]; exact hv))
  have hev2 : ∀ᶠ y in 𝓝 (u • a + v • b),
      0 < 1 - extCompactWb a b p y - extCompactWe a b p y := by
    have hc : Continuous fun y => 1 - extCompactWb a b p y - extCompactWe a b p y :=
      (continuous_const.sub hcb).sub hce
    exact hc.continuousAt.eventually (lt_mem_nhds (by beta_reduce; rw [hwb, hwe]; linarith))
  have hxp : u • a + v • b ≠ p := by
    intro h
    have : extCompactDet (b - a) (u • a + v • b - a) = 0 := by
      simp only [extCompactDet, map_sub, map_add, map_smul, smul_eq_mul]
      obtain rfl : u = 1 - v := by linarith
      ring
    rw [h] at this
    exact hD0 this
  have hev3 : ∀ᶠ y in 𝓝 (u • a + v • b), y ≠ p := isOpen_ne.mem_nhds hxp
  obtain ⟨y, ⟨hyE, hyD⟩, h1, h2, h3⟩ :=
    ((mem_closure_iff_frequently.1 hcl).and_eventually (hev1.and (hev2.and hev3))).exists
  have hyD' : 0 < extCompactDet (b - a) (y - a) := hyD
  have hwe_pos : 0 < extCompactWe a b p y := div_pos hyD' hpD'
  have hy := extCompact_frame_eq hD0 y
  set wa := 1 - extCompactWb a b p y - extCompactWe a b p y with hwa
  set wb := extCompactWb a b p y
  set we := extCompactWe a b p y
  have hsum : wa + wb = 1 - we := by rw [hwa]; ring
  have hc : 0 < wa + wb := by linarith
  have hz : (wa / (wa + wb)) • a + (wb / (wa + wb)) • b ∈ K :=
    hK ha hb (div_nonneg h2.le hc.le) (div_nonneg h1.le hc.le) (by field_simp)
  have hseg : y ∈ openSegment ℝ p ((wa / (wa + wb)) • a + (wb / (wa + wb)) • b) := by
    refine ⟨we, wa + wb, hwe_pos, hc, by linarith, ?_⟩
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hc.ne', mul_div_cancel₀ _ hc.ne']
    conv_rhs => rw [hy]
    abel
  exact h3 (hyE.2 hpe.1 hz hseg).symm

/-- Extreme points of a convex set on the line `ab` cannot accumulate at a point of the open
segment `]a, b[`. -/
theorem extCompact_not_mem_closure_zero {K : Set (Plane →L[ℝ] ℝ)}
    {a b x : Plane →L[ℝ] ℝ} (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b)
    (hx : x ∈ openSegment ℝ a b) :
    x ∉ closure (K.extremePoints ℝ ∩ {y | extCompactDet (b - a) (y - a) = 0}) := by
  intro hcl
  obtain ⟨e, he⟩ := extCompact_exists_det_ne hab
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hx
  obtain ⟨hwb, hwe⟩ := extCompact_frame_segment (a := a) (b := b) (e := e) he huv
  have hcb := extCompact_continuous_wb a b e
  have hev1 : ∀ᶠ y in 𝓝 (u • a + v • b), 0 < extCompactWb a b e y :=
    hcb.continuousAt.eventually (lt_mem_nhds (by rw [hwb]; exact hv))
  have hev2 : ∀ᶠ y in 𝓝 (u • a + v • b), extCompactWb a b e y < 1 :=
    hcb.continuousAt.eventually (gt_mem_nhds (by rw [hwb]; linarith))
  obtain ⟨y, ⟨hyE, hyD⟩, h1, h2⟩ :=
    ((mem_closure_iff_frequently.1 hcl).and_eventually (hev1.and hev2)).exists
  have hwe0 : extCompactWe a b e y = 0 := by
    have hyD' : extCompactDet (b - a) (y - a) = 0 := hyD
    unfold extCompactWe
    rw [hyD', zero_div]
  have hy := extCompact_frame_eq he y
  rw [hwe0, zero_smul, add_zero] at hy
  have hseg : y ∈ openSegment ℝ a b :=
    ⟨1 - extCompactWb a b e y - 0, extCompactWb a b e y, by linarith, h1, by ring, hy.symm⟩
  have hseg' : y ∈ openSegment ℝ b a := by rwa [openSegment_symm]
  exact hab ((hyE.2 ha hb hseg).trans (hyE.2 hb ha hseg').symm)

/-- In the plane, the extreme points of a closed convex set form a closed set. -/
theorem extCompact_isClosed_extremePoints {K : Set (Plane →L[ℝ] ℝ)} (hK : Convex ℝ K)
    (hKc : IsClosed K) : IsClosed (K.extremePoints ℝ) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  have hxK : x ∈ K := hKc.closure_subset_iff.2 extremePoints_subset hx
  by_contra hxe
  rw [mem_extremePoints] at hxe
  push Not at hxe
  obtain ⟨a, ha, b, hb, hxab, hne⟩ := hxe hxK
  have hab : a ≠ b := by
    rintro rfl
    rw [openSegment_same] at hxab
    have hxa : x = a := hxab
    exact hne hxa.symm hxa.symm
  have hxba : x ∈ openSegment ℝ b a := by rwa [openSegment_symm]
  have hsub : K.extremePoints ℝ ⊆
      (K.extremePoints ℝ ∩ {y | 0 < extCompactDet (b - a) (y - a)}) ∪
        (K.extremePoints ℝ ∩ {y | 0 < extCompactDet (a - b) (y - b)}) ∪
        (K.extremePoints ℝ ∩ {y | extCompactDet (b - a) (y - a) = 0}) := by
    intro y hy
    have hneg : extCompactDet (a - b) (y - b) = - extCompactDet (b - a) (y - a) := by
      simp only [extCompactDet, map_sub]
      ring
    rcases lt_trichotomy (extCompactDet (b - a) (y - a)) 0 with h | h | h
    · refine Or.inl (Or.inr ⟨hy, ?_⟩)
      show 0 < extCompactDet (a - b) (y - b)
      rw [hneg]
      exact neg_pos.2 h
    · exact Or.inr ⟨hy, h⟩
    · exact Or.inl (Or.inl ⟨hy, h⟩)
  have hx' := closure_mono hsub hx
  rw [closure_union, closure_union] at hx'
  rcases hx' with (h | h) | h
  · exact extCompact_not_mem_closure_pos hK ha hb hxab h
  · exact extCompact_not_mem_closure_pos hK hb ha hxba h
  · exact extCompact_not_mem_closure_zero ha hb hab hxab h

/-! ### The dual ball is compact and convex -/

theorem extCompact_convex_dualBall (μ : PlaneNorm) : Convex ℝ (dualBall μ) := by
  intro ρ hρ σ hσ s t hs ht hst x
  have h1 : ρ x ≤ μ.1 x := hρ x
  have h2 : σ x ≤ μ.1 x := hσ x
  have h3 : s * μ.1 x + t * μ.1 x = μ.1 x := by rw [← add_mul, hst, one_mul]
  have h4 := mul_le_mul_of_nonneg_left h1 hs
  have h5 := mul_le_mul_of_nonneg_left h2 ht
  show s * ρ x + t * σ x ≤ μ.1 x
  linarith

theorem extCompact_isClosed_dualBall (μ : PlaneNorm) : IsClosed (dualBall μ) := by
  have : dualBall μ = ⋂ x : Plane, {ρ : Plane →L[ℝ] ℝ | ρ x ≤ μ.1 x} := by
    ext ρ
    simp [dualBall]
  rw [this]
  exact isClosed_iInter fun x =>
    isClosed_le (ContinuousLinearMap.apply ℝ ℝ x).continuous continuous_const

theorem extCompact_isCompact_dualBall (μ : PlaneNorm) : IsCompact (dualBall μ) := by
  obtain ⟨C, hC0, hC⟩ := AhlbergHoffman.Convex.exists_le_mul_norm μ.1
  refine Metric.isCompact_of_isClosed_isBounded (extCompact_isClosed_dualBall μ) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Plane →L[ℝ] ℝ)) (r := C)).subset fun ρ hρ => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact AhlbergHoffman.Convex.norm_le_of_le (μ := μ.1) hρ hC0 hC

end AhlbergHoffman.A2.Prescribed
