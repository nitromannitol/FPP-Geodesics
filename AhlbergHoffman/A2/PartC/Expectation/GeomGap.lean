/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.GapEndpoints
public import AhlbergHoffman.A2.PartC.Expectation.GeomQuarter
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2CornerGeometry
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2CommonValue
public import AhlbergHoffman.A2.Core.Corners

/-! # No antipodal contact pair across an empty gap -/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartC

/-- The setting after `hpar`: `μ = max (|a|, |b|)` and `a, b` both norm `q`. -/
structure expectationGeomGap_Setup (μ : PlaneNorm) (a b : Plane →L[ℝ] ℝ) (q : Plane) : Prop where
  ha : IsSupporting μ a
  hb : IsSupporting μ b
  hab : a ≠ b
  hmax : ∀ x, μ.1 x = max |a x| |b x|
  hq : μ.1 q = 1
  haq : a q = 1
  hbq : b q = 1

variable {μ : PlaneNorm} {a b : Plane →L[ℝ] ℝ} {q : Plane}

theorem expectationGeomGap_eq_zero (h : expectationGeomGap_Setup μ a b q) {x : Plane}
    (h1 : a x = 0) (h2 : b x = 0) : x = 0 := by
  apply μ.2 x
  rw [h.hmax, h1, h2]; simp

theorem expectationGeomGap_eq_of_apply_eq (h : expectationGeomGap_Setup μ a b q) {x y : Plane}
    (h1 : a x = a y) (h2 : b x = b y) : x = y := by
  have := expectationGeomGap_eq_zero h (x := x - y) (by rw [map_sub, h1, sub_self])
    (by rw [map_sub, h2, sub_self])
  exact sub_eq_zero.mp this

theorem expectationGeomGap_det_ne (h : expectationGeomGap_Setup μ a b q) :
    PartA.complexDet (PartA.slopeNormal a) (PartA.slopeNormal b) ≠ 0 := by
  intro hD
  have hD' : (PartA.slopeNormal a).re * (PartA.slopeNormal b).im -
      (PartA.slopeNormal a).im * (PartA.slopeNormal b).re = 0 := hD
  set x : Plane := !₂[(PartA.slopeNormal a).im, -(PartA.slopeNormal a).re] with hx
  have h1 : a x = 0 := by
    rw [PartA.functional_apply_eq_slopeNormal a x]; simp [hx]; ring
  have h2 : b x = 0 := by
    rw [PartA.functional_apply_eq_slopeNormal b x]; simp [hx]; linarith
  have h0 := expectationGeomGap_eq_zero h h1 h2
  have e0 : (PartA.slopeNormal a).im = 0 := by
    have := congrArg (fun y : Plane => y 0) h0; simpa [hx] using this
  have e1 : (PartA.slopeNormal a).re = 0 := by
    have := congrArg (fun y : Plane => y 1) h0; simpa [hx] using this
  exact PartA.slopeNormal_ne_zero_of_supporting h.ha (Complex.ext e1 e0)

theorem expectationGeomGap_dual_points (h : expectationGeomGap_Setup μ a b q) :
    ∃ P1 P2 : Plane, a P1 = 1 ∧ b P1 = 0 ∧ a P2 = 0 ∧ b P2 = 1 := by
  have hD := expectationGeomGap_det_ne h
  have hD' : (PartA.slopeNormal a).re * (PartA.slopeNormal b).im -
      (PartA.slopeNormal a).im * (PartA.slopeNormal b).re ≠ 0 := hD
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = (PartA.slopeNormal a).re * (PartA.slopeNormal b).im -
      (PartA.slopeNormal a).im * (PartA.slopeNormal b).re := ⟨_, rfl⟩
  rw [← hDdef] at hD'
  refine ⟨!₂[(PartA.slopeNormal b).im / D, -(PartA.slopeNormal b).re / D],
    !₂[-(PartA.slopeNormal a).im / D, (PartA.slopeNormal a).re / D], ?_, ?_, ?_, ?_⟩
  · rw [PartA.functional_apply_eq_slopeNormal a]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp; linarith
  · rw [PartA.functional_apply_eq_slopeNormal b]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp; ring
  · rw [PartA.functional_apply_eq_slopeNormal a]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp; ring
  · rw [PartA.functional_apply_eq_slopeNormal b]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp; linarith

/-- The setting with the dual basis points `P1, P2` of `(a, b)`. -/
structure expectationGeomGap_Frame (μ : PlaneNorm) (a b : Plane →L[ℝ] ℝ) (q : Plane) where
  P1 : Plane
  P2 : Plane
  setup : expectationGeomGap_Setup μ a b q
  a1 : a P1 = 1
  b1 : b P1 = 0
  a2 : a P2 = 0
  b2 : b P2 = 1

theorem expectationGeomGap_exists_frame (h : expectationGeomGap_Setup μ a b q) :
    Nonempty (expectationGeomGap_Frame μ a b q) := by
  obtain ⟨P1, P2, h1, h2, h3, h4⟩ := expectationGeomGap_dual_points h
  exact ⟨⟨P1, P2, h, h1, h2, h3, h4⟩⟩

theorem expectationGeomGap_decomp_pt (F : expectationGeomGap_Frame μ a b q) (x : Plane) :
    x = a x • F.P1 + b x • F.P2 := by
  apply expectationGeomGap_eq_of_apply_eq F.setup
  · simp [F.a1, F.a2]
  · simp [F.b1, F.b2]

theorem expectationGeomGap_decomp_fun (F : expectationGeomGap_Frame μ a b q)
    (s : Plane →L[ℝ] ℝ) : s = (s F.P1) • a + (s F.P2) • b := by
  ext x
  conv_lhs => rw [expectationGeomGap_decomp_pt F x]
  simp only [map_add, map_smul, smul_eq_mul, add_apply,
    smul_apply]
  ring

theorem expectationGeomGap_isSupporting_comb (h : expectationGeomGap_Setup μ a b q)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : α + β = 1) :
    IsSupporting μ (α • a + β • b) := by
  refine ⟨q, h.hq, ?_, fun x hx => ?_⟩
  · simp [h.haq, h.hbq, hs]
  · have h1 : |a x| ≤ 1 := (h.hmax x ▸ le_max_left _ _ : |a x| ≤ μ.1 x).trans hx
    have h2 : |b x| ≤ 1 := (h.hmax x ▸ le_max_right _ _ : |b x| ≤ μ.1 x).trans hx
    have e1 : a x ≤ 1 := (le_abs_self _).trans h1
    have e2 : b x ≤ 1 := (le_abs_self _).trans h2
    simp only [add_apply, smul_apply, smul_eq_mul]
    nlinarith

theorem expectationGeomGap_mem_supportSet_iff (F : expectationGeomGap_Frame μ a b q)
    (s : Plane →L[ℝ] ℝ) :
    s ∈ supportSet μ q ↔ ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β = 1 ∧ s = α • a + β • b := by
  constructor
  · rintro ⟨hs, hsq⟩
    have hle := expectationGeom_le_of_supporting hs
    have hdec := expectationGeomGap_decomp_fun F s
    have hq' : s q = s F.P1 + s F.P2 := by
      have := congrArg (fun r : Plane →L[ℝ] ℝ => r q) hdec
      simpa [F.setup.haq, F.setup.hbq] using this
    have t1 := hle (F.P1 - F.P2)
    have t2 := hle (F.P2 - F.P1)
    rw [F.setup.hmax] at t1 t2
    simp only [map_sub, F.a1, F.b1, F.a2, F.b2] at t1 t2
    have u1 : max |(1 : ℝ) - 0| |0 - 1| = 1 := by norm_num
    have u2 : max |(0 : ℝ) - 1| |1 - 0| = 1 := by norm_num
    rw [u1] at t1; rw [u2] at t2
    refine ⟨s F.P1, s F.P2, ?_, ?_, by linarith, hdec⟩ <;> linarith
  · rintro ⟨α, β, hα, hβ, hs, rfl⟩
    refine ⟨expectationGeomGap_isSupporting_comb F.setup hα hβ hs, ?_⟩
    simp [F.setup.haq, F.setup.hbq, hs]

theorem expectationGeomGap_a_mem (F : expectationGeomGap_Frame μ a b q) : a ∈ supportSet μ q :=
  ⟨F.setup.ha, F.setup.haq⟩

theorem expectationGeomGap_b_mem (F : expectationGeomGap_Frame μ a b q) : b ∈ supportSet μ q :=
  ⟨F.setup.hb, F.setup.hbq⟩

theorem expectationGeomGap_a_extreme (F : expectationGeomGap_Frame μ a b q) :
    a ∈ (supportSet μ q).extremePoints ℝ := by
  rw [mem_extremePoints]
  refine ⟨expectationGeomGap_a_mem F, fun x1 hx1 x2 hx2 hseg => ?_⟩
  obtain ⟨l, m, hl, hm, hlm, hcomb⟩ := hseg
  obtain ⟨α1, β1, hα1, hβ1, hs1, rfl⟩ := (expectationGeomGap_mem_supportSet_iff F _).mp hx1
  obtain ⟨α2, β2, hα2, hβ2, hs2, rfl⟩ := (expectationGeomGap_mem_supportSet_iff F _).mp hx2
  have h := congrArg (fun r : Plane →L[ℝ] ℝ => r F.P2) hcomb
  simp only [add_apply, smul_apply, F.a2, F.b2, smul_eq_mul] at h
  have e1 : β1 = 0 := by nlinarith [mul_nonneg hl.le hβ1, mul_nonneg hm.le hβ2, mul_pos hl hm]
  have e2 : β2 = 0 := by nlinarith [mul_nonneg hl.le hβ1, mul_nonneg hm.le hβ2, mul_pos hl hm]
  have f1 : α1 = 1 := by linarith
  have f2 : α2 = 1 := by linarith
  subst e1 e2 f1 f2
  simp

theorem expectationGeomGap_b_extreme (F : expectationGeomGap_Frame μ a b q) :
    b ∈ (supportSet μ q).extremePoints ℝ := by
  rw [mem_extremePoints]
  refine ⟨expectationGeomGap_b_mem F, fun x1 hx1 x2 hx2 hseg => ?_⟩
  obtain ⟨l, m, hl, hm, hlm, hcomb⟩ := hseg
  obtain ⟨α1, β1, hα1, hβ1, hs1, rfl⟩ := (expectationGeomGap_mem_supportSet_iff F _).mp hx1
  obtain ⟨α2, β2, hα2, hβ2, hs2, rfl⟩ := (expectationGeomGap_mem_supportSet_iff F _).mp hx2
  have h := congrArg (fun r : Plane →L[ℝ] ℝ => r F.P1) hcomb
  simp only [add_apply, smul_apply, F.a1, F.b1, smul_eq_mul] at h
  have e1 : α1 = 0 := by nlinarith [mul_nonneg hl.le hα1, mul_nonneg hm.le hα2, mul_pos hl hm]
  have e2 : α2 = 0 := by nlinarith [mul_nonneg hl.le hα1, mul_nonneg hm.le hα2, mul_pos hl hm]
  have f1 : β1 = 1 := by linarith
  have f2 : β2 = 1 := by linarith
  subst e1 e2 f1 f2
  simp

theorem expectationGeomGap_interior_iff (F : expectationGeomGap_Frame μ a b q)
    (s : Plane →L[ℝ] ℝ) :
    s ∈ supportInterior μ q ↔
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α + β = 1 ∧ s = α • a + β • b := by
  constructor
  · rintro ⟨hs, hne⟩
    obtain ⟨α, β, hα, hβ, hsum, rfl⟩ := (expectationGeomGap_mem_supportSet_iff F _).mp hs
    refine ⟨α, β, hα.lt_of_ne ?_, hβ.lt_of_ne ?_, hsum, rfl⟩
    · intro h0
      apply hne
      have : β = 1 := by linarith
      subst this; rw [← h0]; simpa using expectationGeomGap_b_extreme F
    · intro h0
      apply hne
      have : α = 1 := by linarith
      subst this; rw [← h0]; simpa using expectationGeomGap_a_extreme F
  · rintro ⟨α, β, hα, hβ, hsum, rfl⟩
    refine ⟨(expectationGeomGap_mem_supportSet_iff F _).mpr ⟨α, β, hα.le, hβ.le, hsum, rfl⟩, ?_⟩
    intro hext
    have := (mem_extremePoints.mp hext).2 a (expectationGeomGap_a_mem F) b
      (expectationGeomGap_b_mem F) ⟨α, β, hα, hβ, hsum, rfl⟩
    exact F.setup.hab (this.1.trans this.2.symm)

theorem expectationGeomGap_eq_or_of_not_interior (F : expectationGeomGap_Frame μ a b q)
    {s : Plane →L[ℝ] ℝ} (hs : s ∈ supportSet μ q) (hni : s ∉ supportInterior μ q) :
    s = a ∨ s = b := by
  obtain ⟨α, β, hα, hβ, hsum, rfl⟩ := (expectationGeomGap_mem_supportSet_iff F _).mp hs
  rcases hα.eq_or_lt with h0 | h0
  · right
    have : β = 1 := by linarith
    subst this; rw [← h0]; simp
  · rcases hβ.eq_or_lt with h1 | h1
    · left
      have : α = 1 := by linarith
      subst this; rw [← h1]; simp
    · exact absurd ((expectationGeomGap_interior_iff F _).mpr ⟨α, β, h0, h1, hsum, rfl⟩) hni

theorem expectationGeomGap_isSupporting_neg {r : Plane →L[ℝ] ℝ} (hr : IsSupporting μ r) :
    IsSupporting μ (-r) := by
  obtain ⟨p, hp, hrp, hle⟩ := hr
  refine ⟨-p, by rw [map_neg_eq_map]; exact hp, by simpa using hrp, fun x hx => ?_⟩
  have := hle (-x) (by rw [map_neg_eq_map]; exact hx)
  simpa using this

theorem expectationGeomGap_normal_re (α β : ℝ) :
    (PartA.slopeNormal (α • a + β • b)).re =
      α * (PartA.slopeNormal a).re + β * (PartA.slopeNormal b).re := by
  simp [PartA.slopeNormal]

theorem expectationGeomGap_normal_im (α β : ℝ) :
    (PartA.slopeNormal (α • a + β • b)).im =
      α * (PartA.slopeNormal a).im + β * (PartA.slopeNormal b).im := by
  simp [PartA.slopeNormal]

theorem expectationGeomGap_det_a_comb (α β : ℝ) :
    PartA.complexDet (PartA.slopeNormal a) (PartA.slopeNormal (α • a + β • b)) =
      β * PartA.complexDet (PartA.slopeNormal a) (PartA.slopeNormal b) := by
  simp only [PartA.complexDet, expectationGeomGap_normal_re, expectationGeomGap_normal_im]
  ring

theorem expectationGeomGap_det_comb_b (α β : ℝ) :
    PartA.complexDet (PartA.slopeNormal (α • a + β • b)) (PartA.slopeNormal b) =
      α * PartA.complexDet (PartA.slopeNormal a) (PartA.slopeNormal b) := by
  simp only [PartA.complexDet, expectationGeomGap_normal_re, expectationGeomGap_normal_im]
  ring

theorem expectationGeomGap_det_pos (F : expectationGeomGap_Frame μ a b q)
    {r : Plane →L[ℝ] ℝ} (hr : r ∈ supportInterior μ q) (hccw : SlopeCCW a r b) :
    0 < PartA.complexDet (PartA.slopeNormal a) (PartA.slopeNormal b) := by
  obtain ⟨α, β, hα, hβ, hsum, rfl⟩ := (expectationGeomGap_interior_iff F r).mp hr
  have ho : ArgCCW (PartA.slopeNormal a) (PartA.slopeNormal (α • a + β • b))
      (PartA.slopeNormal b) := hccw
  have h1 := expectationGeomGap_det_a_comb (a := a) (b := b) α β
  have h2 := expectationGeomGap_det_comb_b (a := a) (b := b) α β
  have h3 := PartA.complexDet_swap (PartA.slopeNormal a) (PartA.slopeNormal b)
  rcases PartA.argCCW_two_pos_dets_of_ne_zero ho with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩
  · rw [h1] at x
    by_contra hD; push Not at hD; nlinarith
  · rw [h2] at x
    by_contra hD; push Not at hD; nlinarith
  · rw [h1] at y
    by_contra hD; push Not at hD; nlinarith

theorem expectationGeomGap_slopeCCW_interior (F : expectationGeomGap_Frame μ a b q)
    (hD : 0 < PartA.complexDet (PartA.slopeNormal a) (PartA.slopeNormal b))
    {s : Plane →L[ℝ] ℝ} (hs : s ∈ supportInterior μ q) : SlopeCCW a s b := by
  obtain ⟨α, β, hα, hβ, hsum, rfl⟩ := (expectationGeomGap_interior_iff F s).mp hs
  have hsS := ((expectationGeomGap_mem_supportSet_iff F _).mpr ⟨α, β, hα.le, hβ.le, hsum, rfl⟩).1
  refine PartA.slopeCCW_of_two_nonneg_normal_dets F.setup.ha hsS F.setup.hb ?_ ?_ F.setup.hab ?_ ?_
  · intro h
    have := congrArg (fun r : Plane →L[ℝ] ℝ => r F.P2) h
    simp [F.a2, F.b2] at this
    linarith
  · intro h
    have := congrArg (fun r : Plane →L[ℝ] ℝ => r F.P1) h
    simp [F.a1, F.b1] at this
    linarith
  · rw [expectationGeomGap_det_a_comb]; positivity
  · rw [expectationGeomGap_det_comb_b]; positivity

theorem expectationGeomGap_slopeCCW_neg (F : expectationGeomGap_Frame μ a b q)
    (hD : 0 < PartA.complexDet (PartA.slopeNormal a) (PartA.slopeNormal b)) :
    SlopeCCW b (-a) a := by
  refine PartA.slopeCCW_of_two_nonneg_normal_dets F.setup.hb
    (expectationGeomGap_isSupporting_neg F.setup.ha) F.setup.ha ?_ ?_ F.setup.hab.symm ?_ ?_
  · intro h
    have := congrArg (fun r : Plane →L[ℝ] ℝ => r q) h
    simp [F.setup.hbq, F.setup.haq] at this
    linarith
  · intro h
    have := congrArg (fun r : Plane →L[ℝ] ℝ => r q) h
    simp [F.setup.haq] at this
    linarith
  · have h3 := PartA.complexDet_swap (PartA.slopeNormal a) (PartA.slopeNormal b)
    have : PartA.slopeNormal (-a) = -PartA.slopeNormal a := by
      apply Complex.ext <;> simp [PartA.slopeNormal]
    rw [this]
    simp only [PartA.complexDet, Complex.neg_re, Complex.neg_im] at h3 hD ⊢
    linarith
  · have : PartA.slopeNormal (-a) = -PartA.slopeNormal a := by
      apply Complex.ext <;> simp [PartA.slopeNormal]
    rw [this]
    simp only [PartA.complexDet, Complex.neg_re, Complex.neg_im]
    exact le_of_eq (by ring)

theorem expectationGeomGap_sparse (F : expectationGeomGap_Frame μ a b q)
    (P : MeasureTheory.Measure Config) (hsupp : slopeSet P ⊆ {r | IsSupporting μ r})
    (hgap : IsGap (slopeSet P) a b) (hempty : GapEmpty P a b)
    (hD : 0 < PartA.complexDet (PartA.slopeNormal a) (PartA.slopeNormal b)) :
    IsSparseCorner P μ q := by
  refine ⟨⟨F.setup.hq, a, expectationGeomGap_a_mem F, b, expectationGeomGap_b_mem F,
    F.setup.hab⟩, ?_, ?_⟩
  · refine Set.Finite.subset Set.finite_empty ?_
    rintro s ⟨hsD, hsI⟩
    exact hgap.2.2.2 s hsD (expectationGeomGap_slopeCCW_interior F hD hsI)
  · intro a' b' hg' harc
    have ha' : IsSupporting μ a' := hsupp hg'.1
    have hb' : IsSupporting μ b' := hsupp hg'.2.1
    obtain ⟨ha'S, hb'S⟩ := Barrier.mem_supportSet_endpoints_of_arc ha' hb' hg'.2.2.1
      (fun r hr hccw => (harc r hr hccw).2)
    have key : ∀ s, s ∈ slopeSet P → s ∈ supportSet μ q → s = a ∨ s = b := fun s hs hsS =>
      expectationGeomGap_eq_or_of_not_interior F hsS
        (fun hI => hgap.2.2.2 s hs (expectationGeomGap_slopeCCW_interior F hD hI))
    rcases key a' hg'.1 ha'S with h1 | h1 <;> rcases key b' hg'.2.1 hb'S with h2 | h2
    · exact absurd (h1.trans h2.symm) hg'.2.2.1
    · rw [h1, h2]; exact hempty
    · exfalso
      have := (harc (-a) (expectationGeomGap_isSupporting_neg F.setup.ha)
        (by rw [h1, h2]; exact expectationGeomGap_slopeCCW_neg F hD)).2
      simp at this
      linarith [F.setup.haq]
    · exact absurd (h1.trans h2.symm) hg'.2.2.1

theorem expectationGeomGap_real_aux (cp Y σ X : ℝ) (hσ : σ * σ = 1) (hσ' : |σ| = 1)
    (h : |X| + |Y| ≤ 1 - |cp|) : max |cp + Y| |σ + X| ≤ 1 + σ * X := by
  have hσX : -|X| ≤ σ * X := by
    have : |σ * X| = |X| := by rw [abs_mul, hσ', one_mul]
    have := neg_abs_le (σ * X)
    linarith
  have hX1 : |X| ≤ 1 := by linarith [abs_nonneg cp, abs_nonneg Y]
  refine max_le ?_ ?_
  · have := abs_add_le cp Y
    linarith
  · have e : σ + X = σ * (1 + σ * X) := by linear_combination -X * hσ
    have hnn : 0 ≤ 1 + σ * X := by linarith
    rw [e, abs_mul, hσ', one_mul, abs_of_nonneg hnn]

theorem expectationGeomGap_singleton_of_lt {c d : Plane →L[ℝ] ℝ}
    (hmax : ∀ x, μ.1 x = max |c x| |d x|) {p : Plane} (hp : μ.1 p = 1) (hlt : |c p| < 1) :
    ∃ σ : ℝ, ∀ s ∈ supportSet μ p, s = σ • d := by
  have hdp : |d p| = 1 := by
    have h1 := hp
    rw [hmax p] at h1
    rcases le_total |c p| |d p| with h | h
    · rwa [max_eq_right h] at h1
    · rw [max_eq_left h] at h1; linarith
  refine ⟨d p, fun s hs => ?_⟩
  obtain ⟨hsup, hsp⟩ := hs
  have hσ : d p * d p = 1 := by
    have := abs_mul_abs_self (d p); rw [hdp] at this; linarith
  have hle := expectationGeom_le_of_supporting hsup
  have key : ∀ w : Plane, ∀ t : ℝ, |t * d w| + |t * c w| ≤ 1 - |c p| →
      t * s w ≤ t * (d p * d w) := by
    intro w t ht
    have h1 := hle (p + t • w)
    rw [hmax] at h1
    simp only [map_add, map_smul, smul_eq_mul, hsp] at h1
    have := expectationGeomGap_real_aux (c p) (t * c w) (d p) (t * d w) hσ hdp ht
    have h2 : max |c p + t * c w| |d p + t * d w| ≤ 1 + d p * (t * d w) := this
    linarith
  ext w
  simp only [smul_apply, smul_eq_mul]
  set ε : ℝ := (1 - |c p|) / (1 + |c w| + |d w|) with hε
  have hεpos : 0 < ε := by
    apply div_pos (by linarith) (by positivity)
  have hbound : |ε * d w| + |ε * c w| ≤ 1 - |c p| := by
    rw [abs_mul, abs_mul, abs_of_pos hεpos]
    have : ε * (1 + |c w| + |d w|) = 1 - |c p| := by
      rw [hε]; field_simp
    nlinarith [abs_nonneg (c w), abs_nonneg (d w)]
  have k1 := key w ε hbound
  have k2 := key w (-ε) (by simpa [abs_neg, add_comm] using hbound)
  have : s w = d p * d w := by
    have a1 : s w ≤ d p * d w := le_of_mul_le_mul_left k1 hεpos
    have a2 : d p * d w ≤ s w := by
      have : -ε * s w ≤ -ε * (d p * d w) := k2
      nlinarith
    exact le_antisymm a1 a2
  exact this

theorem expectationGeomGap_corner_abs (h : expectationGeomGap_Setup μ a b q) {p : Plane}
    (hp : IsCorner μ p) : |a p| = 1 ∧ |b p| = 1 := by
  have h1 := hp.1
  rw [h.hmax p] at h1
  have la : |a p| ≤ 1 := h1 ▸ le_max_left _ _
  have lb : |b p| ≤ 1 := h1 ▸ le_max_right _ _
  obtain ⟨x, hx, y, hy, hxy⟩ := hp.2
  refine ⟨le_antisymm la (not_lt.mp fun hlt => ?_), le_antisymm lb (not_lt.mp fun hlt => ?_)⟩
  · obtain ⟨σ, hσ⟩ := expectationGeomGap_singleton_of_lt h.hmax hp.1 hlt
    exact hxy ((hσ x hx).trans (hσ y hy).symm)
  · obtain ⟨σ, hσ⟩ := expectationGeomGap_singleton_of_lt (c := b) (d := a)
      (fun x => by rw [h.hmax, max_comm]) hp.1 hlt
    exact hxy ((hσ x hx).trans (hσ y hy).symm)

theorem expectationGeomGap_rot_rot (x : Plane) : planeRot (planeRot x) = -x := by
  ext i; fin_cases i <;> simp [planeRot]

theorem expectationGeomGap_rot_neg (x : Plane) : planeRot (-x) = -planeRot x := by
  ext i; fin_cases i <;> simp [planeRot]

theorem expectationGeomGap_rot_ne_self {x : Plane} (hx : x ≠ 0) : planeRot x ≠ x := by
  intro h
  apply hx
  have h0 := congrArg (fun y : Plane => y 0) h
  have h1 := congrArg (fun y : Plane => y 1) h
  simp [planeRot] at h0 h1
  ext i; fin_cases i <;> simp <;> linarith

theorem expectationGeomGap_rot_ne_neg {x : Plane} (hx : x ≠ 0) : planeRot x ≠ -x := by
  intro h
  apply hx
  have h2 := congrArg planeRot h
  rw [expectationGeomGap_rot_rot, expectationGeomGap_rot_neg, h] at h2
  have : -x = x := by simpa using h2
  have h0 := congrArg (fun y : Plane => y 0) this
  have h1 := congrArg (fun y : Plane => y 1) this
  simp at h0 h1
  ext i; fin_cases i <;> simp <;> linarith

theorem expectationGeomGap_sign_aux {x0 y0 x1 y1 : ℝ} (hx0 : |x0| = 1) (hy0 : |y0| = 1)
    (hx1 : |x1| = 1) (hy1 : |y1| = 1) (n1 : ¬ (x1 = x0 ∧ y1 = y0))
    (n2 : ¬ (x1 = -x0 ∧ y1 = -y0)) :
    (x0 = 1 ∧ y0 = 1) ∨ (x1 = 1 ∧ y1 = 1) ∨ (-x0 = 1 ∧ -y0 = 1) ∨ (-x1 = 1 ∧ -y1 = 1) := by
  rcases (abs_eq (zero_le_one' ℝ)).mp hx0 with h1 | h1 <;>
  rcases (abs_eq (zero_le_one' ℝ)).mp hy0 with h2 | h2 <;>
  rcases (abs_eq (zero_le_one' ℝ)).mp hx1 with h3 | h3 <;>
  rcases (abs_eq (zero_le_one' ℝ)).mp hy1 with h4 | h4 <;>
  simp only [h1, h2, h3, h4] at n1 n2 ⊢ <;> (try norm_num at n1) <;> (try norm_num at n2) <;>
    (try norm_num)

theorem expectationGeomGap_active_q (P : MeasureTheory.Measure Config)
    (h : expectationGeomGap_Setup μ a b q)
    (hrotActive : ∀ {p : Plane}, IsActiveCorner P μ p → IsActiveCorner P μ (planeRot p))
    {p : Plane} (hact : IsActiveCorner P μ p) : IsActiveCorner P μ q := by
  have act1 := hrotActive hact
  have act2 := hrotActive act1
  have act3 := hrotActive act2
  have hp0 : p ≠ 0 := by
    intro h0; have := hact.1.1; rw [h0, map_zero] at this; exact zero_ne_one this
  obtain ⟨A0, B0⟩ := expectationGeomGap_corner_abs h hact.1
  obtain ⟨A1, B1⟩ := expectationGeomGap_corner_abs h act1.1
  have n1 : ¬ (a (planeRot p) = a p ∧ b (planeRot p) = b p) := fun ⟨e1, e2⟩ =>
    expectationGeomGap_rot_ne_self hp0 (expectationGeomGap_eq_of_apply_eq h e1 e2)
  have n2 : ¬ (a (planeRot p) = -a p ∧ b (planeRot p) = -b p) := fun ⟨e1, e2⟩ =>
    expectationGeomGap_rot_ne_neg hp0 (expectationGeomGap_eq_of_apply_eq h
      (by rw [e1]; simp) (by rw [e2]; simp))
  have hRRp : planeRot (planeRot p) = -p := expectationGeomGap_rot_rot p
  have hRRRp : planeRot (planeRot (planeRot p)) = -planeRot p := by
    rw [hRRp, expectationGeomGap_rot_neg]
  have hcases : q = p ∨ q = planeRot p ∨ q = planeRot (planeRot p) ∨
      q = planeRot (planeRot (planeRot p)) := by
    rw [hRRRp, hRRp]
    have ha1 := h.haq
    have hb1 := h.hbq
    rcases expectationGeomGap_sign_aux A0 B0 A1 B1 n1 n2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · left; exact expectationGeomGap_eq_of_apply_eq h (by rw [ha1, e1]) (by rw [hb1, e2])
    · right; left; exact expectationGeomGap_eq_of_apply_eq h (by rw [ha1, e1]) (by rw [hb1, e2])
    · right; right; left
      exact expectationGeomGap_eq_of_apply_eq h (by rw [ha1]; simpa using e1.symm)
        (by rw [hb1]; simpa using e2.symm)
    · right; right; right
      exact expectationGeomGap_eq_of_apply_eq h (by rw [ha1]; simpa using e1.symm)
        (by rw [hb1]; simpa using e2.symm)
  rcases hcases with rfl | rfl | rfl | rfl
  · exact hact
  · exact act1
  · exact act2
  · exact act3

theorem expectationGeomGap_unit_mem {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ} {q : Plane}
    (hq : μ.1 q = 1) (hrq : r q = 1) :
    ‖q‖⁻¹ • q ∈ contactArc μ r := by
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, map_zero] at hq; exact zero_ne_one hq
  have hpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  refine ⟨?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  · rw [map_smul_eq_mul, map_smul, hq, hrq, norm_inv, norm_norm]; simp

/-- No antipodal contact pair across an empty gap (with the hypothesis `hsupp` that the slope set
consists of supporting functionals, which the exact brief statement omits). -/
theorem expectationGeomGap_not_antipodal (P : MeasureTheory.Measure Config) (μ : PlaneNorm)
    (hrotActive : ∀ {p : Plane}, IsActiveCorner P μ p → IsActiveCorner P μ (planeRot p))
    (hpar : ∀ {a r : Plane →L[ℝ] ℝ}, IsSupporting μ a → IsSupporting μ r → a ≠ r →
      (contactArc μ a ∩ contactArc μ r).Nonempty → ∀ {u v : Plane}, u ∈ contactArc μ a →
      v ∈ contactArc μ r → v = -u → ∀ x : Plane, μ.1 x = max |a x| |r x|)
    (hsupp : slopeSet P ⊆ {r | IsSupporting μ r})
    {p : Plane} (hact : IsActiveCorner P μ p)
    {a b : Plane →L[ℝ] ℝ} (ha : IsSupporting μ a) (hb : IsSupporting μ b)
    (hgap : IsGap (slopeSet P) a b) (hempty : GapEmpty P a b)
    {q : Plane} (hq : μ.1 q = 1)
    (hJ : ∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW a r b → r ∈ supportInterior μ q) :
    ∀ u ∈ contactArc μ a, ∀ v ∈ contactArc μ b, v ≠ -u := by
  intro u hu v hv hvu
  have hab : a ≠ b := hgap.2.2.1
  obtain ⟨haS, hbS⟩ := Barrier.mem_supportSet_endpoints_of_arc ha hb hab
    (fun r hr hc => (hJ r hr hc).1.2)
  have hmax := hpar ha hb hab
    ⟨_, expectationGeomGap_unit_mem hq haS.2, expectationGeomGap_unit_mem hq hbS.2⟩ hu hv hvu
  have S : expectationGeomGap_Setup μ a b q := ⟨ha, hb, hab, hmax, hq, haS.2, hbS.2⟩
  obtain ⟨F⟩ := expectationGeomGap_exists_frame S
  let aa : {r : Plane →L[ℝ] ℝ | IsSupporting μ r} := ⟨a, ha⟩
  let bb : {r : Plane →L[ℝ] ℝ | IsSupporting μ r} := ⟨b, hb⟩
  have hccw := Barrier.slopeCCW_supportArc μ aa bb (fun he => hab (congrArg Subtype.val he))
    (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hD := expectationGeomGap_det_pos F (hJ _ (Barrier.supportArc μ aa bb (1 / 2)).2 hccw) hccw
  have hsparse := expectationGeomGap_sparse F P hsupp hgap hempty hD
  exact (expectationGeomGap_active_q P S hrotActive hact).2 hsparse

end AhlbergHoffman.A2.PartC
