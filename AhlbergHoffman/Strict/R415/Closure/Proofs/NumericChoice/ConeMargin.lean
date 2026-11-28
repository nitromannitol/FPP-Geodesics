/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericChoice.ChosenFrame
import Mathlib.Tactic

/-! # The cone margins exist

A point with `μ x = h x` is `α a + β b` with `α, β ≥ 0` (`face_cone`: `x/μ(x)` lies on the contact
segment). For the chosen frame, the four tilted coordinates of `φ(a)`, `φ(b)` are at least `t/2` and
`‖φ(a)‖, ‖φ(b)‖ ≤ 2` (`ChosenFrame.lean`), so on the face cone every tilted coordinate is at least
`(t/4)‖φ x‖` and `h x ≥ ‖φ x‖/2` (`face_cone_margins`). The points of the closed annulus that violate
the margins `t/8` and `1/4` form a compact set missing the face cone, on which the continuous
function `μ − h` is positive; its minimum is the first margin (`cone_margin_of`).
-/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.NumericChoice

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Closure
  AhlbergHoffman.Strict.R415.Recipes.Extraction

variable {μ : PlaneNorm}

theorem continuous_mu (μ : PlaneNorm) : Continuous μ.1 := by
  have hb : ∀ x : Plane, μ.1 x ≤ (2 * muMax μ) * ‖x‖ := fun x => by
    have h := AllPairs.seminorm_le_muMax μ x
    have h0 : |x 0| ≤ ‖x‖ := by
      have := PiLp.norm_apply_le x 0
      rwa [Real.norm_eq_abs] at this
    have h1 : |x 1| ≤ ‖x‖ := by
      have := PiLp.norm_apply_le x 1
      rwa [Real.norm_eq_abs] at this
    have hl : planeL1 x ≤ 2 * ‖x‖ := by unfold planeL1; linarith
    nlinarith [AllPairs.muMax_nonneg μ]
  have hK : 0 ≤ 2 * muMax μ := by linarith [AllPairs.muMax_nonneg μ]
  refine LipschitzWith.continuous (K := ⟨2 * muMax μ, hK⟩) ?_
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, dist_eq_norm]
  exact (abs_sub_map_le_sub μ.1 x y).trans (hb _)

theorem face_cone (f : FlatFace μ) {x : Plane} (hx : μ.1 x = f.h x) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ x = α • f.a + β • f.b := by
  by_cases h0 : μ.1 x = 0
  · have hx0 : x = 0 := μ.2 x h0
    exact ⟨0, 0, le_rfl, le_rfl, by simp [hx0]⟩
  · have hpos : 0 < μ.1 x := lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm h0)
    have hy : (μ.1 x)⁻¹ • x ∈ {y : Plane | μ.1 y ≤ 1 ∧ f.h y = 1} := by
      constructor
      · rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
      · rw [map_smul, smul_eq_mul, ← hx, inv_mul_cancel₀ hpos.ne']
    rw [f.contact_eq] at hy
    obtain ⟨α, β, hα, hβ, -, hy⟩ := hy
    refine ⟨μ.1 x * α, μ.1 x * β, by positivity, by positivity, ?_⟩
    rw [mul_smul, mul_smul, ← smul_add, hy, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

variable {f : FlatFace μ}

/-- The two tilted forms of the oriented coordinates. -/
theorem eCoord_frame_forms {g : RoadGeometry f} {s t : ℝ} (hgs : (g.s : ℝ) = s) (hs0 : 0 ≤ s)
    (hs : s ≤ 1 / 10) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 100) (o i : Fin 2) (x : Plane) :
    eCoord (tiltedMatrix s t) i (orientedFrame g o x) =
        (t * g.frame x 0 + (1 - (s + t) * s) * g.frame x 1) / ((1 - s ^ 2) * (1 - (s + t) ^ 2)) ∨
      eCoord (tiltedMatrix s t) i (orientedFrame g o x) =
        ((1 - (s + t) * s) * g.frame x 0 + t * g.frame x 1) / ((1 - s ^ 2) * (1 - (s + t) ^ 2)) := by
  have hs2 : (1 - s ^ 2) ≠ 0 := by nlinarith
  have hu2 : (1 - (s + t) ^ 2) ≠ 0 := by nlinarith
  obtain ⟨e0, e1⟩ := eCoord_tilted hs0 hs ht0 ht (orientedFrame g o x)
  have A0 : abFrame g x 0 = (g.frame x 0 - s * g.frame x 1) / (1 - s ^ 2) := by
    rw [abFrame_zero, hgs]
  have A1 : abFrame g x 1 = (g.frame x 1 - s * g.frame x 0) / (1 - s ^ 2) := by
    rw [abFrame_one, hgs]
  have hW : (orientedFrame g o x 0 = abFrame g x 0 ∧ orientedFrame g o x 1 = abFrame g x 1) ∨
      (orientedFrame g o x 0 = abFrame g x 1 ∧ orientedFrame g o x 1 = abFrame g x 0) := by
    have p0 := orientedFrame_zero g o x
    have p1 := orientedFrame_one g o x
    have ho : o = 0 ∨ o = 1 := by fin_cases o <;> simp
    rcases ho with rfl | rfl
    · exact Or.inl ⟨p0, by rw [p1]; rfl⟩
    · exact Or.inr ⟨p0, by rw [p1]; rfl⟩
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hW with ⟨w0, w1⟩ | ⟨w0, w1⟩ <;> rcases hi with rfl | rfl
  · right
    rw [e0, w0, w1, A0, A1]
    field_simp
    ring
  · left
    rw [e1, w0, w1, A0, A1]
    field_simp
    ring
  · left
    rw [e0, w0, w1, A0, A1]
    field_simp
    ring
  · right
    rw [e1, w0, w1, A0, A1]
    field_simp
    ring

theorem norm_oriented_endpoint_le {g : RoadGeometry f} {s : ℝ} (hgs : (g.s : ℝ) = s)
    (hs0 : 0 ≤ s) (hs : s ≤ 1 / 10) {δ : ℝ} (hδ : δ ≤ 1 / 100) (o : Fin 2) (x : Plane)
    (hY : (|g.frame x 0 - 1| ≤ δ ∧ |g.frame x 1| ≤ δ) ∨
      (|g.frame x 1 - 1| ≤ δ ∧ |g.frame x 0| ≤ δ)) :
    ‖orientedFrame g o x‖ ≤ 2 := by
  refine (norm_orientedFrame_le g o x).trans ?_
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  have A0 : abFrame g x 0 = (g.frame x 0 - s * g.frame x 1) / (1 - s ^ 2) := by
    rw [abFrame_zero, hgs]
  have A1 : abFrame g x 1 = (g.frame x 1 - s * g.frame x 0) / (1 - s ^ 2) := by
    rw [abFrame_one, hgs]
  rcases hY with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have := coord_upper hs0 hs hδ h0 h1
    fin_cases i
    · rw [Fin.zero_eta, A0]; exact this.1
    · rw [Fin.mk_one, A1]; exact this.2
  · have := coord_upper hs0 hs hδ h0 h1
    fin_cases i
    · rw [Fin.zero_eta, A0]; exact this.2
    · rw [Fin.mk_one, A1]; exact this.1

/-- **Margins on the face cone.** -/
theorem face_cone_margins {g : RoadGeometry f} {s : ℚ} {π t : ℝ}
    (hpred : sourceFramePredicate f s π g) (hs : 0 < s) (hs10 : (s : ℝ) < 1 / 10) (ht : 0 < t)
    (ht1 : t ≤ 1 / 100) (hπt : 2 * (1 + sourceFrameBudget f) * π ≤ t / 500) (o : Fin 2)
    {x : Plane} (hx : μ.1 x = f.h x) :
    (∀ i, t / 4 * ‖orientedFrame g o x‖ ≤ eCoord (tiltedMatrix (s : ℝ) t) i (orientedFrame g o x)) ∧
      ‖orientedFrame g o x‖ / 2 ≤ f.h x := by
  obtain ⟨da0, da1, db0, db1⟩ := endpoint_dev hpred hs10
  have hgs : (g.s : ℝ) = s := by rw [hpred.1]
  have hs0 : (0 : ℝ) ≤ s := by exact_mod_cast hs.le
  have hs' : (s : ℝ) ≤ 1 / 10 := hs10.le
  set δ := 2 * (1 + sourceFrameBudget f) * π with hδdef
  have hδ1 : δ ≤ 1 / 100 := by linarith
  -- the endpoint coordinates
  have hcoord : ∀ y : Plane, ((|g.frame y 0 - 1| ≤ δ ∧ |g.frame y 1| ≤ δ) ∨
      (|g.frame y 1 - 1| ≤ δ ∧ |g.frame y 0| ≤ δ)) →
      ∀ i, t / 2 ≤ eCoord (tiltedMatrix (s : ℝ) t) i (orientedFrame g o y) := by
    intro y hy i
    rcases eCoord_frame_forms hgs hs0 hs' ht.le ht1 o i y with he | he <;> rw [he]
    · rcases hy with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact (coord_lower hs0 hs' ht ht1 hπt h0 h1).1
      · have := (coord_lower hs0 hs' ht ht1 hπt h0 h1).2
        rwa [show (1 - ((s : ℝ) + t) * s) * g.frame y 1 + t * g.frame y 0 =
          t * g.frame y 0 + (1 - ((s : ℝ) + t) * s) * g.frame y 1 by ring] at this
    · rcases hy with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact (coord_lower hs0 hs' ht ht1 hπt h0 h1).2
      · have := (coord_lower hs0 hs' ht ht1 hπt h0 h1).1
        rwa [show t * g.frame y 1 + (1 - ((s : ℝ) + t) * s) * g.frame y 0 =
          (1 - ((s : ℝ) + t) * s) * g.frame y 0 + t * g.frame y 1 by ring] at this
  have hA : ∀ i, t / 2 ≤ eCoord (tiltedMatrix (s : ℝ) t) i (orientedFrame g o f.a) :=
    hcoord f.a (Or.inl ⟨da0, da1⟩)
  have hB : ∀ i, t / 2 ≤ eCoord (tiltedMatrix (s : ℝ) t) i (orientedFrame g o f.b) :=
    hcoord f.b (Or.inr ⟨db1, db0⟩)
  have hNa := norm_oriented_endpoint_le hgs hs0 hs' hδ1 o f.a (Or.inl ⟨da0, da1⟩)
  have hNb := norm_oriented_endpoint_le hgs hs0 hs' hδ1 o f.b (Or.inr ⟨db1, db0⟩)
  obtain ⟨α, β, hα, hβ, rfl⟩ := face_cone f hx
  obtain ⟨hha, hhb⟩ := Roads.face_form_endpoints f
  have hφ : orientedFrame g o (α • f.a + β • f.b) =
      α • orientedFrame g o f.a + β • orientedFrame g o f.b := by
    rw [map_add, map_smul, map_smul]
  have hnorm : ‖orientedFrame g o (α • f.a + β • f.b)‖ ≤ 2 * (α + β) := by
    rw [hφ]
    calc ‖α • orientedFrame g o f.a + β • orientedFrame g o f.b‖
        ≤ ‖α • orientedFrame g o f.a‖ + ‖β • orientedFrame g o f.b‖ := norm_add_le _ _
      _ = α * ‖orientedFrame g o f.a‖ + β * ‖orientedFrame g o f.b‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
      _ ≤ α * 2 + β * 2 := add_le_add (mul_le_mul_of_nonneg_left hNa hα)
          (mul_le_mul_of_nonneg_left hNb hβ)
      _ = 2 * (α + β) := by ring
  have hh : f.h (α • f.a + β • f.b) = α + β := by
    rw [map_add, map_smul, map_smul, hha, hhb, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  refine ⟨fun i => ?_, by rw [hh]; linarith⟩
  rw [hφ, eCoord_comb]
  have h1 := mul_le_mul_of_nonneg_left (hA i) hα
  have h2 := mul_le_mul_of_nonneg_left (hB i) hβ
  have h3 : t / 4 * ‖α • orientedFrame g o f.a + β • orientedFrame g o f.b‖ ≤ t / 4 * (2 * (α + β)) :=
    mul_le_mul_of_nonneg_left (hφ ▸ hnorm) (by positivity)
  nlinarith

/-- **The cone margins exist.** -/
theorem cone_margin_of (g : RoadGeometry f) {s : ℚ} {π t K : ℝ}
    (hpred : sourceFramePredicate f s π g) (hs : 0 < s) (hs10 : (s : ℝ) < 1 / 10) (ht : 0 < t)
    (ht1 : t ≤ 1 / 100) (hπt : 2 * (1 + sourceFrameBudget f) * π ≤ t / 500) (hK : 0 < K)
    (o : Fin 2) :
    ∃ pair : ℝ × ℝ, sourceConeMarginPredicate f g (tiltedMatrix (s : ℝ) t) K o pair := by
  set φ := orientedFrame g o with hφdef
  set E := tiltedMatrix (s : ℝ) t with hEdef
  set r₁ := K / 2 / ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ with hr₁
  set r₂ := ‖(φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * (2 * K) with hr₂
  have ha0 : f.a ≠ 0 := by
    intro h
    have := f.norm_a
    rw [h, map_zero] at this
    exact zero_ne_one this
  have hφpos : 0 < ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ := by
    rcases (norm_nonneg (φ : Plane →L[ℝ] (Fin 2 → ℝ))).lt_or_eq with h | h
    · exact h
    · exfalso
      have h1 := (φ : Plane →L[ℝ] (Fin 2 → ℝ)).le_opNorm f.a
      rw [← h, zero_mul] at h1
      have h2 : φ f.a = 0 := norm_le_zero_iff.mp h1
      exact ha0 (φ.injective (h2.trans (map_zero φ).symm))
  have hr₁pos : 0 < r₁ := by positivity
  set m2 := t / 8 with hm2
  have hm2pos : 0 < m2 := by positivity
  have hcont : ∀ i : Fin 2, Continuous fun x : Plane => eCoord E i (φ x) := fun i =>
    (continuous_apply i).comp ((LinearMap.continuous_of_finiteDimensional
      (Matrix.mulVecLin E⁻¹)).comp φ.continuous)
  set Bad : Set Plane := {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂ ∧ ((eCoord E 0 (φ x) ≤ m2 * ‖φ x‖ ∨
    eCoord E 1 (φ x) ≤ m2 * ‖φ x‖) ∨ f.h x ≤ ‖φ x‖ / 4)} with hBad
  have hclosed : IsClosed Bad := by
    refine (isClosed_le continuous_const continuous_norm).inter
      ((isClosed_le continuous_norm continuous_const).inter
        (((isClosed_le (hcont 0) (continuous_const.mul (continuous_norm.comp φ.continuous))).union
          (isClosed_le (hcont 1) (continuous_const.mul (continuous_norm.comp φ.continuous)))).union
          (isClosed_le f.h.continuous ((continuous_norm.comp φ.continuous).div_const _))))
  have hcompact : IsCompact Bad :=
    (isCompact_closedBall (0 : Plane) r₂).of_isClosed_subset hclosed
      fun x hx => mem_closedBall_zero_iff.mpr hx.2.1
  have hpos : ∀ x ∈ Bad, 0 < μ.1 x - f.h x := by
    intro x hx
    by_contra hle
    have heq : μ.1 x = f.h x := le_antisymm (by linarith) (f.dominated x)
    have hx0 : x ≠ 0 := by
      intro h
      have := hx.1
      rw [h, norm_zero] at this
      linarith
    have hφx : 0 < ‖φ x‖ := norm_pos_iff.mpr fun h => hx0 (φ.injective (h.trans (map_zero φ).symm))
    obtain ⟨hc1, hc2⟩ := face_cone_margins hpred hs hs10 ht ht1 hπt o heq
    rcases hx.2.2 with (h0 | h1) | hh
    · have := hc1 0
      nlinarith
    · have := hc1 1
      nlinarith
    · linarith
  obtain ⟨m1, hm1pos, hm1⟩ : ∃ m1 : ℝ, 0 < m1 ∧ ∀ x ∈ Bad, m1 ≤ μ.1 x - f.h x := by
    rcases Set.eq_empty_or_nonempty Bad with hB | hB
    · exact ⟨1, one_pos, fun x hx => by rw [hB] at hx; exact absurd hx (Set.notMem_empty x)⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := hcompact.exists_isMinOn hB
        ((continuous_mu μ).sub f.h.continuous).continuousOn
      exact ⟨μ.1 x₀ - f.h x₀, hpos x₀ hx₀, fun x hx => hmin hx⟩
  refine ⟨(m1, m2), hm1pos, hm2pos, fun x h1 h2 h3 => ?_⟩
  have hnot : x ∉ Bad := fun hx => by
    have := hm1 x hx
    simp only at h3
    linarith
  simp only [hBad, Set.mem_ofPred_eq, not_and, not_or, not_le] at hnot
  obtain ⟨⟨he0, he1⟩, hh⟩ := hnot h1 h2
  refine ⟨fun a => ?_, hh.le⟩
  fin_cases a
  · exact he0.le
  · exact he1.le

/-- The frame precision is small against the tilt. -/
theorem precision_tilt {a t η fb : ℝ} (ht : 0 < t) (hfb : 0 ≤ fb) :
    2 * (1 + fb) * (min (min a t) (min η 1) / (10000 * (fb + 1) ^ 6)) ≤ t / 500 := by
  have hD : 0 < 10000 * (fb + 1) ^ 6 := by positivity
  have hπ : min (min a t) (min η 1) / (10000 * (fb + 1) ^ 6) ≤ t / (10000 * (fb + 1) ^ 6) :=
    div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hD.le
  have h1 : 1 ≤ (fb + 1) ^ 5 := one_le_pow₀ (by linarith)
  have h2 : 2 * (1 + fb) * (t / (10000 * (fb + 1) ^ 6)) = t / (5000 * (fb + 1) ^ 5) := by
    field_simp
    ring
  calc 2 * (1 + fb) * (min (min a t) (min η 1) / (10000 * (fb + 1) ^ 6))
      ≤ 2 * (1 + fb) * (t / (10000 * (fb + 1) ^ 6)) :=
        mul_le_mul_of_nonneg_left hπ (by positivity)
    _ = t / (5000 * (fb + 1) ^ 5) := h2
    _ ≤ t / 500 := div_le_div_of_nonneg_left ht.le (by norm_num) (by nlinarith)

end AhlbergHoffman.Strict.R415.Closure.Proofs.NumericChoice
