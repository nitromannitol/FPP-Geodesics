/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.MidpointAux.SharedFaceArcs
public import AhlbergHoffman.A2.Core.Strip
public import AhlbergHoffman.A2.Statements.LatticeSymmetry

/-! # Contact arcs span at most a quarter turn -/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartC

theorem expectationGeom_planeRot_zero (x : Plane) : planeRot x 0 = -x 1 := by
  simp [planeRot]

theorem expectationGeom_planeRot_one (x : Plane) : planeRot x 1 = x 0 := by
  simp [planeRot]

theorem expectationGeom_apply (r : Plane →L[ℝ] ℝ) (x : Plane) :
    r x = x 0 * r (EuclideanSpace.single 0 1) + x 1 * r (EuclideanSpace.single 1 1) := by
  have hx : x = x 0 • (EuclideanSpace.single 0 1 : Plane) +
      x 1 • (EuclideanSpace.single 1 1 : Plane) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hx]
  simp only [map_add, map_smul, smul_eq_mul]

theorem expectationGeom_norm_sq (x : Plane) (h : ‖x‖ = 1) : x 0 * x 0 + x 1 * x 1 = 1 := by
  have := EuclideanSpace.norm_sq_eq x
  rw [h] at this
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at this
  linarith only [this]

theorem expectationGeom_le_of_supporting {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) (x : Plane) : r x ≤ μ.1 x :=
  (Convex.le_iff_forall_le μ.2).mp hr.choose_spec.2.2 x

theorem expectationGeom_cone {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ} (hr : IsSupporting μ r)
    {u v w : Plane} (hu : μ.1 u = r u) (hv : μ.1 v = r v)
    (hD : 0 < u 0 * v 1 - u 1 * v 0)
    (h1 : 0 ≤ u 0 * w 1 - u 1 * w 0) (h2 : 0 ≤ w 0 * v 1 - w 1 * v 0) :
    μ.1 w = r w := by
  set D := u 0 * v 1 - u 1 * v 0 with hDdef
  have hw : D • w = (w 0 * v 1 - w 1 * v 0) • u + (u 0 * w 1 - u 1 * w 0) • v := by
    ext i; fin_cases i <;> simp [hDdef] <;> (try ring)
  have h3 : μ.1 (D • w) ≤ (w 0 * v 1 - w 1 * v 0) * r u + (u 0 * w 1 - u 1 * w 0) * r v := by
    rw [hw]
    calc μ.1 _ ≤ μ.1 ((w 0 * v 1 - w 1 * v 0) • u) + μ.1 ((u 0 * w 1 - u 1 * w 0) • v) :=
          map_add_le_add μ.1 _ _
      _ = _ := by
          rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg h1, abs_of_nonneg h2, hu, hv]
  have h4 : r (D • w) = (w 0 * v 1 - w 1 * v 0) * r u + (u 0 * w 1 - u 1 * w 0) * r v := by
    rw [hw]; simp only [map_add, map_smul, smul_eq_mul]
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hD] at h3
  rw [map_smul, smul_eq_mul] at h4
  have h5 : D * μ.1 w ≤ D * r w := by linarith
  exact le_antisymm (le_of_mul_le_mul_left h5 hD) (expectationGeom_le_of_supporting hr w)

theorem expectationGeom_inner_nonneg_aux {μ : PlaneNorm}
    (hrot : ∀ x : Plane, μ.1 (planeRot x) = μ.1 x) {r : Plane →L[ℝ] ℝ} (hr : IsSupporting μ r)
    {u v : Plane} (hu : u ∈ contactArc μ r) (hv : v ∈ contactArc μ r)
    (hD : 0 < u 0 * v 1 - u 1 * v 0) : 0 ≤ u 0 * v 0 + u 1 * v 1 := by
  by_contra hneg
  push Not at hneg
  set c := u 0 * v 0 + u 1 * v 1 with hc
  have hu1 := expectationGeom_norm_sq u hu.1
  have hv1 := expectationGeom_norm_sq v hv.1
  have hpos := supporting_value_pos_of_mem_contactArc hu
  set w2 : Plane := u - c • v with hw2
  have hw20 : w2 0 = u 0 - c * v 0 := by simp [hw2]
  have hw21 : w2 1 = u 1 - c * v 1 := by simp [hw2]
  have hlag : c * c + (u 0 * v 1 - u 1 * v 0) ^ 2 = 1 := by
    rw [hc]; linear_combination (v 0 * v 0 + v 1 * v 1) * hu1 + hv1
  have hc2 : c * c ≤ 1 := by linarith only [hlag, sq_nonneg (u 0 * v 1 - u 1 * v 0)]
  have hcc : c * (u 0 * v 0 + u 1 * v 1) = c * c := by rw [← hc]
  have hcv : c * (v 0 * v 0 + v 1 * v 1) = c := by rw [hv1, mul_one]
  have hnc : 0 < (u 0 * v 1 - u 1 * v 0) * -c := mul_pos hD (neg_pos.mpr hneg)
  -- cone membership of `planeRot u`
  have e1 : μ.1 (planeRot u) = r (planeRot u) := by
    refine expectationGeom_cone hr hu.2 hv.2 hD ?_ ?_ <;>
      simp only [expectationGeom_planeRot_zero, expectationGeom_planeRot_one] <;>
      linarith only [hu1, hneg, hc]
  have e2 : μ.1 (planeRot w2) = r (planeRot w2) := by
    refine expectationGeom_cone hr hu.2 hv.2 hD ?_ ?_ <;>
      simp only [expectationGeom_planeRot_zero, expectationGeom_planeRot_one, hw20, hw21] <;>
      linarith only [hu1, hc2, hcc, hcv, hc, hneg]
  have hw2c : μ.1 w2 = r w2 :=
    expectationGeom_cone hr hu.2 hv.2 hD (by rw [hw20, hw21]; linarith only [hnc])
      (by rw [hw20, hw21]; linarith only [hD])
  have f1 : r (planeRot u) = r u := by rw [← e1, hrot, hu.2]
  have f2 : r (planeRot w2) = r w2 := by rw [← e2, hrot, hw2c]
  rw [expectationGeom_apply r (planeRot u), expectationGeom_apply r u,
    expectationGeom_planeRot_zero, expectationGeom_planeRot_one] at f1
  rw [expectationGeom_apply r (planeRot w2), expectationGeom_apply r w2,
    expectationGeom_planeRot_zero, expectationGeom_planeRot_one] at f2
  set a := r (EuclideanSpace.single 0 1 : Plane)
  set b := r (EuclideanSpace.single 1 1 : Plane)
  have hdet : u 0 * w2 1 - u 1 * w2 0 = -c * (u 0 * v 1 - u 1 * v 0) := by
    rw [hw20, hw21]; ring
  have hne : u 0 * w2 1 - u 1 * w2 0 ≠ 0 := by
    rw [hdet]; intro h; linarith only [hnc, h]
  have k1 : (b - a) * u 0 - (a + b) * u 1 = 0 := by linarith
  have k2 : (b - a) * w2 0 - (a + b) * w2 1 = 0 := by linarith
  have hba : b - a = 0 := by
    have : (b - a) * (u 0 * w2 1 - u 1 * w2 0) = 0 := by
      linear_combination w2 1 * k1 - u 1 * k2
    exact (mul_eq_zero.mp this).resolve_right hne
  have hab : a + b = 0 := by
    have : (a + b) * (u 0 * w2 1 - u 1 * w2 0) = 0 := by
      linear_combination w2 0 * k1 - u 0 * k2
    exact (mul_eq_zero.mp this).resolve_right hne
  have : r u = 0 := by
    rw [expectationGeom_apply r u]
    have ha : a = 0 := by linarith
    have hb : b = 0 := by linarith
    show u 0 * a + u 1 * b = 0
    rw [ha, hb]; ring
  linarith

theorem expectationGeom_inner_nonneg_of_mem_contactArc {μ : PlaneNorm}
    (hrot : ∀ x : Plane, μ.1 (planeRot x) = μ.1 x) {r : Plane →L[ℝ] ℝ} (hr : IsSupporting μ r)
    {u v : Plane} (hu : u ∈ contactArc μ r) (hv : v ∈ contactArc μ r) :
    0 ≤ u 0 * v 0 + u 1 * v 1 := by
  by_contra hneg
  push Not at hneg
  have hu1 := expectationGeom_norm_sq u hu.1
  have hv1 := expectationGeom_norm_sq v hv.1
  rcases lt_trichotomy (u 0 * v 1 - u 1 * v 0) 0 with h | h | h
  · have := expectationGeom_inner_nonneg_aux hrot hr hv hu (by linarith)
    linarith [this, mul_comm (u 0) (v 0), mul_comm (u 1) (v 1)]
  · -- then `v = -u`
    have hpos := supporting_value_pos_of_mem_contactArc hu
    have hvu : v = -u := by
      have hlag : (u 0 * v 0 + u 1 * v 1) ^ 2 + (u 0 * v 1 - u 1 * v 0) ^ 2 = 1 := by
        linear_combination (v 0 * v 0 + v 1 * v 1) * hu1 + hv1
      have hc1 : u 0 * v 0 + u 1 * v 1 = -1 := by
        have hm : (u 0 * v 0 + u 1 * v 1 + 1) * (u 0 * v 0 + u 1 * v 1 - 1) = 0 := by
          linear_combination hlag - (u 0 * v 1 - u 1 * v 0) * h
        rcases mul_eq_zero.mp hm with hm | hm <;> linarith only [hm, hneg]
      have h0 : (v 0 + u 0) * (v 0 + u 0) + (v 1 + u 1) * (v 1 + u 1) = 0 := by
        linear_combination hv1 + hu1 + 2 * hc1
      have e0 : v 0 + u 0 = 0 :=
        mul_self_eq_zero.mp (le_antisymm (by linarith only [h0, mul_self_nonneg (v 1 + u 1)])
          (mul_self_nonneg _))
      have e1 : v 1 + u 1 = 0 :=
        mul_self_eq_zero.mp (le_antisymm (by linarith only [h0, mul_self_nonneg (v 0 + u 0)])
          (mul_self_nonneg _))
      ext i; fin_cases i <;> simp <;> linarith
    have h1 : μ.1 v = μ.1 u := by rw [hvu, map_neg_eq_map]
    have h2 : r v = - r u := by rw [hvu, map_neg]
    have := hv.2
    have := hu.2
    linarith
  · exact absurd (expectationGeom_inner_nonneg_aux hrot hr hu hv h) (not_le.mpr hneg)

theorem expectationGeom_margin {K : Set Plane} (hK : IsCompact K) (p0 p1 : ℝ)
    (h : ∀ z ∈ K, 0 < p0 * z 0 + p1 * z 1) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ z ∈ K, γ ≤ p0 * z 0 + p1 * z 1 := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  have hcont : Continuous fun z : Plane => p0 * z 0 + p1 * z 1 := by fun_prop
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  exact ⟨_, h z hz, fun y hy => hmin hy⟩

theorem expectationGeom_primitive_of_margin {K : Set Plane} (hK : ∀ z ∈ K, z 0 * z 0 + z 1 * z 1 = 1)
    (hne : K.Nonempty) (p0 p1 γ : ℝ) (hγ : 0 < γ) (h : ∀ z ∈ K, γ ≤ p0 * z 0 + p1 * z 1) :
    ∃ ξ : ℤ × ℤ, IsPrimitiveVec ξ ∧ ∀ z ∈ K, 0 < (ξ.1 : ℝ) * z 0 + (ξ.2 : ℝ) * z 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / γ)
  have hNγ : 2 < (N : ℝ) * γ := by
    have := (div_lt_iff₀ hγ).mp hN; linarith
  set ξ0 : ℤ × ℤ := (⌊(N : ℝ) * p0⌋, ⌊(N : ℝ) * p1⌋) with hξ0
  have key : ∀ z ∈ K, 0 < (ξ0.1 : ℝ) * z 0 + (ξ0.2 : ℝ) * z 1 := by
    intro z hz
    have h1 := Int.floor_le ((N : ℝ) * p0)
    have h2 := Int.lt_floor_add_one ((N : ℝ) * p0)
    have h3 := Int.floor_le ((N : ℝ) * p1)
    have h4 := Int.lt_floor_add_one ((N : ℝ) * p1)
    have hz1 := hK z hz
    have hz0 : |z 0| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by linarith only [hz1, mul_self_nonneg (z 1)])
    have hz1' : |z 1| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by linarith only [hz1, mul_self_nonneg (z 0)])
    have hh := h z hz
    have e0 : |(N : ℝ) * p0 - ξ0.1| ≤ 1 := by
      rw [abs_le]; simp only [hξ0]; constructor <;> linarith
    have e1 : |(N : ℝ) * p1 - ξ0.2| ≤ 1 := by
      rw [abs_le]; simp only [hξ0]; constructor <;> linarith
    have b0 : |((N : ℝ) * p0 - ξ0.1) * z 0| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) e0).trans hz0
    have b1 : |((N : ℝ) * p1 - ξ0.2) * z 1| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) e1).trans hz1'
    rw [abs_le] at b0 b1
    linarith only [hNγ, b0.2, b1.2, mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  obtain ⟨z0, hz0⟩ := hne
  have hξne : ξ0 ≠ 0 := by
    intro h0
    have := key z0 hz0
    rw [h0] at this; simp at this
  set g := Int.gcd ξ0.1 ξ0.2 with hg
  have hgpos : 0 < g := Int.gcd_pos_iff.mpr (by
    by_contra hh; push Not at hh; exact hξne (Prod.ext hh.1 hh.2))
  have d1 : (g : ℤ) ∣ ξ0.1 := Int.gcd_dvd_left ξ0.1 ξ0.2
  have d2 : (g : ℤ) ∣ ξ0.2 := Int.gcd_dvd_right ξ0.1 ξ0.2
  obtain ⟨q1, hq1⟩ := d1
  obtain ⟨q2, hq2⟩ := d2
  have hgz : (g : ℤ) ≠ 0 := by exact_mod_cast hgpos.ne'
  have r1 : ξ0.1 / g = q1 := by rw [hq1]; exact Int.mul_ediv_cancel_left _ hgz
  have r2 : ξ0.2 / g = q2 := by rw [hq2]; exact Int.mul_ediv_cancel_left _ hgz
  refine ⟨(q1, q2), ?_, ?_⟩
  · have := Int.gcd_div_gcd_div_gcd (i := ξ0.1) (j := ξ0.2) hgpos
    rw [← hg, r1, r2] at this
    exact this
  · intro z hz
    have hgR : (0 : ℝ) < g := by exact_mod_cast hgpos
    have := key z hz
    have c1 : (ξ0.1 : ℝ) = g * q1 := by exact_mod_cast hq1
    have c2 : (ξ0.2 : ℝ) = g * q2 := by exact_mod_cast hq2
    rw [c1, c2] at this
    have e : (g : ℝ) * q1 * z 0 + g * q2 * z 1 = g * ((q1 : ℝ) * z 0 + (q2 : ℝ) * z 1) := by ring
    rw [e] at this
    exact pos_of_mul_pos_right this hgR.le

theorem expectationGeom_union_contactArc_primitive_pos {μ : PlaneNorm}
    (hrot : ∀ x : Plane, μ.1 (planeRot x) = μ.1 x) {a r : Plane →L[ℝ] ℝ}
    (ha : IsSupporting μ a) (hr : IsSupporting μ r)
    (hmeet : (contactArc μ a ∩ contactArc μ r).Nonempty)
    (hanti : ∀ u ∈ contactArc μ a, ∀ v ∈ contactArc μ r, v ≠ -u) :
    ∃ ξ : ℤ × ℤ, IsPrimitiveVec ξ ∧
      ∀ z ∈ contactArc μ a ∪ contactArc μ r, 0 < (ξ.1 : ℝ) * z 0 + (ξ.2 : ℝ) * z 1 := by
  obtain ⟨w0, hwA, hwB⟩ := hmeet
  set K : Set Plane := contactArc μ a ∪ contactArc μ r with hKdef
  have hKc : IsCompact K :=
    (Convex.isCompact_contactArc (μ := μ.1) a).union (Convex.isCompact_contactArc (μ := μ.1) r)
  have hKn : ∀ z ∈ K, z 0 * z 0 + z 1 * z 1 = 1 := by
    rintro z (hz | hz) <;> exact expectationGeom_norm_sq z hz.1
  have hw1 := hKn w0 (Or.inl hwA)
  have hQ : ∀ z ∈ K, 0 ≤ z 0 * w0 0 + z 1 * w0 1 := by
    rintro z (hz | hz)
    · exact expectationGeom_inner_nonneg_of_mem_contactArc hrot ha hz hwA
    · exact expectationGeom_inner_nonneg_of_mem_contactArc hrot hr hz hwB
  have hanti' : ∀ u ∈ K, -u ∈ K → False := by
    rintro u (hu | hu) (hv | hv)
    · have := expectationGeom_inner_nonneg_of_mem_contactArc hrot ha hu hv
      have h1 := expectationGeom_norm_sq u hu.1
      simp only [PiLp.neg_apply] at this; linarith only [this, h1]
    · exact hanti u hu _ hv rfl
    · exact hanti _ hv u hu (by simp)
    · have := expectationGeom_inner_nonneg_of_mem_contactArc hrot hr hu hv
      have h1 := expectationGeom_norm_sq u hu.1
      simp only [PiLp.neg_apply] at this; linarith only [this, h1]
  -- choose the sign of the quarter turn
  obtain ⟨σ, hσ, hsK⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ -(σ • planeRot w0) ∉ K := by
    by_cases h : -planeRot w0 ∈ K
    · refine ⟨-1, Or.inr rfl, ?_⟩
      intro h'
      apply hanti' (planeRot w0) _ (by simpa using h)
      simpa using h'
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set s : Plane := σ • planeRot w0 with hs
  have hs0 : s 0 = -σ * w0 1 := by simp [hs, expectationGeom_planeRot_zero]
  have hs1 : s 1 = σ * w0 0 := by simp [hs, expectationGeom_planeRot_one]
  have hsn : s 0 * s 0 + s 1 * s 1 = 1 := by
    rw [hs0, hs1]; linear_combination σ * σ * hw1 + hσ2
  -- points of K orthogonal to w0 on the wrong side of s
  have hC : ∀ z ∈ K, z 0 * s 0 + z 1 * s 1 ≤ 0 → 0 < z 0 * w0 0 + z 1 * w0 1 := by
    intro z hz hzs
    rcases (hQ z hz).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hsK
      have hz1 := hKn z hz
      set d := -(z 0 * w0 1) + z 1 * w0 0 with hd
      have hdd : d * d = 1 := by
        rw [hd]
        linear_combination (w0 0 * w0 0 + w0 1 * w0 1) * hz1 + hw1 + (z 0 * w0 0 + z 1 * w0 1) * h
      have hz0 : z 0 = -d * w0 1 := by rw [hd]; linear_combination w0 0 * h.symm - (z 0) * hw1
      have hz1' : z 1 = d * w0 0 := by rw [hd]; linear_combination w0 1 * h.symm - (z 1) * hw1
      have hzs' : σ * d ≤ 0 := by
        rw [hs0, hs1] at hzs; rw [hd]; linarith only [hzs]
      have hdd' : (d - 1) * (d + 1) = 0 := by linear_combination hdd
      have hdσ : d = -σ := by
        rcases hσ with rfl | rfl <;> rcases mul_eq_zero.mp hdd' with h | h <;>
          linarith only [h, hzs']
      have : z = -s := by
        ext i; fin_cases i
        · simp [hs0, hz0, hdσ]
        · simp [hs1, hz1', hdσ]
      rw [← this]; exact hz
  -- real normal
  have hCc : IsCompact (K ∩ {z : Plane | z 0 * s 0 + z 1 * s 1 ≤ 0}) :=
    hKc.inter_right (isClosed_le (by fun_prop) continuous_const)
  obtain ⟨δ, hδ, hδ'⟩ := expectationGeom_margin hCc (w0 0) (w0 1)
    (fun z hz => by have := hC z hz.1 hz.2; linarith)
  have hη : ∀ z ∈ K, 0 < (w0 0 + δ / 2 * s 0) * z 0 + (w0 1 + δ / 2 * s 1) * z 1 := by
    intro z hz
    have e : (w0 0 + δ / 2 * s 0) * z 0 + (w0 1 + δ / 2 * s 1) * z 1 =
        (z 0 * w0 0 + z 1 * w0 1) + δ / 2 * (z 0 * s 0 + z 1 * s 1) := by ring
    rw [e]
    have hz1 := hKn z hz
    have hcs : -1 ≤ z 0 * s 0 + z 1 * s 1 := by
      linarith only [hz1, hsn, sq_nonneg (z 0 + s 0), sq_nonneg (z 1 + s 1)]
    by_cases hzs : z 0 * s 0 + z 1 * s 1 ≤ 0
    · have := hδ' z ⟨hz, hzs⟩
      linarith only [hδ, this,
        mul_nonneg hδ.le (show 0 ≤ z 0 * s 0 + z 1 * s 1 + 1 by linarith only [hcs])]
    · push Not at hzs
      linarith only [hQ z hz, mul_pos hδ hzs]
  obtain ⟨γ, hγ, hγ'⟩ := expectationGeom_margin hKc _ _ hη
  exact expectationGeom_primitive_of_margin hKn ⟨w0, Or.inl hwA⟩ _ _ γ hγ hγ'

end AhlbergHoffman.A2.PartC
