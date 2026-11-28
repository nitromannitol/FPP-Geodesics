/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.ChartOrderAux
public import AhlbergHoffman.Bigeo.Part1.CalCrossAux
public import AhlbergHoffman.R418.Metric.Box

/-!
# Horizontal localization for the local ray order

The chart sector excludes horizontal contact directions. Uniform shape and
linearity estimates localize small calibration defects on row zero.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.Bigeo.Part1

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀)

theorem localOrder_row_plane {w : ℤ × ℤ} (hw : J.x2 w = 0) :
    toPlane w = (J.x1 w : ℝ) • J.F.e₁ := by
  rw [frame_expand J.F (toPlane w), ← J.F.fst_eq, ← J.F.snd_eq]
  simp only [show (J.F.R w).2 = 0 from hw, Int.cast_zero, zero_smul, add_zero]
  rfl

theorem localOrder_site_plane (k : ℤ) : toPlane (J.site k) = (k : ℝ) • J.F.e₁ := by
  rw [localOrder_row_plane J (J.x2_site k), J.x1_site]

theorem localOrder_gap {ρ : Plane →L[ℝ] ℝ} (hρ : ρ ∈ J.arc) :
    |ρ J.F.e₁| < μ.1 J.F.e₁ := by
  obtain ⟨_, _, _, hdom⟩ := J.isSupporting_of_mem_arc hρ
  have hle := le_planeNorm_of_unit μ ρ hdom J.F.e₁
  have hle' := le_planeNorm_of_unit μ ρ hdom (-J.F.e₁)
  have hz : inner ℝ J.F.e₂ J.F.e₁ = 0 :=
    by
      rw [real_inner_comm]
      exact (R418.orthonormal_pair_iff.1 J.F.orth).2.2
  have hp : ρ J.F.e₁ < μ.1 J.F.e₁ := by
    apply lt_of_le_of_ne hle
    intro he
    have hc := (J.sector_mem hρ ⟨J.F.norm_e₁, he.symm⟩).1
    rw [hz] at hc
    exact (not_le_of_gt J.c_pos) hc
  have hm : -ρ J.F.e₁ < μ.1 J.F.e₁ := by
    have hl : ρ (-J.F.e₁) ≤ μ.1 J.F.e₁ := by simpa using hle'
    rw [← map_neg]
    apply lt_of_le_of_ne hl
    intro he
    have hc := (J.sector_mem hρ
      ⟨by rw [norm_neg, J.F.norm_e₁], by simpa using he.symm⟩).1
    rw [inner_neg_right, hz, neg_zero] at hc
    exact (not_le_of_gt J.c_pos) hc
  exact abs_lt.2 ⟨by linarith only [hm], hp⟩

theorem localOrder_gap_both {ρ : Plane →L[ℝ] ℝ} (hρ : ρ ∈ J.arc ∨ ρ ∈ J.negArc) :
    |ρ J.F.e₁| < μ.1 J.F.e₁ := by
  rcases hρ with h | h
  · exact localOrder_gap J h
  · simpa only [neg_apply, abs_neg] using localOrder_gap J h

/-- A uniform affine error estimate for a Busemann increment. -/
theorem localOrder_increment_bound {ω : Config} {p : ℕ → ℤ × ℤ}
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω p B)
    {ρ : Plane →L[ℝ] ℝ} {ε K : ℝ}
    (hb : ∀ w, |B 0 w - ρ (toPlane w)| ≤ ε * ‖toPlane w‖ + K) (v w : ℤ × ℤ) :
    |B v w - ρ (toPlane w - toPlane v)| ≤ ε * (‖toPlane v‖ + ‖toPlane w‖) + 2 * K := by
  have hv := abs_le.1 (hb v)
  have hw := abs_le.1 (hb w)
  have ha := R418.isBusemann_add hB 0 v w
  rw [map_sub, abs_le]
  constructor <;> linarith only [hv.1, hv.2, hw.1, hw.2, ha]

/-- Row-zero defects away from their basepoint have a linear lower bound. -/
theorem localOrder_defect_bound {ω : Config} {p : ℕ → ℤ × ℤ}
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω p B)
    {ρ : Plane →L[ℝ] ℝ} {ε K γ : ℝ}
    (hgap : γ ≤ μ.1 J.F.e₁ - |ρ J.F.e₁|)
    (hshape : ∀ v w : ℤ × ℤ, |(passageTime ω v w : ℝ) - μ.1 (toPlane w - toPlane v)| ≤
      ε * (‖toPlane v‖ + ‖toPlane w‖) + K)
    (hb : ∀ w, |B 0 w - ρ (toPlane w)| ≤ ε * ‖toPlane w‖ + K)
    (k : ℤ) {w : ℤ × ℤ} (hw : J.x2 w = 0) :
    γ * |(J.x1 w : ℝ) - k| - 2 * ε * (|(k : ℝ)| + |(J.x1 w : ℝ)|) - 3 * K ≤
      (passageTime ω (J.site k) w : ℝ) - B (J.site k) w := by
  have hs := (abs_le.1 (hshape (J.site k) w)).1
  have hi := (abs_le.1 (localOrder_increment_bound hB hb (J.site k) w)).2
  have hv := localOrder_site_plane J k
  have hw' := localOrder_row_plane J hw
  have hd : toPlane w - toPlane (J.site k) = ((J.x1 w : ℝ) - k) • J.F.e₁ := by
    rw [hv, hw', sub_smul]
  have hn : ‖toPlane (J.site k)‖ + ‖toPlane w‖ = |(k : ℝ)| + |(J.x1 w : ℝ)| := by
    rw [hv, hw', norm_smul, norm_smul, J.F.norm_e₁]
    simp only [Real.norm_eq_abs, mul_one]
  have hl : γ * |(J.x1 w : ℝ) - k| ≤
      μ.1 (toPlane w - toPlane (J.site k)) - ρ (toPlane w - toPlane (J.site k)) := by
    rw [hd, map_smul_eq_mul, Real.norm_eq_abs, map_smul, smul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_right hgap (abs_nonneg ((J.x1 w : ℝ) - k))
    have hab := le_abs_self (((J.x1 w : ℝ) - k) * ρ J.F.e₁)
    rw [abs_mul] at hab
    nlinarith only [hmul, hab]
  rw [hn] at hs hi
  linarith only [hs, hi, hl]

/-- Numerical form of localization outside the half-line containing the basepoint. -/
theorem localOrder_localize {γ ε K n t k : ℝ}
    (hγ : 0 < γ) (he : ε ≤ γ / 16)
    (hn : 0 < n) (hK : 3 * K ≤ γ * n / 4)
    (hk : |k| = n) (hwrong : k * t ≤ 0) :
    γ * n / 4 ≤ γ * |t - k| - 2 * ε * (|k| + |t|) - 3 * K := by
  have hd : |t - k| = |t| + |k| := by
    rcases le_total 0 k with h | h
    · have hkpos : 0 < k := by rw [abs_of_nonneg h] at hk; linarith only [hk, hn]
      have ht : t ≤ 0 := nonpos_of_mul_nonpos_right hwrong hkpos
      rw [abs_of_nonpos ht, abs_of_nonneg h, abs_of_nonpos (by linarith)]
      ring
    · have hkneg : k < 0 := by rw [abs_of_nonpos h] at hk; linarith only [hk, hn]
      have ht : 0 ≤ t := by nlinarith only [hwrong, hkneg]
      rw [abs_of_nonneg ht, abs_of_nonpos h, abs_of_nonneg (by linarith)]
      ring
  rw [hd, hk]
  have he' : 2 * ε ≤ γ / 2 := by linarith only [he, hγ]
  have hm := mul_le_mul_of_nonneg_right he' (show 0 ≤ n + |t| by positivity)
  nlinarith only [hm, hK, abs_nonneg t, hγ]

/-- Reversed slopes produce separated row-zero calibration sets and a reversed
Busemann comparison. This is incompatible with calibrated crossing. -/
theorem localOrder_witness {ω : Config} {p q : ℕ → ℤ × ℤ}
    {ρp ρq : Plane →L[ℝ] ℝ}
    (hgp : |ρp J.F.e₁| < μ.1 J.F.e₁) (hgq : |ρq J.F.e₁| < μ.1 J.F.e₁)
    (hp : BusemannLinearTo ω p ρp) (hq : BusemannLinearTo ω q ρq)
    (hs : ∀ ε > 0, ∃ K, 0 ≤ K ∧ ∀ v w : ℤ × ℤ,
      |(passageTime ω v w : ℝ) - μ.1 (toPlane w - toPlane v)| ≤
        ε * (‖toPlane v‖ + ‖toPlane w‖) + K)
    (hlt : J.r ρq < J.r ρp) :
    ∃ (Bp Bq : ℤ × ℤ → ℤ × ℤ → ℝ) (u v : ℤ × ℤ) (θ : ℝ),
      IsBusemann ω p Bp ∧ IsBusemann ω q Bq ∧ J.x2 u = 0 ∧ J.x2 v = 0 ∧ 0 < θ ∧
      (∀ w, J.x2 w = 0 → (passageTime ω v w : ℝ) - Bp v w < θ → (0 : ℝ) < J.x1 w) ∧
      (∀ w, J.x2 w = 0 → (passageTime ω u w : ℝ) - Bq u w < θ → (J.x1 w : ℝ) < 0) ∧
      Bq u v < Bp u v := by
  obtain ⟨Bp, hBp, hlinp⟩ := hp
  obtain ⟨Bq, hBq, hlinq⟩ := hq
  let γ := min (μ.1 J.F.e₁ - |ρp J.F.e₁|) (μ.1 J.F.e₁ - |ρq J.F.e₁|)
  have hγ : 0 < γ := lt_min (sub_pos.2 hgp) (sub_pos.2 hgq)
  let δ := J.r ρp - J.r ρq
  have hδ : 0 < δ := sub_pos.2 hlt
  let ε := min (γ / 16) (δ / 8)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have heγ : ε ≤ γ / 16 := min_le_left _ _
  have heδ : ε ≤ δ / 8 := min_le_right _ _
  obtain ⟨Ks, hKs, hs⟩ := hs ε hε
  obtain ⟨Kp, hKp, hbP⟩ := R418.exists_bound_of_tendsto hlinp hε
  obtain ⟨Kq, hKq, hbQ⟩ := R418.exists_bound_of_tendsto hlinq hε
  let K := Ks + Kp + Kq
  have hK : 0 ≤ K := by positivity
  have hs' : ∀ v w : ℤ × ℤ,
      |(passageTime ω v w : ℝ) - μ.1 (toPlane w - toPlane v)| ≤
        ε * (‖toPlane v‖ + ‖toPlane w‖) + K := by
    intro v w
    have := hs v w
    linarith only [this, hKp, hKq]
  have hbP' : ∀ w, |Bp 0 w - ρp (toPlane w)| ≤ ε * ‖toPlane w‖ + K := by
    intro w
    have := hbP w
    linarith only [this, hKs, hKq]
  have hbQ' : ∀ w, |Bq 0 w - ρq (toPlane w)| ≤ ε * ‖toPlane w‖ + K := by
    intro w
    have := hbQ w
    linarith only [this, hKs, hKp]
  obtain ⟨n, hn⟩ := exists_nat_gt (max (12 * K / γ) (8 * K / δ) + 1)
  have hn0 : (0 : ℝ) < n := by
    have : 0 ≤ 12 * K / γ := by positivity
    have := le_max_left (12 * K / γ) (8 * K / δ)
    linarith only [hn, this, ‹0 ≤ 12 * K / γ›]
  have hnγ : 3 * K ≤ γ * n / 4 := by
    have h := le_max_left (12 * K / γ) (8 * K / δ)
    have hh : 12 * K / γ < n := by linarith only [hn, h]
    have := (div_lt_iff₀ hγ).1 hh
    linarith only [this]
  have hnδ : 4 * K < δ * n / 2 := by
    have h := le_max_right (12 * K / γ) (8 * K / δ)
    have hh : 8 * K / δ < n := by linarith only [hn, h]
    have := (div_lt_iff₀ hδ).1 hh
    linarith only [this]
  refine ⟨Bp, Bq, J.site (-(n : ℤ)), J.site n, γ * n / 4,
    hBp, hBq, J.x2_site _, J.x2_site _, by positivity, ?_, ?_, ?_⟩
  · intro w hw hdef
    by_contra hnot
    have ht : (J.x1 w : ℝ) ≤ 0 := le_of_not_gt hnot
    have hwrong : (n : ℝ) * (J.x1 w : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn0.le ht
    have hnum := localOrder_localize hγ heγ hn0 hnγ
      (show |((n : ℤ) : ℝ)| = n by simp) (by simpa using hwrong)
    have hbound := localOrder_defect_bound J hBp (γ := γ) (min_le_left _ _) hs' hbP' (n : ℤ) hw
    push_cast at hbound hnum
    linarith only [hnum, hbound, hdef]
  · intro w hw hdef
    by_contra hnot
    have ht : (0 : ℝ) ≤ J.x1 w := le_of_not_gt hnot
    have hwrong : (-(n : ℝ)) * (J.x1 w : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hn0.le) ht
    have hnum := localOrder_localize hγ heγ hn0 hnγ
      (show |((-(n : ℤ)) : ℝ)| = n by simp) (by simpa using hwrong)
    have hbound := localOrder_defect_bound J hBq (γ := γ) (min_le_right _ _) hs' hbQ' (-(n : ℤ)) hw
    push_cast at hbound hnum
    linarith only [hnum, hbound, hdef]
  · have h1 := (abs_le.1 (localOrder_increment_bound hBp hbP'
      (J.site (-(n : ℤ))) (J.site n))).1
    have h2 := (abs_le.1 (localOrder_increment_bound hBq hbQ'
      (J.site (-(n : ℤ))) (J.site n))).2
    have hv := localOrder_site_plane J (n : ℤ)
    have hu := localOrder_site_plane J (-(n : ℤ))
    rw [hv, hu] at h1 h2
    simp only [Int.cast_natCast, Int.cast_neg, norm_smul, Real.norm_eq_abs,
      abs_neg, Nat.abs_cast, J.F.norm_e₁, mul_one, map_sub, map_smul, smul_eq_mul] at h1 h2
    change Bq _ _ < Bp _ _
    have he := mul_le_mul_of_nonneg_right heδ hn0.le
    dsimp [δ, Chart.r] at hnδ he
    ring_nf at h1 h2 hnδ he
    linarith only [h1, h2, hnδ, he, hK]

end AhlbergHoffman.Bigeo.Part1
