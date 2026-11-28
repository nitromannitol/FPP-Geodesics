/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL2.Localization
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL2.SiteTime

/-!
# The restricted drift along the boundary

Combining the boundary sums, the localization of visits and the routing along the boundary,
`0 ≤ T_H(p_j, g_k) - T(p_j, g_k) ≤ ε |j| + C` for large `k`; with `B_g(0, z) = r(z) + o(|z|)` this gives
`B^H_g(p_0, p_j) = r(jτ) + o(|j|)`. The boundary sums and the half-plane confinement of linear rays enter as
hypotheses.
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- The restricted passage time exceeds the passage time by at most `ε |j| + C`, eventually in `k`. -/
theorem defl2_restricted_upper {ω : Config} (hω : IsMetricConfig ω) {n : ℤ × ℤ}
    (hn : IsAxialOrDiagonal n) (t : ℤ × ℤ) {g : ℕ → ℤ × ℤ}
    (hin : ∀ᶠ k in atTop, n.1 * t.1 + n.2 * t.2 + 1 ≤ n.1 * (g k).1 + n.2 * (g k).2)
    (hvis : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ j : ℤ, ∀ᶠ k in atTop,
      ∀ w : grid.Walk (bdrySite n t j) (g k), IsGeodesic ω w →
        ∀ i : ℤ, bdrySite n t i ∈ w.support → |(i : ℝ) - j| ≤ ε * |(j : ℝ)| + C)
    (hsum : ∀ ε : ℝ, 0 < ε → ∃ δ C : ℝ, 0 < δ ∧ ∀ j k : ℤ, |(k : ℝ) - j| ≤ δ * |(j : ℝ)| →
      ∑ l ∈ Finset.Ico (min j k) (max j k), siteTime ω n t l ≤ ENNReal.ofReal (ε * |(j : ℝ)| + C))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℤ, ∀ᶠ k in atTop,
      passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t j) (g k) ≠ ⊤ ∧
        (passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t j) (g k)).toReal ≤
          passageTime ω (bdrySite n t j) (g k) + (ε * |(j : ℝ)| + C) := by
  obtain ⟨δ, C47, hδ, h47⟩ := hsum ε hε
  obtain ⟨Cv, hCv⟩ := hvis (δ / 2) (half_pos hδ)
  set Cv' : ℝ := max Cv 0 with hCv'
  have hCv0 : 0 ≤ Cv' := le_max_right _ _
  set J0 : ℝ := 2 * Cv' / δ with hJ0
  set R : ℕ := ⌈J0 + 2 * Cv'⌉₊ with hR
  set SR : ℝ≥0∞ := ∑ l ∈ Finset.Ico (-(R : ℤ)) R, siteTime ω n t l with hSR
  have hSRt : SR ≠ ⊤ := by
    refine ne_of_lt (ENNReal.sum_lt_top.2 fun l _ => defl2_siteTime_lt_top ω hn t l)
  set Cs : ℝ := max (max C47 0) SR.toReal with hCs
  have hCs0 : 0 ≤ Cs := le_max_of_le_left (le_max_right _ _)
  refine ⟨Cs, hCs0, fun j => ?_⟩
  filter_upwards [hCv j, hin] with k hk hkin
  obtain ⟨w, hw, -⟩ := hω.2.2 (bdrySite n t j) (g k)
  obtain ⟨i, hi, hroute⟩ := restricted_routing_via_last_site_proof ω hn t j hkin w hw
  have hij := hk w hw i hi
  have hbnn : 0 ≤ ε * |(j : ℝ)| + Cs := by positivity
  have hSum : ∑ l ∈ Finset.Ico (min j i) (max j i), siteTime ω n t l ≤
      ENNReal.ofReal (ε * |(j : ℝ)| + Cs) := by
    by_cases hj : J0 ≤ |(j : ℝ)|
    · have h1 : Cv' ≤ δ / 2 * |(j : ℝ)| := by
        have : 2 * Cv' / δ ≤ |(j : ℝ)| := hj
        rw [div_le_iff₀ hδ] at this
        nlinarith
      have h2 : |(i : ℝ) - j| ≤ δ * |(j : ℝ)| := by
        have := le_max_left Cv 0
        nlinarith
      refine (h47 j i h2).trans (ENNReal.ofReal_le_ofReal ?_)
      have : C47 ≤ Cs := (le_max_left _ _).trans' (le_max_left _ _)
      linarith
    · push Not at hj
      have h2 : |(i : ℝ) - j| ≤ 2 * Cv' := by
        have h3 : δ / 2 * |(j : ℝ)| ≤ Cv' := by
          have : |(j : ℝ)| * δ < 2 * Cv' := by
            have := hj; rw [hJ0, lt_div_iff₀ hδ] at this; exact this
          nlinarith
        have := le_max_left Cv 0
        linarith
      have hRle : J0 + 2 * Cv' ≤ R := Nat.le_ceil _
      have hjR : |(j : ℝ)| < R := by linarith
      have hiR : |(i : ℝ)| < R := by
        have : |(i : ℝ)| ≤ |(j : ℝ)| + |(i : ℝ) - j| := by
          have := abs_add_le (j : ℝ) ((i : ℝ) - j)
          simpa using this
        linarith
      have hjR' : -(R : ℤ) ≤ j ∧ j < R := by
        have := abs_lt.1 hjR
        constructor <;> [skip; skip] <;> (first | exact_mod_cast this.1.le | exact_mod_cast this.2)
      have hiR' : -(R : ℤ) ≤ i ∧ i < R := by
        have := abs_lt.1 hiR
        constructor <;> [skip; skip] <;> (first | exact_mod_cast this.1.le | exact_mod_cast this.2)
      have hsub : Finset.Ico (min j i) (max j i) ⊆ Finset.Ico (-(R : ℤ)) R := by
        intro l hl
        simp only [Finset.mem_Ico] at hl ⊢
        omega
      refine (Finset.sum_le_sum_of_subset hsub).trans ?_
      rw [← hSR, ← ENNReal.ofReal_toReal hSRt]
      refine ENNReal.ofReal_le_ofReal ?_
      have : SR.toReal ≤ Cs := le_max_right _ _
      have : 0 ≤ ε * |(j : ℝ)| := by positivity
      linarith
  set Tn : ℝ≥0 := passageTime ω (bdrySite n t j) (g k) with hTn
  have hup : passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t j) (g k) ≤
      (Tn : ℝ≥0∞) + ENNReal.ofReal (ε * |(j : ℝ)| + Cs) := hroute.trans (add_le_add le_rfl hSum)
  have hfin : (Tn : ℝ≥0∞) + ENNReal.ofReal (ε * |(j : ℝ)| + Cs) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.ofReal_ne_top⟩
  refine ⟨ne_top_of_le_ne_top hfin hup, ?_⟩
  refine (ENNReal.toReal_mono hfin hup).trans ?_
  rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hbnn]
  simp

theorem defl2_passageTime_le_toReal {ω : Config} {H : Set (ℤ × ℤ)} {x y : ℤ × ℤ}
    (h : passageTimeIn ω H x y ≠ ⊤) :
    (passageTime ω x y : ℝ) ≤ (passageTimeIn ω H x y).toReal := by
  have := ENNReal.toReal_mono h (passageTime_le_passageTimeIn ω H x y)
  simpa using this

/-- The deterministic core of the restricted drift estimate. -/
theorem defl2_drift_det {ω : Config} (hω : IsMetricConfig ω) {r : Plane →L[ℝ] ℝ} {g : ℕ → ℤ × ℤ}
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω g B)
    (hlin : Tendsto (fun y : ℤ × ℤ => |B 0 y - r (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n) (t : ℤ × ℤ)
    (hin : ∀ᶠ k in atTop, n.1 * t.1 + n.2 * t.2 + 1 ≤ n.1 * (g k).1 + n.2 * (g k).2)
    (hvis : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ j : ℤ, ∀ᶠ k in atTop,
      ∀ w : grid.Walk (bdrySite n t j) (g k), IsGeodesic ω w →
        ∀ i : ℤ, bdrySite n t i ∈ w.support → |(i : ℝ) - j| ≤ ε * |(j : ℝ)| + C)
    (hsum : ∀ ε : ℝ, 0 < ε → ∃ δ C : ℝ, 0 < δ ∧ ∀ j k : ℤ, |(k : ℝ) - j| ≤ δ * |(j : ℝ)| →
      ∑ l ∈ Finset.Ico (min j k) (max j k), siteTime ω n t l ≤ ENNReal.ofReal (ε * |(j : ℝ)| + C))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ j : ℤ, ∀ᶠ k in atTop,
      |((passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t 0) (g k)).toReal -
          (passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t j) (g k)).toReal) -
        r (toPlane (j • tangent n))| ≤ ε * |(j : ℝ)| + C := by
  set L : ℝ := ‖toPlane (tangent n)‖ with hLdef
  have hL : 0 < L := defl2_tangent_ne_zero hn
  set c0 : ℝ := ‖toPlane (bdrySite n t 0)‖ with hc0
  set δ : ℝ := ε / (2 * L) with hδdef
  have hδ : 0 < δ := by positivity
  have hδL : δ * L = ε / 2 := by rw [hδdef]; field_simp
  obtain ⟨C0, -, hC0b⟩ := defl2_cofinite_bound hlin hδ
  obtain ⟨CE, hCE0, hE⟩ := defl2_restricted_upper hω hn t hin hvis hsum (half_pos hε)
  refine ⟨2 * δ * c0 + 2 * C0 + 1 + CE, fun j => ?_⟩
  filter_upwards [hE j, hE 0,
    (hB (bdrySite n t 0) (bdrySite n t j)).eventually (Metric.ball_mem_nhds _ one_pos)] with k hj h0 hBk
  obtain ⟨hjne, hjle⟩ := hj
  obtain ⟨h0ne, h0le⟩ := h0
  rw [Real.dist_eq, abs_lt] at hBk
  have hBc := defl2_busemann_zero_sub hB (bdrySite n t 0) (bdrySite n t j)
  have e1 := hC0b (bdrySite n t j)
  have e2 := hC0b (bdrySite n t 0)
  rw [abs_le] at e1 e2
  have hpj : bdrySite n t j = bdrySite n t 0 + j • tangent n := by
    have := defl2_bdrySite_sub n t j 0
    rw [sub_zero] at this
    rw [← this]; abel
  have hrj : r (toPlane (bdrySite n t j)) - r (toPlane (bdrySite n t 0)) =
      r (toPlane (j • tangent n)) := by
    rw [hpj, defl2_toPlane_add, map_add]; ring
  have hnj := defl2_norm_bdrySite_le n t j
  have hl0 := defl2_passageTime_le_toReal h0ne
  have hlj := defl2_passageTime_le_toReal hjne
  simp only [Int.cast_zero, abs_zero, mul_zero, zero_add] at h0le
  have f1 : δ * ‖toPlane (bdrySite n t j)‖ ≤ δ * (c0 + |(j : ℝ)| * L) :=
    mul_le_mul_of_nonneg_left hnj hδ.le
  have f2 : δ * (c0 + |(j : ℝ)| * L) = δ * c0 + ε / 2 * |(j : ℝ)| := by
    rw [← hδL]; ring
  have hnn : 0 ≤ ε * |(j : ℝ)| := by positivity
  rw [abs_le]
  constructor <;> linarith [hBk.1, hBk.2, e1.1, e1.2, e2.1, e2.2]

/-- **Restricted drift**, given the boundary sums and the half-plane confinement of
linear rays (at the translate `t + n`). -/
theorem ae_restricted_drift_of (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {μ : PlaneNorm}
    (hμ : IsShapeNorm P μ) {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n)
    (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1) (t : ℤ × ℤ)
    (h47 : ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ δ C : ℝ, 0 < δ ∧ ∀ j k : ℤ, |(k : ℝ) - j| ≤ δ * |(j : ℝ)| →
      ∑ l ∈ Finset.Ico (min j k) (max j k), siteTime ω n t l ≤ ENNReal.ofReal (ε * |(j : ℝ)| + C))
    (h48 : ∀ᵐ ω ∂P, ∀ g : ℕ → ℤ × ℤ, IsRay ω g → BusemannLinearTo ω g r →
      ∀ᶠ k in atTop, g k ∈ fwdHalfPlane n (t + n)) :
    ∀ᵐ ω ∂P, ∀ g : ℕ → ℤ × ℤ, IsRay ω g → BusemannLinearTo ω g r → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∀ j : ℤ, ∀ᶠ k in atTop,
        |((passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t 0) (g k)).toReal -
            (passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t j) (g k)).toReal) -
          r (toPlane (j • tangent n))| ≤ ε * |(j : ℝ)| + C := by
  filter_upwards [ae_isMetricConfig P hP, h47, h48,
    ae_geodesic_site_visits_localized_proof P hP hμ hn hpos t] with ω hω hs h48ω h49 g hray hlinear ε hε
  obtain ⟨B, hB, hlin⟩ := hlinear
  have hin : ∀ᶠ k in atTop, n.1 * t.1 + n.2 * t.2 + 1 ≤ n.1 * (g k).1 + n.2 * (g k).2 := by
    filter_upwards [h48ω g hray ⟨B, hB, hlin⟩] with k hk
    simp only [fwdHalfPlane, mem_halfPlane, Prod.fst_add, Prod.snd_add] at hk
    obtain ⟨hne, ha, hb⟩ := hn
    have ha' : n.1 = -1 ∨ n.1 = 0 ∨ n.1 = 1 := by rw [abs_le] at ha; omega
    have hb' : n.2 = -1 ∨ n.2 = 0 ∨ n.2 = 1 := by rw [abs_le] at hb; omega
    have hn1 : n.1 ≠ 0 ∨ n.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (Prod.ext h.1 h.2)
    rcases ha' with h1 | h1 | h1 <;> rcases hb' with h2 | h2 | h2 <;> simp only [h1, h2] at hk hn1 ⊢ <;>
      omega
  exact defl2_drift_det hω hB hlin hn t hin (h49 g hray ⟨B, hB, hlin⟩) hs hε

end AhlbergHoffman.A2.PartD
