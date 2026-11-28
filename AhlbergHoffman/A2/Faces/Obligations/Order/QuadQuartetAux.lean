/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.PartA.Obligations.Variation
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Order

/-!
# Auxiliary lemmas for the four-ray contradiction

Evaluation limits of Busemann functions along lattice approximations of the ray `n • v`, and the
four-ray contradiction from a strictly separating vector (Part III, Section 3).
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- Every point of the plane is within distance one of a lattice point. -/
theorem quadQuartet_exists_lattice_near (w : Plane) : ∃ z : ℤ × ℤ, ‖toPlane z - w‖ ≤ 1 := by
  refine ⟨(round (w 0), round (w 1)), ?_⟩
  have hc : ∀ i : Fin 2, ‖(toPlane (round (w 0), round (w 1)) - w) i‖ ^ 2 ≤ 1 / 4 := by
    intro i
    have h0 := abs_sub_round (w 0)
    have h1 := abs_sub_round (w 1)
    fin_cases i
    · simp only [toPlane, PiLp.sub_apply, Real.norm_eq_abs]
      simp
      rw [abs_sub_comm] at h0
      have h := abs_le.mp h0
      nlinarith [h.1, h.2]
    · simp only [toPlane, PiLp.sub_apply, Real.norm_eq_abs]
      simp
      have h := abs_le.mp (abs_sub_comm (w 1) (round (w 1)) ▸ h1)
      nlinarith [h.1, h.2]
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  calc Real.sqrt _ ≤ Real.sqrt 1 :=
        Real.sqrt_le_sqrt (by linarith [hc 0, hc 1])
    _ = 1 := Real.sqrt_one

/-- Along lattice points `y n` within distance one of `n • v`, a function asymptotically linear to `ρ`
satisfies `B (y n) / n → ρ v`. -/
theorem quadQuartet_tendsto_div (B : ℤ × ℤ → ℝ) (ρ : Plane →L[ℝ] ℝ)
    (hB : Tendsto (fun y : ℤ × ℤ => |B y - ρ (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    (v : Plane) (hv : v ≠ 0) (y : ℕ → ℤ × ℤ)
    (hy : ∀ n : ℕ, ‖toPlane (y n) - (n : ℝ) • v‖ ≤ 1) :
    Tendsto (fun n : ℕ => B (y n) / n) atTop (𝓝 (ρ v)) := by
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hlow : ∀ n : ℕ, (n : ℝ) * ‖v‖ - 1 ≤ ‖toPlane (y n)‖ := by
    intro n
    have h1 : ‖(n : ℝ) • v‖ - ‖toPlane (y n)‖ ≤ ‖(n : ℝ) • v - toPlane (y n)‖ := norm_sub_norm_le _ _
    rw [norm_sub_rev] at h1
    rw [norm_smul, Real.norm_natCast] at h1
    linarith [hy n]
  have hup : ∀ n : ℕ, ‖toPlane (y n)‖ ≤ (n : ℝ) * ‖v‖ + 1 := by
    intro n
    have h1 : ‖toPlane (y n)‖ - ‖(n : ℝ) • v‖ ≤ ‖toPlane (y n) - (n : ℝ) • v‖ := norm_sub_norm_le _ _
    rw [norm_smul, Real.norm_natCast] at h1
    linarith [hy n]
  have hyc : Tendsto y atTop cofinite := by
    intro s hs
    rw [Filter.mem_cofinite] at hs
    obtain ⟨M, hM⟩ := (hs.image fun z : ℤ × ℤ => ‖toPlane z‖).bddAbove
    rw [Filter.mem_map, Filter.mem_atTop_sets]
    obtain ⟨N, hN⟩ := exists_nat_gt ((M + 1) / ‖v‖)
    refine ⟨N, fun n hn => ?_⟩
    by_contra hcon
    have hmem : ‖toPlane (y n)‖ ≤ M := hM ⟨y n, hcon, rfl⟩
    have h1 : (M + 1) / ‖v‖ < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
    rw [div_lt_iff₀ hvpos] at h1
    linarith [hlow n]
  have hf : Tendsto (fun n : ℕ => |B (y n) - ρ (toPlane (y n))| / ‖toPlane (y n)‖) atTop (𝓝 0) :=
    hB.comp hyc
  have hu : Tendsto (fun n : ℕ => |B (y n) - ρ (toPlane (y n))| / ‖toPlane (y n)‖ * (‖v‖ + 1) +
      ‖ρ‖ * (1 / (n : ℝ))) atTop (𝓝 0) := by
    have h := (hf.mul_const (‖v‖ + 1)).add
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ‖ρ‖)
    simpa using h
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) ?_ hu
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ‖v‖)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnv : 1 < (n : ℝ) * ‖v‖ := by
    have h1 : 1 / ‖v‖ < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
    rwa [div_lt_iff₀ hvpos] at h1
  have hnpos : (0 : ℝ) < n := by
    by_contra h
    nlinarith [not_lt.mp h]
  have hn1 : (1 : ℝ) ≤ n := by
    have : 0 < n := by exact_mod_cast hnpos
    exact_mod_cast this
  have hty : 0 < ‖toPlane (y n)‖ := by linarith [hlow n]
  have htyn : ‖toPlane (y n)‖ ≤ (n : ℝ) * (‖v‖ + 1) := by nlinarith [hup n]
  have hρ : |ρ (toPlane (y n)) - n * ρ v| ≤ ‖ρ‖ := by
    have h1 : ρ (toPlane (y n)) - n * ρ v = ρ (toPlane (y n) - (n : ℝ) • v) := by simp
    rw [h1]
    calc |ρ (toPlane (y n) - (n : ℝ) • v)| = ‖ρ (toPlane (y n) - (n : ℝ) • v)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ‖ρ‖ * ‖toPlane (y n) - (n : ℝ) • v‖ := ρ.le_opNorm _
      _ ≤ ‖ρ‖ * 1 := by gcongr; exact hy n
      _ = ‖ρ‖ := mul_one _
  set A := |B (y n) - ρ (toPlane (y n))| with hA
  have hAbound : A ≤ A / ‖toPlane (y n)‖ * ((n : ℝ) * (‖v‖ + 1)) := by
    calc A = A / ‖toPlane (y n)‖ * ‖toPlane (y n)‖ := by field_simp
      _ ≤ A / ‖toPlane (y n)‖ * ((n : ℝ) * (‖v‖ + 1)) := by
        gcongr
  rw [Real.dist_eq]
  have h1 : B (y n) / n - ρ v = (B (y n) - n * ρ v) / n := by field_simp
  rw [h1, abs_div, abs_of_pos hnpos, div_le_iff₀ hnpos]
  have h2 : |B (y n) - n * ρ v| ≤ A + ‖ρ‖ := by
    calc |B (y n) - n * ρ v|
        = |(B (y n) - ρ (toPlane (y n))) + (ρ (toPlane (y n)) - n * ρ v)| := by ring_nf
      _ ≤ |B (y n) - ρ (toPlane (y n))| + |ρ (toPlane (y n)) - n * ρ v| := abs_add_le _ _
      _ ≤ A + ‖ρ‖ := by rw [← hA]; linarith
  have h3 : (A / ‖toPlane (y n)‖ * (‖v‖ + 1) + ‖ρ‖ * (1 / (n : ℝ))) * n =
      A / ‖toPlane (y n)‖ * ((n : ℝ) * (‖v‖ + 1)) + ‖ρ‖ := by
    field_simp
  rw [h3]
  linarith

/-- Four rays whose ends are in counterclockwise order `0, 1, 2, 3`, with Busemann functions linear to
`r₀, …, r₃`, cannot have a vector `v` and a threshold `c` with `r₀ v < c < r₁ v` and `r₂ v < c < r₃ v`. -/
theorem quadQuartet_false_of_alternating {ω : Config} (hω : IsMetricConfig ω)
    {g₀ g₁ g₂ g₃ : ℕ → ℤ × ℤ} (hg₀ : g₀ ∈ rays ω (g₀ 0)) (hg₁ : g₁ ∈ rays ω (g₁ 0))
    (hg₂ : g₂ ∈ rays ω (g₂ 0)) (hg₃ : g₃ ∈ rays ω (g₃ 0))
    (h012 : EndsCCW g₀ g₁ g₂) (h023 : EndsCCW g₀ g₂ g₃)
    {r₀ r₁ r₂ r₃ : Plane →L[ℝ] ℝ} (hl₀ : BusemannLinearTo ω g₀ r₀) (hl₁ : BusemannLinearTo ω g₁ r₁)
    (hl₂ : BusemannLinearTo ω g₂ r₂) (hl₃ : BusemannLinearTo ω g₃ r₃) {v : Plane} {c : ℝ}
    (h0 : r₀ v < c) (h1 : c < r₁ v) (h2 : r₂ v < c) (h3 : c < r₃ v) : False := by
  obtain ⟨B₀, hB₀, hT₀⟩ := hl₀
  obtain ⟨B₁, hB₁, hT₁⟩ := hl₁
  obtain ⟨B₂, hB₂, hT₂⟩ := hl₂
  obtain ⟨B₃, hB₃, hT₃⟩ := hl₃
  have hv : v ≠ 0 := by
    rintro rfl
    simp only [map_zero] at h0 h1
    linarith
  choose y hy using fun n : ℕ => quadQuartet_exists_lattice_near ((n : ℝ) • v)
  have e0 : ∀ᶠ n : ℕ in atTop, B₀ 0 (y n) / n < c :=
    (quadQuartet_tendsto_div (B₀ 0) r₀ hT₀ v hv y hy).eventually (Iio_mem_nhds h0)
  have e1 : ∀ᶠ n : ℕ in atTop, c < B₁ 0 (y n) / n :=
    (quadQuartet_tendsto_div (B₁ 0) r₁ hT₁ v hv y hy).eventually (Ioi_mem_nhds h1)
  have e2 : ∀ᶠ n : ℕ in atTop, B₂ 0 (y n) / n < c :=
    (quadQuartet_tendsto_div (B₂ 0) r₂ hT₂ v hv y hy).eventually (Iio_mem_nhds h2)
  have e3 : ∀ᶠ n : ℕ in atTop, c < B₃ 0 (y n) / n :=
    (quadQuartet_tendsto_div (B₃ 0) r₃ hT₃ v hv y hy).eventually (Ioi_mem_nhds h3)
  obtain ⟨n, hn0, hn1, hn2, hn3, hnpos⟩ :=
    (e0.and (e1.and (e2.and (e3.and (eventually_gt_atTop 0))))).exists
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hnpos
  rw [div_lt_iff₀ hnR] at hn0 hn2
  rw [lt_div_iff₀ hnR] at hn1 hn3
  have hG : ∀ i, (![g₀, g₁, g₂, g₃] : Fin 4 → ℕ → ℤ × ℤ) i ∈
      rays ω ((![g₀, g₁, g₂, g₃] : Fin 4 → ℕ → ℤ × ℤ) i 0) := by
    intro i
    fin_cases i
    · exact hg₀
    · exact hg₁
    · exact hg₂
    · exact hg₃
  have hB : ∀ i, IsBusemann ω ((![g₀, g₁, g₂, g₃] : Fin 4 → ℕ → ℤ × ℤ) i)
      ((![B₀, B₁, B₂, B₃] : Fin 4 → ℤ × ℤ → ℤ × ℤ → ℝ) i) := by
    intro i
    fin_cases i
    · exact hB₀
    · exact hB₁
    · exact hB₂
    · exact hB₃
  exact PartA.not_busemann_alternate hω hG (by simpa using h012) (by simpa using h023) hB 0 (y n)
    ((n : ℝ) * c) (by simpa [mul_comm] using ⟨hn0, hn1, hn2, hn3⟩)

/-- If the ends of `g₀, g₁, g₂, g₃` are in counterclockwise order `0, 1, 2, 3`, so are those of the
rotated quadruple `g₁, g₂, g₃, g₀`. -/
theorem quadQuartet_endsCCW_rotate {g₀ g₁ g₂ g₃ : ℕ → ℤ × ℤ} (h012 : EndsCCW g₀ g₁ g₂)
    (h023 : EndsCCW g₀ g₂ g₃) : EndsCCW g₁ g₂ g₃ ∧ EndsCCW g₁ g₃ g₀ :=
  ⟨PartB.Transfer.endsCCW_trans_at_cut h012 h023,
    (PartB.Transfer.endsCCW_trans_at_cut (E := g₂) h023.rotate h012.rotate.rotate).rotate.rotate⟩

/-- The four-ray contradiction from a strictly separating vector, in either alternative of the
separation. -/
theorem quadQuartet_false_of_separating {ω : Config} (hω : IsMetricConfig ω)
    {g₀ g₁ g₂ g₃ : ℕ → ℤ × ℤ} (hg₀ : g₀ ∈ rays ω (g₀ 0)) (hg₁ : g₁ ∈ rays ω (g₁ 0))
    (hg₂ : g₂ ∈ rays ω (g₂ 0)) (hg₃ : g₃ ∈ rays ω (g₃ 0))
    (h012 : EndsCCW g₀ g₁ g₂) (h023 : EndsCCW g₀ g₂ g₃)
    {r₀ r₁ r₂ r₃ : Plane →L[ℝ] ℝ} (hl₀ : BusemannLinearTo ω g₀ r₀) (hl₁ : BusemannLinearTo ω g₁ r₁)
    (hl₂ : BusemannLinearTo ω g₂ r₂) (hl₃ : BusemannLinearTo ω g₃ r₃) {v : Plane} {c : ℝ}
    (hvc : (r₀ v < c ∧ r₂ v < c ∧ c < r₁ v ∧ c < r₃ v) ∨
      (r₁ v < c ∧ r₃ v < c ∧ c < r₀ v ∧ c < r₂ v)) : False := by
  rcases hvc with ⟨h0, h2, h1, h3⟩ | ⟨h1, h3, h0, h2⟩
  · exact quadQuartet_false_of_alternating hω hg₀ hg₁ hg₂ hg₃ h012 h023 hl₀ hl₁ hl₂ hl₃ h0 h1 h2 h3
  · obtain ⟨h123, h130⟩ := quadQuartet_endsCCW_rotate h012 h023
    exact quadQuartet_false_of_alternating hω hg₁ hg₂ hg₃ hg₀ h123 h130 hl₁ hl₂ hl₃ hl₀ h1 h2 h3 h0

end AhlbergHoffman.A2.Faces
