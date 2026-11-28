/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.SkeletonBracketAuxAccum
public import AhlbergHoffman.A2.PartA.FiniteNetAuxSupport
public import AhlbergHoffman.A2.Surface.SlopeCCW

/-!
# The skeleton bracket (helpers for `exists_bracket_in_skeleton`)

The bracketing of a convergent sequence of extreme slopes by two skeleton points, stated for the
angle coordinate cut at a skeleton point `c` where the value at `v` exceeds the level `s`, and the
final assembly of `exists_bracket_in_skeleton`.
-/

public section

open Set Filter Topology

namespace AhlbergHoffman.A2.Prescribed

open AhlbergHoffman.A2.PartA

/-- Bracketing in the angle coordinate: along a subsequence, the extreme slopes `ρ k` lie strictly
between two skeleton points whose angles are within `δ` of that of the limit `r`. -/
theorem skelBr_exists_angle_bracket (μ : PlaneNorm) (Q : Set (Plane →L[ℝ] ℝ))
    (hdense : extremeSlopes μ ⊆ closure Q)
    (hend : ∀ p : Plane, μ.1 p = 1 → (supportSet μ p).Nontrivial →
      (supportSet μ p).extremePoints ℝ ⊆ Q)
    {c : Plane →L[ℝ] ℝ} (hc : IsSupporting μ c)
    (ρ : ℕ → Plane →L[ℝ] ℝ) (r : Plane →L[ℝ] ℝ) (hρ : ∀ k, ρ k ∈ extremeSlopes μ)
    (hr : r ∈ extremeSlopes μ) (hlim : Tendsto ρ atTop (𝓝 r)) (hne : ∀ k, ρ k = r → r ∉ Q)
    (hrc : r ≠ c) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < slopeAngle c r)
    (hδ₂ : slopeAngle c r + δ ≤ 2 * Real.pi) :
    ∃ (φ : ℕ → ℕ) (y₁ y₂ : Plane →L[ℝ] ℝ), StrictMono φ ∧ y₁ ∈ Q ∧ y₂ ∈ Q ∧
      slopeAngle c r - δ < slopeAngle c y₁ ∧ slopeAngle c y₁ < slopeAngle c y₂ ∧
      slopeAngle c y₂ < slopeAngle c r + δ ∧
      ∀ k, slopeAngle c y₁ < slopeAngle c (ρ (φ k)) ∧ slopeAngle c (ρ (φ k)) < slopeAngle c y₂ := by
  have hrS : IsSupporting μ r := isSupporting_of_mem_extremeSlopes μ r hr
  have hρS : ∀ k, IsSupporting μ (ρ k) := fun k => isSupporting_of_mem_extremeSlopes μ _ (hρ k)
  set a : ℝ := slopeAngle c r with ha
  have hlimα : Tendsto (fun k => slopeAngle c (ρ k)) atTop (𝓝 a) :=
    (continuousAt_slopeAngle hc hrS hrc).tendsto.comp hlim
  have hevδ : ∀ᶠ k in atTop, a - δ < slopeAngle c (ρ k) ∧ slopeAngle c (ρ k) < a + δ :=
    hlimα.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hbelow : ∀ {t : ℝ}, 0 < t → t < a → ¬ r ∈ Q →
      ∃ y ∈ Q, t < slopeAngle c y ∧ slopeAngle c y < a := fun ht1 ht2 hrQ =>
    skelBr_exists_mem_below μ Q hdense hend hc hr hrQ ht1 ht2
  have hdown : ∃ y₁ ∈ Q, a - δ < slopeAngle c y₁ ∧ slopeAngle c y₁ ≤ a := by
    by_cases hrQ : r ∈ Q
    · exact ⟨r, hrQ, by linarith, le_rfl⟩
    · obtain ⟨y, hy, h1, h2⟩ := hbelow (t := a - δ) (by linarith) (by linarith) hrQ
      exact ⟨y, hy, h1, h2.le⟩
  have hup : ∃ y₂ ∈ Q, a ≤ slopeAngle c y₂ ∧ slopeAngle c y₂ < a + δ := by
    by_cases hrQ : r ∈ Q
    · exact ⟨r, hrQ, le_rfl, by linarith⟩
    · obtain ⟨y, hy, h1, h2⟩ := skelBr_exists_mem_above μ Q hdense hend hc hr hrQ
        (w := a + δ) (by linarith) hδ₂
      exact ⟨y, hy, h1.le, h2⟩
  by_cases hfr : ∃ᶠ k in atTop, ρ k = r
  · -- the sequence equals `r` infinitely often, so `r ∉ Q`
    have hrQ : r ∉ Q := by
      obtain ⟨k, hk⟩ := hfr.exists
      exact hne k hk
    obtain ⟨y₁, hy₁Q, hy₁1, hy₁2⟩ := hbelow (t := a - δ) (by linarith) (by linarith) hrQ
    obtain ⟨y₂, hy₂Q, hy₂1, hy₂2⟩ := skelBr_exists_mem_above μ Q hdense hend hc hr hrQ
      (w := a + δ) (by linarith) hδ₂
    obtain ⟨φ, hφ, hφk⟩ := Filter.extraction_of_frequently_atTop hfr
    exact ⟨φ, y₁, y₂, hφ, hy₁Q, hy₂Q, hy₁1, by linarith, hy₂2,
      fun k => by rw [hφk k]; exact ⟨hy₁2, hy₂1⟩⟩
  · have hevne : ∀ᶠ k in atTop, ρ k ≠ r := Filter.not_frequently.1 hfr
    have hevα : ∀ᶠ k in atTop, slopeAngle c (ρ k) ≠ a :=
      hevne.mono fun k hk h => hk (slopeAngle_injective (hρS k) hrS h)
    by_cases hpos : ∃ᶠ k in atTop, a < slopeAngle c (ρ k)
    · -- the sequence is above `r` infinitely often
      obtain ⟨k₀, hk₀⟩ := (hpos.and_eventually hevδ).exists
      obtain ⟨y₂, hy₂Q, hy₂1, hy₂2⟩ := skelBr_exists_mem_between μ Q hdense hc (hρ k₀)
        (u := a) (w := a + δ) hδ₂ hk₀.1 hk₀.2.2
      obtain ⟨y₁, hy₁Q, hy₁1, hy₁2⟩ := hdown
      have hfr2 : ∃ᶠ k in atTop, a < slopeAngle c (ρ k) ∧ slopeAngle c (ρ k) < slopeAngle c y₂ :=
        hpos.and_eventually (hlimα.eventually (gt_mem_nhds hy₂1))
      obtain ⟨φ, hφ, hφk⟩ := Filter.extraction_of_frequently_atTop hfr2
      exact ⟨φ, y₁, y₂, hφ, hy₁Q, hy₂Q, hy₁1, by linarith, hy₂2,
        fun k => ⟨by linarith [(hφk k).1], (hφk k).2⟩⟩
    · -- otherwise the sequence is below `r` infinitely often
      have hneg : ∃ᶠ k in atTop, slopeAngle c (ρ k) < a :=
        (((Filter.not_frequently.1 hpos).and hevα).mono fun k hk =>
          lt_of_le_of_ne (not_lt.1 hk.1) hk.2).frequently
      obtain ⟨k₀, hk₀⟩ := (hneg.and_eventually hevδ).exists
      have ha2 : a ≤ 2 * Real.pi := by linarith
      obtain ⟨y₁, hy₁Q, hy₁1, hy₁2⟩ := skelBr_exists_mem_between μ Q hdense hc (hρ k₀)
        (u := a - δ) (w := a) ha2 hk₀.2.1 hk₀.1
      obtain ⟨y₂, hy₂Q, hy₂1, hy₂2⟩ := hup
      have hfr2 : ∃ᶠ k in atTop, slopeAngle c y₁ < slopeAngle c (ρ k) ∧ slopeAngle c (ρ k) < a :=
        (hneg.and_eventually (hlimα.eventually (lt_mem_nhds hy₁2))).mono fun k hk => ⟨hk.2, hk.1⟩
      obtain ⟨φ, hφ, hφk⟩ := Filter.extraction_of_frequently_atTop hfr2
      exact ⟨φ, y₁, y₂, hφ, hy₁Q, hy₂Q, hy₁1, by linarith, hy₂2,
        fun k => ⟨(hφk k).1, by linarith [(hφk k).2]⟩⟩

/-- **Bracketing a convergent sequence of extreme slopes by the skeleton** (the content of
`exists_bracket_in_skeleton`). -/
theorem skelBr_exists_bracket (μ : PlaneNorm) (Q : Set (Plane →L[ℝ] ℝ))
    (hQ : Q ⊆ extremeSlopes μ) (hdense : extremeSlopes μ ⊆ closure Q)
    (hend : ∀ p : Plane, μ.1 p = 1 → (supportSet μ p).Nontrivial →
      (supportSet μ p).extremePoints ℝ ⊆ Q)
    (ρ : ℕ → Plane →L[ℝ] ℝ) (r : Plane →L[ℝ] ℝ) (hρ : ∀ k, ρ k ∈ extremeSlopes μ)
    (hr : r ∈ extremeSlopes μ) (hlim : Tendsto ρ atTop (𝓝 r)) (hne : ∀ k, ρ k = r → r ∉ Q)
    (v : Plane) (s : ℝ) (hrs : r v < s) (hsμ : s < μ.1 v) :
    ∃ (φ : ℕ → ℕ) (q₁ q₂ q₃ : Plane →L[ℝ] ℝ), StrictMono φ ∧ q₁ ∈ Q ∧ q₂ ∈ Q ∧ q₃ ∈ Q ∧
      q₁ v < s ∧ q₂ v < s ∧ s < q₃ v ∧ SlopeCCW q₁ q₂ q₃ ∧ ∀ k, SlopeCCW q₁ (ρ (φ k)) q₂ := by
  have hrS : IsSupporting μ r := isSupporting_of_mem_extremeSlopes μ r hr
  -- the vector `v` is nonzero
  have hv : v ≠ 0 := by
    rintro rfl
    have h0 : μ.1 0 = 0 := map_zero _
    have h1 : r 0 = 0 := map_zero r
    linarith
  -- an extreme slope norming `v`, and a skeleton point `q₃` above the level `s` at `v`
  obtain ⟨e, heE, hev⟩ := exists_slope_in_D_norming μ (D := extremeSlopes μ)
    (fun p hp => extremePoints_supportSet_subset μ p hp) v hv
  have hse : s < e v := by rw [hev]; exact hsμ
  have hU : {x : Plane →L[ℝ] ℝ | s < x v} ∈ 𝓝 e :=
    (isOpen_lt continuous_const (ContinuousLinearMap.apply ℝ ℝ v).continuous).mem_nhds hse
  obtain ⟨q₃, hq₃U, hq₃Q⟩ := mem_closure_iff_nhds.1 (hdense heE) _ hU
  have hq₃v : s < q₃ v := hq₃U
  have hcS : IsSupporting μ q₃ := isSupporting_of_mem_extremeSlopes μ q₃ (hQ hq₃Q)
  have hrc : r ≠ q₃ := by
    rintro rfl
    linarith
  -- the angle coordinate cut at `q₃`
  set a : ℝ := slopeAngle q₃ r with ha
  have ha0 : 0 < a := (slopeAngle_mem (q := q₃) hrS).1
  have ha2 : a < 2 * Real.pi := slopeAngle_ne_two_pi hcS hrS hrc
  obtain ⟨δ₀, hδ₀, hnhds⟩ := skelBr_exists_angle_nhds μ q₃ hrS v hrs
  set δ : ℝ := min δ₀ (min (a / 2) ((2 * Real.pi - a) / 2)) with hδ
  have hδpos : 0 < δ := lt_min hδ₀ (lt_min (by linarith) (by linarith))
  have hδ0 : δ ≤ δ₀ := min_le_left _ _
  have hδ1 : δ ≤ a / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ (2 * Real.pi - a) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨φ, y₁, y₂, hφ, hy₁Q, hy₂Q, h1, h12, h2, hk⟩ :=
    skelBr_exists_angle_bracket μ Q hdense hend hcS ρ r hρ hr hlim hne hrc hδpos
      (by linarith) (by linarith)
  have hy₁S : IsSupporting μ y₁ := isSupporting_of_mem_extremeSlopes μ y₁ (hQ hy₁Q)
  have hy₂S : IsSupporting μ y₂ := isSupporting_of_mem_extremeSlopes μ y₂ (hQ hy₂Q)
  have hαc : slopeAngle q₃ q₃ = 2 * Real.pi := (slopeAngle_eq_two_pi_iff hcS hcS).2 rfl
  refine ⟨φ, y₁, y₂, q₃, hφ, hy₁Q, hy₂Q, hq₃Q, ?_, ?_, hq₃v, ?_, fun k => ?_⟩
  · refine hnhds y₁ hy₁S (abs_lt.2 ⟨by linarith, ?_⟩)
    linarith
  · refine hnhds y₂ hy₂S (abs_lt.2 ⟨by linarith, ?_⟩)
    linarith
  · exact skelBr_slopeCCW_of_lt (c := q₃) hy₁S hy₂S hcS h12 (by rw [hαc]; linarith)
  · exact skelBr_slopeCCW_of_lt (c := q₃) hy₁S (isSupporting_of_mem_extremeSlopes μ _ (hρ _))
      hy₂S (hk k).1 (hk k).2

end AhlbergHoffman.A2.Prescribed
