/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ZeroAreaCornerAuxGeometry
public import AhlbergHoffman.A2.EndBoundary.Obligations.Directions.BoxUniform
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.LinearExtreme

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- Every dual form is bounded in absolute value by the shape norm. -/
theorem cornerArea_abs_dual {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ}
    (hr : r ∈ dualBall μ) (v : Plane) : |r v| ≤ μ.1 v := by
  have hn := hr (-v)
  rw [map_neg, map_neg_eq_map] at hn
  exact abs_le.mpr ⟨by linarith only [hn], hr v⟩

/-- All supports touching `u` have the same chord value up to a bounded rounding error. -/
theorem cornerArea_linear_error {μ : PlaneNorm} {u : Plane} {a : ℤ × ℤ}
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1))
    (β t : ℝ) (hc : toPlane a + β • toPlane (rotZ a) = t • u)
    {r : Plane →L[ℝ] ℝ} (hr : r ∈ dualBall μ) (hu : r u = μ.1 u) (x : ℤ × ℤ) :
    |r (toPlane x - toPlane (columnProj a β x)) - (dotZ a x : ℝ) * t * μ.1 u| ≤
      μ.1 (toPlane (rotZ a)) := by
  have he : r (toPlane x - toPlane (columnProj a β x)) - (dotZ a x : ℝ) * t * μ.1 u =
      -(β * (dotZ a x : ℝ) - (⌊β * (dotZ a x : ℝ)⌋ : ℝ)) * r (toPlane (rotZ a)) := by
    rw [cornerArea_chord_error ha, hc, map_sub, map_smul, map_smul, map_smul, hu]
    simp only [smul_eq_mul]
    ring
  have h0 := Int.floor_le (β * (dotZ a x : ℝ))
  have h1 := Int.lt_floor_add_one (β * (dotZ a x : ℝ))
  have hd : |β * (dotZ a x : ℝ) - (⌊β * (dotZ a x : ℝ)⌋ : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr h0)]
    linarith only [h1]
  rw [he, abs_mul, abs_neg]
  calc _ ≤ 1 * μ.1 (toPlane (rotZ a)) :=
      mul_le_mul hd (cornerArea_abs_dual hr _) (abs_nonneg _) (by positivity)
    _ = _ := one_mul _

/-- A uniform little-oh bound for the numerator implies the normalized ENNReal limit. -/
theorem cornerArea_div_tendsto (Z : ℕ → ENNReal)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Z N ≤ ENNReal.ofReal (2 * ε * N)) :
    Tendsto (fun N : ℕ => Z N / N) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases ht : ε = ⊤
  · subst ε
    exact Eventually.of_forall fun _ => le_top
  have hp : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' ht
  filter_upwards [h (ε.toReal / 2) (half_pos hp), eventually_ge_atTop 1] with N hN hpos
  have hN0 : (N : ENNReal) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  apply (ENNReal.div_le_iff hN0 (ENNReal.natCast_ne_top N)).mpr
  calc Z N ≤ ENNReal.ofReal (2 * (ε.toReal / 2) * N) := hN
    _ = ε * N := by
      have heq : 2 * (ε.toReal / 2) * N = ε.toReal * N := by ring
      rw [heq, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ht,
        ENNReal.ofReal_natCast]

/-- The box-uniform estimate gives the strip condition for a collection directed to `u`. -/
theorem cornerArea_strip (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hHB : IsEndCollection P H B)
    (u : Plane) (hd : ∀ᵐ ω ∂P, ∀ i, dir (H i ω 0) = {u})
    (a : ℤ × ℤ) (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1))
    (β : ℝ) (hβ : |β| ≤ 1) (t : ℝ)
    (hc : toPlane a + β • toPlane (rotZ a) = t • u) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => (⨆ x ∈ squarePerimeter a N,
      busemannRange (fun i => B i ω) (columnProj a β x) x) / (N : ENNReal)) atTop (𝓝 0) := by
  filter_upwards [ae_rays_busemann_box_uniform P hP μ hμ,
    Prescribed.ae_rays_busemannLinear_extreme P hP μ hμ, hHB.2.2.1, hd]
    with ω hunif hlin hrep hdir
  apply cornerArea_div_tendsto
  intro ε hε
  let C : ℝ := μ.1 (toPlane (rotZ a))
  have hε2 : 0 < ε / 2 := half_pos hε
  filter_upwards [hunif 3 (ε / 2) hε2, eventually_ge_atTop ⌈2 * C / ε⌉₊]
    with N hN hNC
  have hCN : 2 * C ≤ ε * N := by
    have hn : 2 * C / ε ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hNC)
    have hh := (div_le_iff₀ hε).mp hn
    linarith only [hh]
  refine iSup₂_le fun x hx => iSup₂_le fun i j => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨r, hr, hrlin, hrdir⟩ := hlin 0 (H i ω 0) ((hrep i).1.mem_rays 0)
  obtain ⟨s, hs, hslin, hsdir⟩ := hlin 0 (H j ω 0) ((hrep j).1.mem_rays 0)
  have hru : r u = μ.1 u := (hrdir (by rw [hdir i]; exact mem_singleton u)).2.symm
  have hsu : s u = μ.1 u := (hsdir (by rw [hdir j]; exact mem_singleton u)).2.symm
  have hrB : r ∈ dualBall μ := extremePoints_subset hr
  have hsB : s ∈ dualBall μ := extremePoints_subset hs
  have heR := cornerArea_linear_error ha β t hc hrB hru x
  have heS := cornerArea_linear_error ha β t hc hsB hsu x
  obtain ⟨hbox, hproj⟩ := cornerArea_box ha hβ hx
  have hBi := hN 0 (H i ω 0) ((hrep i).1.mem_rays 0) (B i ω) (hrep i).2
    r hrlin (columnProj a β x) x hproj hbox
  have hBj := hN 0 (H j ω 0) ((hrep j).1.mem_rays 0) (B j ω) (hrep j).2
    s hslin (columnProj a β x) x hproj hbox
  obtain ⟨hi₁, hi₂⟩ := abs_le.mp hBi
  obtain ⟨hj₁, hj₂⟩ := abs_le.mp hBj
  obtain ⟨hr₁, hr₂⟩ := abs_le.mp heR
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp heS
  change 2 * μ.1 (toPlane (rotZ a)) ≤ ε * N at hCN
  linarith only [hi₂, hj₁, hr₂, hs₁, hCN]

end AhlbergHoffman.A2.EndBoundary
