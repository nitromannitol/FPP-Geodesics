/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Allrays.Between

/-!
# Theorem `allrays`: slopes at singleton contact arcs

`Allrays.linear_of_between`: in one configuration with positive weights, unique finite geodesics
and the uniform shape estimate, let `S_ρ = {u}` be a singleton, and let `qₙ⁻ → ρ` from below and
`qₙ⁺ → ρ` from above be reference supports whose sector families are available. A ray `g` from the
origin that ends inside the sector of `G_{qₙ⁻}(0), G_{qₙ⁺}(0)` for all large `n` has Busemann
function asymptotic to `ρ`. The contact sectors of `qₙ^±` shrink to `u` (the `geometry` lemma), so the
small-sector estimate (the `squeeze` lemma) applies with arbitrarily small width and `‖qₙ^± - ρ‖ → 0`.
This is pathwise: `ρ` and the sequences may depend on the configuration and on `g`.
-/

@[expose] public section

open Filter Set Metric
open scoped Topology

namespace AhlbergHoffman.R418.Allrays

open Trap Crossing Sector

variable {μ : PlaneNorm} {ω : Config}

/-- **Slope `ρ` for rays trapped by reference pairs converging to a singleton arc.** -/
theorem linear_of_between (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x)
    (hpos : ∀ e : Edge, 0 < ω e) (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    (hshape : UniformShape μ ω) {Q : Set (Plane →L[ℝ] ℝ)} (hQS : ∀ q ∈ Q, IsSupporting μ q)
    {Gs : (Plane →L[ℝ] ℝ) → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hsec : ∀ q ∈ Q, IsSectorFamily μ q ω (Gs q)) {ρ : Plane →L[ℝ] ℝ} {u : Plane}
    (hS : contactArc μ ρ = {u}) {F : Frame} (hH : 0 < inner ℝ F.e₁ u)
    {qm qp : ℕ → Plane →L[ℝ] ℝ} (hqm : ∀ n, qm n ∈ Q) (hqp : ∀ n, qp n ∈ Q)
    (hlm : Tendsto qm atTop (𝓝 ρ)) (hlp : Tendsto qp atTop (𝓝 ρ))
    (hbm : ∀ n, qm n F.e₂ < ρ F.e₂) (hbp : ∀ n, ρ F.e₂ < qp n F.e₂) {g : ℕ → ℤ × ℤ}
    (hg : g ∈ rays ω 0)
    (hin : ∀ᶠ n in atTop, ∀ᶠ k in atTop, InSector F (Gs (qm n) 0) (Gs (qp n) 0) (g k)) :
    BusemannLinearTo ω g ρ := by
  obtain ⟨Bg, hBg⟩ := exists_isBusemann ω hg.2
  refine ⟨Bg, hBg, asympLinearTo_of_bound fun ε hε => ?_⟩
  obtain ⟨C, hC0, hC⟩ := Convex.exists_le_mul_norm μ.1
  set m := F.slope u
  set δ := min (1 / 2) (ε / (24 * (C + ‖ρ‖ + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδC : (C + ‖ρ‖) * (4 * (δ + δ)) ≤ ε / 3 := by
    have h1 : δ ≤ ε / (24 * (C + ‖ρ‖ + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [norm_nonneg ρ]
  -- a neighbourhood of `u` with slopes within `δ` of `m`
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ w, dist w u < r → 0 < inner ℝ F.e₁ w ∧
      |F.slope w - m| < δ := by
    set W : Set Plane := {w | 0 < inner ℝ F.e₁ w} ∩ F.slope ⁻¹' Ioo (m - δ) (m + δ)
    have hWo : IsOpen W :=
      F.continuousOn_slope.isOpen_inter_preimage F.isOpen_halfPlane isOpen_Ioo
    have huW : u ∈ W := ⟨hH, by simp only [mem_preimage, mem_Ioo]; constructor <;> linarith⟩
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hWo u huW
    refine ⟨r, hr, fun w hw => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hsub (mem_ball.2 hw)
    exact ⟨h1, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  have hε15 : 0 < ε / 15 := by positivity
  obtain ⟨n, ⟨hm1, hp1⟩, ⟨hm2, hp2⟩, hn⟩ := (((geometry_singleton hlm hS hr).and
    (geometry_singleton hlp hS hr)).and (((hlm.eventually (ball_mem_nhds ρ hε15)).and
      (hlp.eventually (ball_mem_nhds ρ hε15))).and hin)).exists
  have hsA := hsec _ (hqm n)
  have hsB := hsec _ (hqp n)
  obtain ⟨bA, hbA0, hlinA⟩ := hsA.busemann 0
  obtain ⟨bB, hbB0, hlinB⟩ := hsB.busemann 0
  have hpair : Squeeze.Pair μ ω F m δ (qm n) (qp n) (Gs (qm n)) (Gs (qp n)) bA bB :=
    { supp_α := hQS _ (hqm n)
      supp_β := hQS _ (hqp n)
      memA := hsA.mem
      memB := hsB.mem
      coalA := hsA.coalesce
      coalB := hsB.coalesce
      busA := fun x => IsBusemann.of_coalesce hbA0 (hsA.coalesce 0 x)
      busB := fun x => IsBusemann.of_coalesce hbB0 (hsB.coalesce 0 x)
      linA := hlinA
      linB := hlinB
      arcA := fun w hw => hball w (hm1 w hw)
      arcB := fun w hw => hball w (hp1 w hw)
      lt := (hbm n).trans (hbp n) }
  obtain ⟨K, hK⟩ := Squeeze.squeeze hsmooth hpos hu hshape hpair hδ.le hδ1 hδ hδ1 hC0 hC ρ
    (η := ε / 3) (by positivity)
  refine ⟨K, fun y => (hK g hg Bg hBg hn y).trans ?_⟩
  have hM : max ‖qm n - ρ‖ ‖qp n - ρ‖ ≤ ε / 15 :=
    max_le (by rw [← dist_eq_norm]; exact (mem_ball.1 hm2).le)
      (by rw [← dist_eq_norm]; exact (mem_ball.1 hp2).le)
  have hM0 : 0 ≤ max ‖qm n - ρ‖ ‖qp n - ρ‖ := le_max_of_le_left (norm_nonneg _)
  have h5 : max ‖qm n - ρ‖ ‖qp n - ρ‖ * (1 + 4 * (δ + δ)) ≤ ε / 3 := by
    have : 1 + 4 * (δ + δ) ≤ 5 := by linarith
    nlinarith
  have hcoef : max ‖qm n - ρ‖ ‖qp n - ρ‖ * (1 + 4 * (δ + δ)) + (C + ‖ρ‖) * (4 * (δ + δ)) +
      ε / 3 ≤ ε := by linarith
  have := mul_le_mul_of_nonneg_right hcoef (norm_nonneg (toPlane y))
  linarith

end AhlbergHoffman.R418.Allrays
