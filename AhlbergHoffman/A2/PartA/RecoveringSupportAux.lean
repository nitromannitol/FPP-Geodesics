/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.R418.Rayb.Supporting
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.IsSupporting

/-!
# Supporting slopes of calibrated rays

For a dominated additive cocycle with a linear asymptote, calibration along an escaping ray and the
shape estimate give a supporting functional and place every accumulation direction of that ray in its
contact arc.
-/

@[expose] public section

open Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartA

/-- A dominated cocycle with a linear asymptote has a supporting asymptote along every calibrated ray. -/
theorem isSupporting_contactArc_of_calibratedCocycleRay (μ : PlaneNorm) {ω : Config}
    (hω : IsMetricConfig ω)
    (hshape : Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| /
      ‖toPlane z‖) cofinite (𝓝 0))
    {b : ℤ × ℤ → ℤ × ℤ → ℝ} (hcoc : IsCocycle b) (hdom : IsDominated ω b)
    {R : Plane →L[ℝ] ℝ}
    (hR : Tendsto (fun z : ℤ × ℤ => |b 0 z - R (toPlane z)| / ‖toPlane z‖) cofinite
      (𝓝 0))
    {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω (g 0))
    (hcal : ∀ i j, i ≤ j → b (g i) (g j) = (passageTime ω (g i) (g j) : ℝ)) :
    IsSupporting μ R ∧ dir g ⊆ contactArc μ R := by
  have hesc := AhlbergHoffman.R418.tendsto_norm_toPlane_cofinite
  have hpos : ∀ᶠ z : ℤ × ℤ in cofinite, 0 < ‖toPlane z‖ :=
    hesc.eventually_gt_atTop 0
  have hRμ : ∀ q : Plane, R q ≤ μ.1 q := by
    refine AhlbergHoffman.R418.le_of_lattice_asymptotics μ R fun ε hε => ?_
    have hδ : 0 < ε / 2 := by positivity
    filter_upwards [hpos, hshape.eventually (gt_mem_nhds hδ),
      hR.eventually (gt_mem_nhds hδ)] with z hz hs hr
    have hs' : (passageTime ω 0 z : ℝ) ≤ μ.1 (toPlane z) + ε / 2 * ‖toPlane z‖ := by
      have := (div_lt_iff₀ hz).1 hs
      linarith [abs_le.mp this.le]
    have hr' : R (toPlane z) - ε / 2 * ‖toPlane z‖ ≤ b 0 z := by
      have := (div_lt_iff₀ hz).1 hr
      linarith [abs_le.mp this.le]
    have hd := hdom 0 z
    have hd' : b 0 z ≤ (passageTime ω 0 z : ℝ) := (abs_le.mp hd).2
    linarith
  have hgRay : IsRay ω g := hg.2
  have hinj : Function.Injective g :=
    AhlbergHoffman.R418.isRay_injective_of_pos hω.1 hgRay
  have hgEscape : Tendsto g atTop cofinite := by
    have h := hinj.tendsto_cofinite
    rwa [Nat.cofinite_eq_atTop] at h
  have hz : Tendsto (fun n => ‖toPlane (g n)‖) atTop atTop := hesc.comp hgEscape
  have hs : Tendsto (fun n => |(passageTime ω 0 (g n) : ℝ) - μ.1 (toPlane (g n))| /
      ‖toPlane (g n)‖) atTop (𝓝 0) := hshape.comp hgEscape
  have hr : Tendsto (fun n => |b 0 (g n) - R (toPlane (g n))| / ‖toPlane (g n)‖)
      atTop (𝓝 0) := hR.comp hgEscape
  let C : ℝ := (passageTime ω 0 (g 0) : ℝ) - b 0 (g 0)
  have hCn : Tendsto (fun n => C / ‖toPlane (g n)‖) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hz
  have hroot (n : ℕ) : b 0 (g n) = b 0 (g 0) + (passageTime ω (g 0) (g n) : ℝ) := by
    rw [hcoc 0 (g 0) (g n), hcal 0 n (Nat.zero_le n)]
  have hlim : Tendsto (fun n => (μ.1 (toPlane (g n)) - R (toPlane (g n))) /
      ‖toPlane (g n)‖) atTop (𝓝 0) := by
    have hup : Tendsto (fun n =>
        |(passageTime ω 0 (g n) : ℝ) - μ.1 (toPlane (g n))| / ‖toPlane (g n)‖ +
        C / ‖toPlane (g n)‖ +
        |b 0 (g n) - R (toPlane (g n))| / ‖toPlane (g n)‖) atTop (𝓝 0) := by
      simpa using (hs.add hCn).add hr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun n =>
        div_nonneg (sub_nonneg.mpr (hRμ (toPlane (g n)))) (norm_nonneg _)) ?_
    filter_upwards [hz.eventually_gt_atTop 0] with n hn
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hn.le
    have htri : (passageTime ω 0 (g n) : ℝ) ≤
        passageTime ω 0 (g 0) + passageTime ω (g 0) (g n) := by
      exact_mod_cast AhlbergHoffman.Shape.passageTime_triangle ω 0 (g 0) (g n)
    have htriCal : (passageTime ω 0 (g n) : ℝ) - b 0 (g n) ≤ C := by
      rw [hroot n]
      dsimp [C]
      linarith
    have hT := neg_abs_le ((passageTime ω 0 (g n) : ℝ) - μ.1 (toPlane (g n)))
    have hb := le_abs_self (b 0 (g n) - R (toPlane (g n)))
    linarith
  have H := AhlbergHoffman.Convex.isSupporting_of_tendsto
    (μ := μ.1) (ρ := R) μ.2 hRμ hz hlim
  exact ⟨H.1, fun u hu => H.2 u hu.2⟩

end AhlbergHoffman.A2.PartA
