/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.DefectX3.EditBound
public import AhlbergHoffman.A2.PartD.Route.FusionLowering
public import AhlbergHoffman.R418.Rayb.Cocycle

/-! # Busemann linearity under a finite edit (X3 S3) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- X3 S3: a geodesic tail has the same asymptotic Busemann slope after a finite edit. -/
theorem busemannLinearTo_tail_of_eqOn {ω ω' : Config} (F : Finset Edge)
    (hF : ∀ e, e ∉ F → ω e = ω' e) {g : ℕ → ℤ × ℤ} {m : ℕ}
    (hg : (fun k => g (m + k)) ∈ rays ω (g m)) {ρ : Plane →L[ℝ] ℝ}
    (hlin : BusemannLinearTo ω' g ρ) :
    BusemannLinearTo ω (fun k => g (m + k)) ρ := by
  obtain ⟨B', hB', hlin⟩ := hlin
  have hBtail : IsBusemann ω' (fun k => g (m + k)) B' :=
    R418.IsBusemann.of_coalesce hB' ⟨m, 0, fun k => by simp only [Nat.zero_add]⟩
  obtain ⟨B, hB⟩ := R418.exists_isBusemann ω hg.2
  let Δ : ℝ := ∑ e ∈ F, |(ω e : ℝ) - ω' e|
  have hswap : (∑ e ∈ F, |(ω' e : ℝ) - ω e|) = Δ := by
    apply Finset.sum_congr rfl
    intro e _
    exact abs_sub_comm _ _
  have hdiff : ∀ x y, |B x y - B' x y| ≤ 2 * Δ := by
    intro x y
    refine le_of_tendsto (((hB x y).sub (hBtail x y)).abs) (Eventually.of_forall fun k => ?_)
    have hx := passageTime_le_add_of_eqOn ω ω' F hF x (g (m + k))
    have hy := passageTime_le_add_of_eqOn ω ω' F hF y (g (m + k))
    have hx' := passageTime_le_add_of_eqOn ω' ω F (fun e he => (hF e he).symm) x (g (m + k))
    have hy' := passageTime_le_add_of_eqOn ω' ω F (fun e he => (hF e he).symm) y (g (m + k))
    rw [hswap] at hx' hy'
    change _ ≤ _ + Δ at hx hy
    rw [abs_le]
    constructor <;> linarith only [hx, hy, hx', hy']
  refine ⟨B, hB, ?_⟩
  have hnorm := Shape.tendsto_norm_toPlane_cofinite
  have hsmall : Tendsto (fun y : ℤ × ℤ => (2 * Δ) / ‖toPlane y‖) cofinite (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnorm
  have hup : Tendsto (fun y : ℤ × ℤ => |B' 0 y - ρ (toPlane y)| / ‖toPlane y‖ +
      (2 * Δ) / ‖toPlane y‖) cofinite (𝓝 0) := by
    simpa only [add_zero] using hlin.add hsmall
  refine squeeze_zero' (Eventually.of_forall fun y => by positivity) ?_ hup
  refine Eventually.of_forall fun y => ?_
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  exact (abs_sub_le (B 0 y) (B' 0 y) (ρ (toPlane y))).trans
    (by linarith only [hdiff 0 y])

end AhlbergHoffman.A2.PartD
