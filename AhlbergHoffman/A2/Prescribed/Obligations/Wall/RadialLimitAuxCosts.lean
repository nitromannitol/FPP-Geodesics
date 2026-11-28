/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.RadialLimitAuxGeometry

/-!
# Rounded period starts and their passage times
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- A point behind `c` at an integer number of periods, at Euclidean distance approximately `R`. -/
@[expose] noncomputable def radialPeriodStart (R : ℝ) (c q : ℤ × ℤ) : ℤ × ℤ :=
  c - (⌊‖toPlane q‖⁻¹ * R⌋₊ : ℤ) • q

theorem radialPeriodStart_eq_staircase (R : ℝ) (c : ℤ × ℤ)
    {w : List (ℤ × ℤ)} (hw : IsPeriodWord w) :
    radialPeriodStart R c w.sum =
      staircaseLine c w (-((⌊‖toPlane w.sum‖⁻¹ * R⌋₊ * w.length : ℕ) : ℤ)) := by
  rw [Nat.cast_mul, ← neg_mul, hw.staircaseLine_mul]
  simp only [radialPeriodStart, neg_smul, sub_eq_add_neg]

/-- Rounding the number of periods has vanishing normalized error. -/
theorem radial_period_displacement {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (c : ℕ → ℤ × ℤ) (q : ℤ × ℤ) :
    Tendsto (fun n => (R n)⁻¹ •
      (toPlane (c n) - toPlane (radialPeriodStart (R n) (c n) q)))
      atTop (𝓝 (‖toPlane q‖⁻¹ • toPlane q)) := by
  have h := ((tendsto_nat_floor_mul_div_atTop
    (inv_nonneg.2 (norm_nonneg (toPlane q)))).comp hR).smul_const (toPlane q)
  convert h using 1
  funext n
  rw [radialPeriodStart, R418.toPlane_sub, R418.toPlane_zsmul, sub_sub_cancel,
    smul_smul, Int.cast_natCast, inv_mul_eq_div, div_eq_mul_inv]
  congr 1

/-- Eventual linear bounds can be combined into a single box. -/
theorem radial_common_box {R : ℕ → ℝ} {a b : ℕ → ℤ × ℤ}
    (hR : Tendsto R atTop atTop)
    (ha : ∃ C : ℝ, ∀ᶠ n in atTop, ‖toPlane (a n)‖ ≤ C * R n)
    (hb : ∃ C : ℝ, ∀ᶠ n in atTop, ‖toPlane (b n)‖ ≤ C * R n) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      ‖toPlane (a n)‖ ≤ C * R n ∧ ‖toPlane (b n)‖ ≤ C * R n := by
  obtain ⟨C, hC⟩ := ha
  obtain ⟨D, hD⟩ := hb
  refine ⟨max C D, ?_⟩
  filter_upwards [hC, hD, hR.eventually (eventually_ge_atTop 0)] with n hn hm hRn
  exact ⟨hn.trans (mul_le_mul_of_nonneg_right (le_max_left C D) hRn),
    hm.trans (mul_le_mul_of_nonneg_right (le_max_right C D) hRn)⟩

/-- A convergent rescaled displacement preserves a linear size bound. -/
theorem radial_neighbor_bound {R : ℕ → ℝ} {a b : ℕ → ℤ × ℤ} {v : Plane}
    (hR : Tendsto R atTop atTop)
    (ha : ∃ C : ℝ, ∀ᶠ n in atTop, ‖toPlane (a n)‖ ≤ C * R n)
    (hab : Tendsto (fun n => (R n)⁻¹ • (toPlane (b n) - toPlane (a n))) atTop (𝓝 v)) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ‖toPlane (b n)‖ ≤ C * R n := by
  have hneg : Tendsto (fun n => (R n)⁻¹ • (toPlane (a n) - toPlane (b n)))
      atTop (𝓝 (-v)) := by
    simpa only [← smul_neg, neg_sub] using hab.neg
  obtain ⟨C, hC⟩ := radial_start_bounds hR ha hneg
  exact ⟨C, hC.mono fun _ h => h.1⟩

/-- The three normalized passage times in the radial lower bound. -/
theorem ae_radial_wall_costs (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ (R : ℕ → ℝ) (x p c : ℕ → ℤ × ℤ) (u : Plane),
      Tendsto R atTop atTop →
      (∃ C : ℝ, ∀ n, ‖toPlane (x n)‖ ≤ C * R n) →
      Tendsto (fun n => (R n)⁻¹ • (toPlane (x n) - toPlane (p n))) atTop (𝓝 u) →
      Tendsto (fun n => (R n)⁻¹ • (toPlane (c n) - toPlane (x n))) atTop (𝓝 0) →
      ∀ q : ℤ × ℤ,
        Tendsto (fun n => (passageTime ω (radialPeriodStart (R n) (c n) q) (c n) : ℝ) / R n)
          atTop (𝓝 (μ.1 (‖toPlane q‖⁻¹ • toPlane q))) ∧
        Tendsto (fun n => (passageTime ω (p n) (radialPeriodStart (R n) (c n) q) : ℝ) / R n)
          atTop (𝓝 (μ.1 (u - ‖toPlane q‖⁻¹ • toPlane q))) ∧
        Tendsto (fun n => (passageTime ω (x n) (c n) : ℝ) / R n) atTop (𝓝 0) := by
  filter_upwards [ae_radial_passageTime_tendsto P hP μ hμ] with ω hbox
  intro R x p c u hR hx hp hc q
  have hx' : ∃ C : ℝ, ∀ᶠ n in atTop, ‖toPlane (x n)‖ ≤ C * R n := by
    obtain ⟨C, hC⟩ := hx
    exact ⟨C, Filter.Eventually.of_forall hC⟩
  have hcb := radial_neighbor_bound hR hx' hc
  have hpb : ∃ C : ℝ, ∀ᶠ n in atTop, ‖toPlane (p n)‖ ≤ C * R n := by
    obtain ⟨C, hC⟩ := radial_start_bounds hR hx' hp
    exact ⟨C, hC.mono fun _ h => h.1⟩
  let w := fun n => radialPeriodStart (R n) (c n) q
  have hcw := radial_period_displacement hR c q
  have hwc : Tendsto (fun n => (R n)⁻¹ • (toPlane (w n) - toPlane (c n)))
      atTop (𝓝 (-(‖toPlane q‖⁻¹ • toPlane q))) := by
    simpa only [← smul_neg, neg_sub] using hcw.neg
  have hwb := radial_neighbor_bound hR hcb hwc
  refine ⟨hbox R w c _ hR (radial_common_box hR hwb hcb) hcw, ?_, ?_⟩
  · apply hbox R p w _ hR (radial_common_box hR hpb hwb)
    have h := (hc.add hp).sub hcw
    simp only [zero_add] at h
    convert h using 1
    funext n
    rw [← smul_add, ← smul_sub]
    congr 1
    abel
  · simpa only [map_zero] using hbox R x c 0 hR (radial_common_box hR hx' hcb) hc

end AhlbergHoffman.A2.Prescribed
