/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.BoxShapeSequences
public import AhlbergHoffman.R418.Basic.Plane
public import AhlbergHoffman.Infra.Convex.Basic

/-!
# Moving endpoints for the radial limit

Tail versions of the box estimate and the upper bound in the radial argument.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- Convergence of a rescaled vector gives an eventual linear size bound. -/
theorem radial_eventually_norm_le {R : ℕ → ℝ} {a : ℕ → Plane} {v : Plane}
    (hR : Tendsto R atTop atTop)
    (ha : Tendsto (fun n => (R n)⁻¹ • a n) atTop (𝓝 v)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ‖a n‖ ≤ C * R n := by
  refine ⟨‖v‖ + 1, by positivity, ?_⟩
  have hb := ha.norm.eventually (gt_mem_nhds (lt_add_one ‖v‖))
  filter_upwards [hb, hR.eventually (eventually_gt_atTop 0)] with n hn hRn
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hRn, inv_mul_eq_div] at hn
  exact (div_le_iff₀ hRn).1 hn.le

/-- The box estimate holds for endpoint bounds that hold only eventually. -/
theorem ae_radial_box_error (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ (R : ℕ → ℝ) (C : ℝ) (a b : ℕ → ℤ × ℤ),
      Tendsto R atTop atTop →
      (∀ᶠ n in atTop, ‖toPlane (a n)‖ ≤ C * R n) →
      (∀ᶠ n in atTop, ‖toPlane (b n)‖ ≤ C * R n) →
      Tendsto (fun n => ((passageTime ω (a n) (b n) : ℝ) -
        μ.1 (toPlane (b n - a n))) / R n) atTop (𝓝 0) := by
  filter_upwards [ae_passageTime_sub_norm_tendsto P hP μ hμ] with ω hbox
  intro R C a b hR ha hb
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.and hb)
  apply (tendsto_add_atTop_iff_nat N).1
  exact hbox (fun n => R (n + N)) C (fun n => a (n + N)) (fun n => b (n + N))
    (hR.comp (tendsto_add_atTop_nat N))
    (fun n => (hN (n + N) (Nat.le_add_left N n)).1)
    (fun n => (hN (n + N) (Nat.le_add_left N n)).2)

/-- Passage times converge after rescaling when the endpoints stay in a linear box
and their rescaled displacement converges. Endpoints may depend on the configuration. -/
theorem ae_radial_passageTime_tendsto (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ (R : ℕ → ℝ) (a b : ℕ → ℤ × ℤ) (v : Plane),
      Tendsto R atTop atTop →
      (∃ C : ℝ, ∀ᶠ n in atTop,
        ‖toPlane (a n)‖ ≤ C * R n ∧ ‖toPlane (b n)‖ ≤ C * R n) →
      Tendsto (fun n => (R n)⁻¹ • (toPlane (b n) - toPlane (a n))) atTop (𝓝 v) →
      Tendsto (fun n => (passageTime ω (a n) (b n) : ℝ) / R n) atTop (𝓝 (μ.1 v)) := by
  filter_upwards [ae_radial_box_error P hP μ hμ] with ω hbox
  intro R a b v hR hbounds hv
  obtain ⟨C, hC⟩ := hbounds
  have he := hbox R C a b hR (hC.mono fun _ h => h.1) (hC.mono fun _ h => h.2)
  have hn := ((Convex.continuous_seminorm μ.1).tendsto v).comp hv
  have hpos := hR.eventually (eventually_gt_atTop 0)
  have hn' : Tendsto (fun n => μ.1 (toPlane (b n - a n)) / R n) atTop (𝓝 (μ.1 v)) := by
    apply hn.congr'
    filter_upwards [hpos] with n hRn
    change μ.1 ((R n)⁻¹ • (toPlane (b n) - toPlane (a n))) = _
    rw [R418.toPlane_sub, map_smul_eq_mul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hRn, inv_mul_eq_div]
  have ht := he.add hn'
  simp only [zero_add] at ht
  convert ht using 1
  funext n
  ring

/-- The starting points in the radial statement stay in a common linear box. -/
theorem radial_start_bounds {R : ℕ → ℝ} {x p : ℕ → ℤ × ℤ} {u : Plane}
    (hR : Tendsto R atTop atTop)
    (hx : ∃ C : ℝ, ∀ᶠ n in atTop, ‖toPlane (x n)‖ ≤ C * R n)
    (hp : Tendsto (fun n => (R n)⁻¹ • (toPlane (x n) - toPlane (p n))) atTop (𝓝 u)) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      ‖toPlane (p n)‖ ≤ C * R n ∧ ‖toPlane (x n)‖ ≤ C * R n := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨D, hD, hd⟩ := radial_eventually_norm_le hR hp
  refine ⟨max C 0 + D, ?_⟩
  filter_upwards [hC, hd, hR.eventually (eventually_gt_atTop 0)] with n hn hdn hRn
  have hx' : ‖toPlane (x n)‖ ≤ max C 0 * R n :=
    hn.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hRn.le)
  constructor
  · calc
      ‖toPlane (p n)‖ = ‖toPlane (x n) - (toPlane (x n) - toPlane (p n))‖ := by
        congr 1; abel
      _ ≤ ‖toPlane (x n)‖ + ‖toPlane (x n) - toPlane (p n)‖ := norm_sub_le _ _
      _ ≤ (max C 0 + D) * R n := by linarith only [hx', hdn]
  · exact hx'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) hRn.le)

/-- The upper bound of the radial argument, uniformly over all choices of distant terminals. -/
theorem ae_radial_upper_bound (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ (R : ℕ → ℝ) (x p z : ℕ → ℤ × ℤ) (u : Plane),
      Tendsto R atTop atTop →
      (∃ C : ℝ, ∀ n, ‖toPlane (x n)‖ ≤ C * R n) →
      Tendsto (fun n => (R n)⁻¹ • (toPlane (x n) - toPlane (p n))) atTop (𝓝 u) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ((passageTime ω (p n) (z n) : ℝ) - passageTime ω (x n) (z n)) / R n < μ.1 u + ε := by
  filter_upwards [ae_radial_passageTime_tendsto P hP μ hμ] with ω hbox
  intro R x p z u hR hx hp ε hε
  have hx' : ∃ C : ℝ, ∀ᶠ n in atTop, ‖toPlane (x n)‖ ≤ C * R n := by
    obtain ⟨C, hC⟩ := hx
    exact ⟨C, Filter.Eventually.of_forall hC⟩
  have ht := hbox R p x u hR (radial_start_bounds hR hx' hp) hp
  filter_upwards [ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)),
    hR.eventually (eventually_gt_atTop 0)] with n hn hRn
  have htri : (passageTime ω (p n) (z n) : ℝ) ≤
      passageTime ω (p n) (x n) + passageTime ω (x n) (z n) := by
    exact_mod_cast Shape.passageTime_triangle ω (p n) (x n) (z n)
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith only [htri]) hRn.le) hn

end AhlbergHoffman.A2.Prescribed
