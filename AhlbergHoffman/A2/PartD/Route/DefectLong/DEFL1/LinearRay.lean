/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.R418.Rayb.Supporting

/-!
# Linear rays lie eventually in the forward half-plane
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartD

private theorem defl1_pairing_toPlane (n z : ℤ × ℤ) :
    ((n.1 : ℝ) * (toPlane z) 0 + (n.2 : ℝ) * (toPlane z) 1) = ((n.1 * z.1 + n.2 * z.2 : ℤ) : ℝ) := by
  simp [toPlane]

/-- **Linear rays lie eventually in the forward half-plane.** -/
theorem ae_linear_ray_eventually_in_halfPlane_proof (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {r : Plane →L[ℝ] ℝ} {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {n : ℤ × ℤ}
    (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1)
    (t : ℤ × ℤ) :
    ∀ᵐ ω ∂P, ∀ g : ℕ → ℤ × ℤ, IsRay ω g → BusemannLinearTo ω g r →
      ∀ᶠ k in atTop, g k ∈ fwdHalfPlane n t := by
  filter_upwards [R418.rayb_supporting_direction_ae P μ hμ, ae_isMetricConfig P hP]
    with ω hω hmetric g hray hlin
  have hinj : Function.Injective g := R418.isRay_injective_of_pos hmetric.1 hray
  have hdir : dir g ⊆ contactArc μ r := (hω hmetric.1 g r hray hlin).2
  have hg : Tendsto g atTop cofinite := by
    have := hinj.tendsto_cofinite
    rwa [Nat.cofinite_eq_atTop] at this
  have hz : Tendsto (fun k => ‖toPlane (g k)‖) atTop atTop :=
    Shape.tendsto_norm_toPlane_cofinite.comp hg
  let φ : Plane → ℝ := fun u => (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1
  have hφ : Continuous φ := by fun_prop
  have hK : IsCompact (contactArc μ r) := Convex.isCompact_contactArc r
  obtain ⟨c, hc0, hc⟩ := hK.exists_forall_le' (f := φ) hφ.continuousOn (a := 0) hpos
  have hev : ∀ᶠ k in atTop, c / 2 ≤ φ (unitDir (g k)) := by
    by_contra hcon
    have hfr : ∃ᶠ k in atTop, ‖toPlane (g k)‖ > 0 ∧ φ (unitDir (g k)) < c / 2 := by
      have h1 : ∃ᶠ k in atTop, ¬ (c / 2 ≤ φ (unitDir (g k))) := Filter.not_eventually.1 hcon
      refine (h1.and_eventually (hz.eventually_gt_atTop 0)).mono fun k hk => ⟨hk.2, ?_⟩
      exact not_le.1 hk.1
    let S : Set Plane := {x | ‖x‖ = 1 ∧ φ x ≤ c / 2}
    have hS : IsCompact S := by
      have : IsClosed S := (isClosed_eq continuous_norm continuous_const).inter
        (isClosed_le hφ continuous_const)
      exact (isCompact_sphere (0 : Plane) 1).of_isClosed_subset this (fun x hx => by simpa using hx.1)
    have hfrS : ∃ᶠ k in atTop, unitDir (g k) ∈ S := by
      refine hfr.mono fun k hk => ⟨?_, hk.2.le⟩
      simp only [unitDir, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hk.1.ne'
    obtain ⟨a, haS, hacl⟩ := hS.exists_mapClusterPt_of_frequently hfrS
    have hadir : a ∈ dir g := ⟨haS.1, hacl⟩
    have h1 := hc a (hdir hadir)
    have h2 := haS.2
    linarith
  have hmul : ∀ᶠ k in atTop, ‖toPlane (g k)‖ * (c / 2) ≥ (n.1 * t.1 + n.2 * t.2 : ℤ) := by
    filter_upwards [hz.eventually_ge_atTop (((n.1 * t.1 + n.2 * t.2 : ℤ) : ℝ) / (c / 2))] with k hk
    have hc2 : 0 < c / 2 := by linarith
    rwa [div_le_iff₀ hc2] at hk
  filter_upwards [hev, hmul, hz.eventually_gt_atTop 0] with k h1 h2 h3
  have hpair : φ (toPlane (g k)) = ‖toPlane (g k)‖ * φ (unitDir (g k)) := by
    have : toPlane (g k) = ‖toPlane (g k)‖ • unitDir (g k) := by
      simp only [unitDir, smul_smul]
      rw [mul_inv_cancel₀ h3.ne', one_smul]
    conv_lhs => rw [this]
    simp [φ]
    ring
  have h4 : ((n.1 * t.1 + n.2 * t.2 : ℤ) : ℝ) ≤ ((n.1 * (g k).1 + n.2 * (g k).2 : ℤ) : ℝ) := by
    rw [← defl1_pairing_toPlane (n := n) (z := g k)]
    have e1 : ((n.1 * t.1 + n.2 * t.2 : ℤ) : ℝ) ≤ φ (toPlane (g k)) := by
      rw [hpair]
      nlinarith
    exact e1
  exact_mod_cast h4

end AhlbergHoffman.A2.PartD
