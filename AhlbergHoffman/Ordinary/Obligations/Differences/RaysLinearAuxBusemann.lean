/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.PlaneNorm
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Ordinary.Obligations.Differences.NormIncrement
public import AhlbergHoffman.Ordinary.Obligations.Differences.RaysLinearAuxGeometry

/-!
# All simple rays are Busemann-linear: the spatial estimate (7.6)

Source: Part I, Section 7.

Pathwise on the event of the uniform bound (7.4): for an escaping path `g` with Busemann function
`B` and an accumulation direction `u` of `g`, `B(0, y) = Dμ(u) y + o(|y|)` along the lattice.
Along a subsequence of `g` converging in direction to `u`, the uniform bound replaces
`T(0, g_k) - T(y, g_k)` by `μ(g_k) - μ(g_k - y)` up to `ε |y|`, and the norm increment replaces the
latter by `Dμ(u) y` up to `ε |y|`.
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.Ordinary.RaysLinearAux

/-- The limit of a sequence which is frequently within `c` of `a` is within `c` of `a`. -/
theorem abs_sub_le_of_frequently {s : ℕ → ℝ} {L a c : ℝ} (hs : Tendsto s atTop (𝓝 L))
    (hfreq : ∃ᶠ k in atTop, |s k - a| ≤ c) : |L - a| ≤ c := by
  by_contra hlt'
  have hlt := not_le.1 hlt'
  have h1 : Tendsto (fun k => |s k - a|) atTop (𝓝 |L - a|) := (hs.sub_const a).abs
  have h2 : ∀ᶠ k in atTop, c < |s k - a| := h1.eventually (lt_mem_nhds hlt)
  obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually h2).exists
  exact absurd hk1 (not_le.2 hk2)

/-- **The spatial estimate (7.6).** On the event of the uniform bound (7.4), the Busemann function
`B` of an escaping path `g`, based at `0`, is `Dμ(u) y + o(|y|)` for every accumulation direction `u`
of `g`. -/
theorem tendsto_busemann_sub_fderiv {ω : Config} {μ : PlaneNorm}
    (hd : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ (⇑μ.1) x)
    (hdb : ∀ A : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop, ∀ a b z : ℤ × ℤ,
      Shape.supNorm a ≤ A * R → Shape.supNorm b ≤ A * R →
      |(passageTime ω a z : ℝ) - passageTime ω b z - μ.1 (toPlane (z - a)) + μ.1 (toPlane (z - b))|
        ≤ ε * R)
    {g : ℕ → ℤ × ℤ} (hg : Tendsto g atTop cofinite) {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω g B)
    {u : Plane} (hu : u ∈ dir g) :
    Tendsto (fun y : ℤ × ℤ => |B 0 y - fderiv ℝ (⇑μ.1) u (toPlane y)| / ‖toPlane y‖) cofinite
      (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- the uniform bound at `A = 1` and the norm increment
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (hdb 1 (ε / 4) (by linarith))
  obtain ⟨δ, hδ, M, hM2, hM⟩ := abs_norm_sub_norm_sub_fderiv_le μ hd u hu.1 (ε := ε / 4) (by linarith)
  -- far-away lattice points
  have hfar : ∀ᶠ y : ℤ × ℤ in cofinite, max R₀ 1 ≤ Shape.supNorm y := by
    rw [eventually_cofinite]
    refine (Shape.box (max R₀ 1)).finite_toSet.subset fun y hy => Shape.mem_box ?_
    simp only [Set.mem_ofPred_eq, not_le] at hy
    omega
  filter_upwards [hfar] with y hy
  have hR1 : 1 ≤ Shape.supNorm y := le_trans (le_max_right _ _) hy
  have hyne : ‖toPlane y‖ ≠ 0 := by
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp [Shape.supNorm] at hR1
    exact norm_ne_zero_iff.2 (Shape.toPlane_ne_zero hy0)
  have hypos : 0 < ‖toPlane y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hyne)
  have hRy : (Shape.supNorm y : ℝ) ≤ ‖toPlane y‖ := Shape.supNorm_le_norm_toPlane y
  -- the uniform bound at `a = 0`, `b = y`, `R = supNorm y`
  have hsupp0 : Shape.supNorm (0 : ℤ × ℤ) ≤ 1 * Shape.supNorm y := Nat.zero_le _
  -- frequently along the path the increment estimate holds
  have hfreq : ∃ᶠ k in atTop,
      |((passageTime ω 0 (g k) : ℝ) - passageTime ω y (g k)) - fderiv ℝ (⇑μ.1) u (toPlane y)| ≤
        ε / 2 * ‖toPlane y‖ := by
    have hnorm : Tendsto (fun k => ‖toPlane (g k)‖) atTop atTop :=
      Shape.tendsto_norm_toPlane_cofinite.comp hg
    have hcl : ∃ᶠ k in atTop, ‖unitDir (g k) - u‖ ≤ δ :=
      (mapClusterPt_iff_frequently.1 hu.2 (Metric.closedBall u δ)
        (Metric.closedBall_mem_nhds u hδ)).mono fun k hk => by
          simpa [dist_eq_norm] using hk
    refine (hcl.and_eventually (hnorm.eventually_ge_atTop (M * ‖toPlane y‖))).mono ?_
    rintro k ⟨hk1, hk2⟩
    have hinc := hM (toPlane (g k)) (toPlane y) hk2 hk1
    have hbd2 := hR₀ (Shape.supNorm y) (le_trans (le_max_left _ _) hy) 0 y (g k) hsupp0
      (by omega)
    rw [toPlane_sub, toPlane_sub] at hbd2
    have hz0 : toPlane (0 : ℤ × ℤ) = 0 := Shape.toPlane_zero
    rw [hz0, sub_zero] at hbd2
    have hRle : (ε / 4 : ℝ) * (Shape.supNorm y : ℝ) ≤ ε / 4 * ‖toPlane y‖ :=
      mul_le_mul_of_nonneg_left hRy (by linarith)
    set c : ℝ := (passageTime ω 0 (g k) : ℝ) - passageTime ω y (g k) with hc
    set F : ℝ := fderiv ℝ (⇑μ.1) u (toPlane y) with hF
    have e1 : c - F = (c - μ.1 (toPlane (g k)) + μ.1 (toPlane (g k) - toPlane y)) +
        (μ.1 (toPlane (g k)) - μ.1 (toPlane (g k) - toPlane y) - F) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    have hbd3 : |c - μ.1 (toPlane (g k)) + μ.1 (toPlane (g k) - toPlane y)| ≤
        ε / 4 * (Shape.supNorm y : ℝ) := by
      exact hbd2
    have hinc' : |μ.1 (toPlane (g k)) - μ.1 (toPlane (g k) - toPlane y) - F| ≤
        ε / 4 * ‖toPlane y‖ := hinc
    linarith
  have hlim := abs_sub_le_of_frequently (hB 0 y) hfreq
  rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_abs, abs_of_pos hypos, div_lt_iff₀ hypos]
  nlinarith [hlim, hypos]

end AhlbergHoffman.Ordinary.RaysLinearAux
