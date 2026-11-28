/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartB.LateAux.West.NoOvertake.Stair
public import AhlbergHoffman.A2.PartB.LateAux.West.NoOvertake.Arcs
/-!
# Staircases stay in an angular window

Far lattice points of a Bresenham staircase have rotated-frame angle within a prescribed window
around the direction of the staircase.
-/
@[expose] public section
open Filter Complex Real AhlbergHoffman AhlbergHoffman.Planar
namespace AhlbergHoffman.A2.PartB.Late

theorem nrm_le_norm_cc (z : ℤ × ℤ) : (nrm z : ℝ) ≤ ‖cc z‖ := by
  have h1 : (|z.1| : ℝ) ≤ ‖cc z‖ := by
    have := Complex.abs_re_le_norm (cc z)
    simpa [cc] using this
  have h2 : (|z.2| : ℝ) ≤ ‖cc z‖ := by
    have := Complex.abs_im_le_norm (cc z)
    simpa [cc] using this
  unfold nrm
  rcases le_total |z.1| |z.2| with h | h
  · rw [max_eq_right h]; exact_mod_cast h2
  · rw [max_eq_left h]; exact_mod_cast h1

theorem norm_cc_le (z : ℤ × ℤ) : ‖cc z‖ ≤ 2 * (nrm z : ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 : (|z.1| : ℝ) ≤ nrm z := by unfold nrm; exact_mod_cast le_max_left _ _
  have h2 : (|z.2| : ℝ) ≤ nrm z := by unfold nrm; exact_mod_cast le_max_right _ _
  simp only [cc]
  linarith

theorem norm_mul_cc {w : ℂ} (hw : ‖w‖ = 1) (z : ℤ × ℤ) : ‖w * cc z‖ = ‖cc z‖ := by
  rw [norm_mul, hw, one_mul]

theorem bres_zero (σ τ : ℤ) (t : ℝ) (z : ℤ × ℤ) : bres σ τ t z 0 = z := by
  simp [bres]

theorem isUnitStep_of_adj {x y : ℤ × ℤ} (h : squareLattice.Adj x y) : IsUnitStep (y - x) := by
  rw [squareLattice_adj_iff] at h
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only at h
  unfold IsUnitStep
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; ext <;> simp <;> omega
  · right; right; left; ext <;> simp <;> omega
  · right; left; ext <;> simp <;> omega
  · right; right; right; ext <;> simp <;> omega

theorem eventually_le_nrm {f : ℕ → ℤ × ℤ} (hf : Planar.IsRay squareLattice f) (M : ℤ) :
    ∀ᶠ k in atTop, M ≤ nrm (f k) := by
  have hfin : {z : ℤ × ℤ | nrm z < M}.Finite :=
    ((Set.finite_Icc (-M) M).prod (Set.finite_Icc (-M) M)).subset fun z hz => by
      have hz' : nrm z < M := hz
      unfold nrm at hz'
      simp only [abs_eq_max_neg] at hz'
      simp only [Set.mem_prod, Set.mem_Icc]
      omega
  have := hf.tendsto_cofinite hfin.compl_mem_cofinite
  filter_upwards [this] with k hk
  exact not_lt.mp hk

/-- The window of a point in the cone of slope `tan β` around the direction `θ`. -/
theorem window_of_cone {w : ℂ} {θ β : ℝ} (hβ0 : 0 < β) (hθ1 : -π < θ - β) (hθ2 : θ + β ≤ π)
    {v : ℤ × ℤ} (hre : 0 < ((w * rotm θ) * cc v).re)
    (hc : |((w * rotm θ) * cc v).im| ≤ Real.tan β * ((w * rotm θ) * cc v).re) :
    θ - β ≤ psi w v ∧ psi w v ≤ θ + β := by
  have e : (w * rotm θ) * cc v = (w * cc v) * rotm θ := by ring
  rw [e] at hre hc
  exact arg_mem_of_cone hβ0 hθ1 hθ2 hre hc

/-- Far points of a staircase from the origin lie in the cone. -/
theorem far_origin_cone {μ : ℂ} (hμ : ‖μ‖ = 1) {T : ℝ} (hT : 0 < T) {v : ℤ × ℤ} {s : ℝ}
    (hs : 0 ≤ s) {e : ℂ} (he : ‖e‖ ≤ 2) (hv : μ * cc v = (s : ℂ) + e) {n : ℤ}
    (hn : 4 + 2 / T ≤ (n : ℝ)) (hvn : n ≤ nrm v) :
    0 < (μ * cc v).re ∧ |(μ * cc v).im| ≤ T * (μ * cc v).re := by
  have e1 : |e.re| ≤ 2 := (Complex.abs_re_le_norm e).trans he
  have e2 : |e.im| ≤ 2 := (Complex.abs_im_le_norm e).trans he
  have hre : (μ * cc v).re = s + e.re := by rw [hv]; simp
  have him : (μ * cc v).im = e.im := by rw [hv]; simp
  have hnorm : (n : ℝ) ≤ ‖μ * cc v‖ := by
    rw [norm_mul, hμ, one_mul]
    exact (by exact_mod_cast hvn : (n : ℝ) ≤ nrm v).trans (nrm_le_norm_cc v)
  have hle := Complex.norm_le_abs_re_add_abs_im (μ * cc v)
  have h2T : 0 < 2 / T := by positivity
  have hn4 : (4 : ℝ) ≤ n := by linarith
  have hge : (n : ℝ) - 2 ≤ (μ * cc v).re := by
    rw [him] at hle
    have h3 : (n : ℝ) - 2 ≤ |(μ * cc v).re| := by linarith
    have h4 : -2 ≤ (μ * cc v).re := by rw [hre]; linarith [(abs_le.mp e1).1]
    rcases abs_cases (μ * cc v).re with ⟨h5, _⟩ | ⟨h5, _⟩
    · rw [h5] at h3; exact h3
    · rw [h5] at h3; linarith
  have hT2 : 2 / T ≤ (n : ℝ) - 4 := by linarith
  have h5 : 2 ≤ T * ((n : ℝ) - 2) := by
    rw [div_le_iff₀ hT] at hT2
    nlinarith
  refine ⟨by linarith, ?_⟩
  rw [him]
  calc |e.im| ≤ 2 := e2
    _ ≤ T * ((n : ℝ) - 2) := h5
    _ ≤ T * (μ * cc v).re := by gcongr

end AhlbergHoffman.A2.PartB.Late
