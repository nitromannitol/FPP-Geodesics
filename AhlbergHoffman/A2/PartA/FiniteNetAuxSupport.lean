/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.ContactAuxGeometry
public import AhlbergHoffman.Infra.Convex.Smooth

/-!
# Finite approximation of the norm by nearby supporting functionals
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartA

theorem exists_slope_in_D_norming (μ : PlaneNorm) {D : Set (Plane →L[ℝ] ℝ)}
    (hext : ∀ p : Plane, μ.1 p = 1 → (supportSet μ p).extremePoints ℝ ⊆ D)
    (z : Plane) (hz : z ≠ 0) : ∃ d ∈ D, d z = μ.1 z := by
  classical
  have hzμ : 0 < μ.1 z := AhlbergHoffman.Convex.pos_of_ne_zero μ.2 hz
  let p : Plane := (μ.1 z)⁻¹ • z
  have hpμ : μ.1 p = 1 := by
    dsimp [p]
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hzμ,
      inv_mul_cancel₀ hzμ.ne']
  have hp0 : p ≠ 0 := by
    intro h
    have := congrArg (fun x : Plane => (μ.1 x)) h
    simp [hpμ] at this
  obtain ⟨ρ, hρ⟩ := AhlbergHoffman.Convex.exists_isSupportAt μ.2 hp0
  have hρs : ρ ∈ supportSet μ p := by
    rw [mem_supportSet]
    refine ⟨(AhlbergHoffman.Convex.IsSupportAt.isSupporting μ.2 hp0 hρ), ?_⟩
    rw [hρ.2, hpμ]
  obtain ⟨d, hd⟩ := (isCompact_supportSet μ p).extremePoints_nonempty ⟨ρ, hρs⟩
  have hdD : d ∈ D := hext p hpμ hd
  have hdmem : d ∈ supportSet μ p := (mem_extremePoints.mp hd).1
  have hdp : d p = 1 := (mem_supportSet.mp hdmem).2
  have hdval : d z = μ.1 z := by
    dsimp [p] at hdp
    rw [map_smul, smul_eq_mul] at hdp
    have : (μ.1 z)⁻¹ * d z = 1 := hdp
    field_simp [hzμ.ne'] at this
    nlinarith
  exact ⟨d, hdD, hdval⟩

theorem exists_slope_approx_of_net (μ : PlaneNorm) {D : Set (Plane →L[ℝ] ℝ)}
    (hext : ∀ p : Plane, μ.1 p = 1 → (supportSet μ p).extremePoints ℝ ⊆ D)
    {S : Finset (Plane →L[ℝ] ℝ)} {ε : ℝ}
    (hnet : ∀ d ∈ D, ∃ s ∈ S, dist d s < ε) :
    ∀ z : Plane, ∃ s ∈ S, μ.1 z - ε * ‖z‖ ≤ s z := by
  intro z
  by_cases hz : z = 0
  · subst z
    have he0 : AhlbergHoffman.Convex.e0 ≠ 0 := by simp [AhlbergHoffman.Convex.e0]
    obtain ⟨d, hdD, -⟩ := exists_slope_in_D_norming μ hext AhlbergHoffman.Convex.e0 he0
    obtain ⟨s, hsS, -⟩ := hnet d hdD
    exact ⟨s, hsS, by simp⟩
  · obtain ⟨d, hdD, hdz⟩ := exists_slope_in_D_norming μ hext z hz
    obtain ⟨s, hsS, hds⟩ := hnet d hdD
    refine ⟨s, hsS, ?_⟩
    have hnorm : ‖d - s‖ < ε := by simpa [dist_eq_norm] using hds
    have hnorm' : ‖s - d‖ < ε := by simpa [norm_sub_rev] using hnorm
    have habs : |(s - d) z| ≤ ε * ‖z‖ := by
      calc
        |(s - d) z| ≤ ‖s - d‖ * ‖z‖ := by
          simpa only [Real.norm_eq_abs] using (s - d).le_opNorm z
        _ ≤ ε * ‖z‖ := mul_le_mul_of_nonneg_right hnorm'.le (norm_nonneg z)
    have hbound : -(ε * ‖z‖) ≤ (s - d) z := (abs_le.mp habs).1
    calc
      μ.1 z - ε * ‖z‖ = d z - ε * ‖z‖ := by rw [hdz]
      _ ≤ d z + (s - d) z := by linarith
      _ = s z := by simp

end AhlbergHoffman.A2.PartA
