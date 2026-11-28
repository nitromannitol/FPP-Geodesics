module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks.PrimaryGeometry

/-! # Primary wall strips and the nominal endpoint windows

Physical band membership plus
actual wall tracking implies the nominal clock window in `Links.Crossing`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks

open AhlbergHoffman.Strict.R415.Integrator Roads
open LinkCoding.MomentEstimates

theorem TrackedWall.coordinates {φ : Plane ≃L[ℝ] (Fin 2 → ℝ)} {n col offset ρ : ℝ}
    {W : ParametrizedWalk} (hW : TrackedWall φ n col offset ρ W) (u : ℝ) :
    |φ ((1/n) • walkPoint W u) 0 - col| ≤ ρ ∧
      |φ ((1/n) • walkPoint W u) 1 - offset - W.1.2 u| ≤ ρ := by
  have h0 := (norm_le_pi_norm _ 0).trans (hW u)
  have h1 := (norm_le_pi_norm _ 1).trans (hW u)
  simp only [map_sub, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, ite_true, ite_false,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
    smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, Real.norm_eq_abs] at h0 h1
  constructor
  · simpa only [map_smul, Pi.smul_apply, smul_eq_mul] using h0
  · simpa only [map_smul, Pi.smul_apply, smul_eq_mul, sub_sub] using h1

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem primary_wall_bounds (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) (ω : I.Ω)
    (hW : ∀ j : ℤ, TrackedWall (primaryFrame I o) I.n j
      (Gauges.phaseFraction I (Gauges.phase I (Gauges.wallCopy I (primaryWorld o) j) ω))
      ((I.plan.g.s : ℝ) / 500) (Links.wall I (primaryWorld o) j ω)) :
    (∀ (j : ℤ) (u : ℝ),
      |(Links.coordinates I (primaryWorld o) (walkPoint (Links.wall I (primaryWorld o) j ω) u)).1 -
        (j : ℝ) * (1 - (I.plan.g.s : ℝ)^2)| ≤ (I.plan.g.s : ℝ) / 500) ∧
    (∀ (j : ℤ) (row u : ℝ),
      |(Links.coordinates I (primaryWorld o) (walkPoint (Links.wall I (primaryWorld o) j ω) u)).2 - row| ≤
        (I.plan.g.s : ℝ) / 50 →
      |(Links.wall I (primaryWorld o) j ω).1.2 u -
        (Links.wall I (primaryWorld o) j ω).1.2 (Links.center I (primaryWorld o) j row ω)| ≤
          (I.plan.g.s : ℝ) / 25) := by
  have hs : (0 : ℝ) < I.plan.g.s := by exact_mod_cast I.plan.g.s_pos
  have hs1 := geometry_s_lt_real I.plan.g
  have hd := (geometry_d_pos I).le
  constructor
  · intro j u
    have hh := (hW j).coordinates u |>.1
    rw [primary_coordinates]
    change |(1 - (I.plan.g.s : ℝ)^2) * primaryFrame I o _ 0 -
      (j : ℝ) * (1 - (I.plan.g.s : ℝ)^2)| ≤ _
    have he : (1 - (I.plan.g.s : ℝ)^2) * primaryFrame I o ((1 / (I.n : ℝ)) •
        walkPoint (Links.wall I (primaryWorld o) j ω) u) 0 -
        (j : ℝ) * (1 - (I.plan.g.s : ℝ)^2) =
      (1 - (I.plan.g.s : ℝ)^2) * (primaryFrame I o ((1 / (I.n : ℝ)) •
        walkPoint (Links.wall I (primaryWorld o) j ω) u) 0 - j) := by ring
    rw [he, abs_mul, abs_of_nonneg hd]
    have hm := mul_le_mul_of_nonneg_left hh hd
    nlinarith only [hm, sq_nonneg (I.plan.g.s : ℝ), hs.le]
  · intro j row u hb
    obtain ⟨hx, hy⟩ := (hW j).coordinates u
    have hc : (Links.wall I (primaryWorld o) j ω).1.2 (Links.center I (primaryWorld o) j row ω) =
        row - ((I.plan.g.s : ℝ) * j +
          Gauges.phaseFraction I (Gauges.phase I (Gauges.wallCopy I (primaryWorld o) j) ω)) := by
      rw [Links.center, P1.clock_cutParameter, primary_coordinates, primary_displacement I hdiv]
      simp
    rw [hc, primary_coordinates] at *
    change |(I.plan.g.s : ℝ) * primaryFrame I o _ 0 + primaryFrame I o _ 1 - row| ≤ _ at hb
    have h0 := abs_le.mp hx
    have h1 := abs_le.mp hy
    have h2 := abs_le.mp hb
    apply abs_le.mpr
    constructor <;> nlinarith only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, hs.le, hs1]

end AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks
