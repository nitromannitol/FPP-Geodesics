/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FiniteNetAuxCoordinate
public import AhlbergHoffman.A2.PartF.Stmt.Chart
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Local coordinates and contact directions

Compactness gives local control of contact directions, and of supporting
functionals by their angular coordinates. These are deterministic helpers
for the local arc construction.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF.ChartAux

open PartA

theorem exists_contact_angle_neighborhood {μ : PlaneNorm} {ρ : Slope} {u : Plane}
    (hu : contactArc μ ρ = {u}) (hun : ‖u‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ σ : Slope, dist σ ρ < δ →
      ∀ d ∈ contactArc μ σ, InnerProductGeometry.angle d u < ε := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hun ▸ one_ne_zero)
  have hc : ContinuousAt (fun d : Plane => InnerProductGeometry.angle d u) u :=
    (InnerProductGeometry.continuousAt_angle (x := (u, u)) hu0 hu0).comp (f := fun d : Plane => (d, u))
      (show ContinuousAt (fun d : Plane => (d, u)) u from
        continuousAt_id.prodMk continuousAt_const)
  have ha : InnerProductGeometry.angle u u < ε := by
    rw [InnerProductGeometry.angle_self hu0]
    exact hε
  obtain ⟨η, hη, hηall⟩ := Metric.eventually_nhds_iff.mp (hc.eventually (gt_mem_nhds ha))
  by_contra h
  push Not at h
  have hex : ∀ n : ℕ, ∃ σ : Slope, dist σ ρ < 1 / ((n : ℝ) + 1) ∧
      ∃ d ∈ contactArc μ σ, ε ≤ InnerProductGeometry.angle d u := by
    intro n
    exact h (1 / ((n : ℝ) + 1)) (by positivity)
  choose σ hσ d hd hbad using hex
  have hlim : Tendsto σ atTop (𝓝 ρ) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun n => dist_nonneg) (fun n => (hσ n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have he := Convex.eventually_forall_mem_contactArc_dist_lt_of_eq_singleton
    hlim hu hη
  obtain ⟨n, hn⟩ := he.exists
  exact (not_lt_of_ge (hbad n)) (hηall (hn _ (hd n)))

theorem exists_slopeAngle_neighborhood {μ : PlaneNorm} {q ρ : Slope}
    (hρ : IsSupporting μ ρ)
    {U : Set Slope} (hU : IsOpen U) (hρU : ρ ∈ U) :
    ∃ δ > 0, ∀ σ : Slope, IsSupporting μ σ →
      |slopeAngle q σ - slopeAngle q ρ| < δ → σ ∈ U := by
  have hS := Convex.isCompact_setOf_isSupporting μ.2
  have hc : ContinuousOn (slopeTurn q) {σ : Slope | IsSupporting μ σ} :=
    fun σ hσ => (continuousAt_slopeTurn hσ).continuousWithinAt
  have hbad := hS.diff hU
  have hclosed := (hbad.image_of_continuousOn (hc.mono sdiff_subset)).isClosed
  have hnot : slopeTurn q ρ ∉ slopeTurn q '' ({σ : Slope | IsSupporting μ σ} \ U) := by
    rintro ⟨σ, hσ, he⟩
    have heq := slopeTurn_injective hσ.1 hρ he
    exact hσ.2 (heq ▸ hρU)
  have he : Continuous (fun t : ℝ => Complex.exp ((t - Real.pi) * Complex.I)) := by
    fun_prop
  have heρ := slopeTurn_eq_exp_angle (q := q) hρ
  have hopen := hclosed.isOpen_compl.preimage he
  have hmem : slopeAngle q ρ ∈
      (fun t : ℝ => Complex.exp ((t - Real.pi) * Complex.I)) ⁻¹'
        (slopeTurn q '' ({σ : Slope | IsSupporting μ σ} \ U))ᶜ := by
    change Complex.exp _ ∉ _
    rw [← heρ]
    exact hnot
  obtain ⟨δ, hδ, hall⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hmem)
  refine ⟨δ, hδ, fun σ hσ hdist => ?_⟩
  by_contra hσU
  have heσ := slopeTurn_eq_exp_angle (q := q) hσ
  have hx := hall (show slopeAngle q σ ∈ Metric.ball (slopeAngle q ρ) δ by
    simpa only [Metric.mem_ball, Real.dist_eq] using hdist)
  apply hx
  change Complex.exp _ ∈ _
  rw [← heσ]
  exact mem_image_of_mem _ ⟨hσ, hσU⟩

end AhlbergHoffman.A2.PartF.ChartAux
