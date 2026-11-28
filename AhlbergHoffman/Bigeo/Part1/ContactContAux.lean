/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.PlaneNorm

/-!
# Continuity of a singleton contact arc

Quantified (epsilon-delta) form of the upper semicontinuity of contact arcs when the limiting arc is a
single point.
-/

@[expose] public section

open Filter Topology

namespace AhlbergHoffman.Bigeo.Part1

theorem contactArc_singleton_eps (μ : PlaneNorm) (ρ : Plane →L[ℝ] ℝ) (u : Plane)
    (hu : contactArc μ ρ = {u}) :
    ∀ ε > 0, ∃ δ > 0, ∀ ρ' : Plane →L[ℝ] ℝ, ‖ρ' - ρ‖ < δ →
      ∀ v ∈ contactArc μ ρ', ‖v - u‖ < ε := by
  intro ε hε
  by_contra hcon
  push Not at hcon
  choose ρn hρn hv using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have hlim : Tendsto ρn atTop (𝓝 ρ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => (hρn n).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hS : AhlbergHoffman.Convex.contactArc μ.1 ρ = {u} := hu
  have := AhlbergHoffman.Convex.eventually_forall_mem_contactArc_dist_lt_of_eq_singleton
    (μ := μ.1) hlim hS hε
  obtain ⟨n, hn⟩ := this.exists
  obtain ⟨v, hv1, hv2⟩ := hv n
  have := hn v hv1
  rw [dist_eq_norm] at this
  exact absurd this (not_lt.2 hv2)

end AhlbergHoffman.Bigeo.Part1
