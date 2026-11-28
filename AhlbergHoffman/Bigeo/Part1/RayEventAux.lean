/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Trap.Shift
public import AhlbergHoffman.R418.Basic.Extension
public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Bigeo.Core.Paths

/-!
# Helpers for the ray event: invariant events and directions measured from the start

* `exists_invariant_event`: an almost-sure property holds on a Borel shift-invariant event of probability one.
* `dir_add_const`, `dirFrom_eq_dir`: for an escaping path, `Dir(g)` measured from `g₀` equals `dir g`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.Bigeo.Part1

/-- An almost-sure property holds on a Borel shift-invariant event of probability one. -/
theorem exists_invariant_event {P : Measure Config} [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    {p : Config → Prop} (h : ∀ᵐ ω ∂P, p ω) :
    ∃ Ω' : Set Config, MeasurableSet Ω' ∧ P Ω' = 1 ∧ (∀ v : ℤ × ℤ, R418.envAct v ⁻¹' Ω' = Ω') ∧
      ∀ ω ∈ Ω', p ω := by
  have hE := R418.isStationaryExtension_self_of_assumptionA1 hP
  obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hmp := hE.measurePreserving_act
  refine ⟨⋂ v : ℤ × ℤ, R418.envAct v ⁻¹' Nᶜ, ?_, ?_, ?_, ?_⟩
  · exact MeasurableSet.iInter fun v => (hmp v).measurable hNm.compl
  · rw [← prob_compl_eq_zero_iff (MeasurableSet.iInter fun v => (hmp v).measurable hNm.compl)]
    rw [compl_iInter]
    refine measure_iUnion_null fun v => ?_
    rw [← preimage_compl, compl_compl]
    rw [(hmp v).measure_preimage hNm.nullMeasurableSet]
    exact hN0
  · intro v
    ext ω
    simp only [mem_preimage, mem_iInter]
    constructor
    · intro hw u
      have := hw (u - v)
      rwa [← hE.act_add, sub_add_cancel] at this
    · intro hw w
      rw [← hE.act_add]
      exact hw _
  · intro ω hω
    have := mem_iInter.1 hω 0
    rw [mem_preimage, hE.act_zero] at this
    by_contra hp
    exact this (hsub hp)

/-- Transfer of cluster points between sequences at distance tending to zero. -/
theorem mapClusterPt_of_tendsto_sub {f h : ℕ → Plane} {u : Plane}
    (hc : MapClusterPt u atTop h) (hd : Tendsto (fun k => ‖f k - h k‖) atTop (𝓝 0)) :
    MapClusterPt u atTop f := by
  rw [mapClusterPt_iff_frequently] at hc ⊢
  intro s hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs
  have h1 := hc (Metric.ball u (ε / 2)) (Metric.ball_mem_nhds u (half_pos hε))
  have h2 : ∀ᶠ k in atTop, ‖f k - h k‖ < ε / 2 :=
    hd.eventually (gt_mem_nhds (half_pos hε))
  refine (h1.and_eventually h2).mono fun k ⟨hk1, hk2⟩ => hball ?_
  rw [Metric.mem_ball, dist_eq_norm] at hk1 ⊢
  calc ‖f k - u‖ = ‖(f k - h k) + (h k - u)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖f k - h k‖ + ‖h k - u‖ := norm_add_le _ _
    _ < ε := by linarith

theorem dir_subset_dir_add {g : ℕ → ℤ × ℤ} (hg : Tendsto g atTop cofinite) (w : ℤ × ℤ) :
    dir g ⊆ dir (fun n => g n + w) := by
  rintro u ⟨hu1, hu2⟩
  refine ⟨hu1, mapClusterPt_of_tendsto_sub hu2 ?_⟩
  have hn : Tendsto (fun n => ‖toPlane (g n)‖) atTop atTop :=
    Shape.tendsto_norm_toPlane_cofinite.comp hg
  have hd : Tendsto (fun n => 2 * ‖toPlane w‖ / ‖toPlane (g n)‖) atTop (𝓝 0) := by
    have := hn.inv_tendsto_atTop
    simpa [div_eq_mul_inv] using this.const_mul (2 * ‖toPlane w‖)
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hd
  filter_upwards [hg.eventually (eventually_cofinite_ne 0)] with n hn
  simp only [unitDir]
  refine (R418.Trap.norm_unitDir_sub_le (Shape.toPlane_ne_zero hn)).trans (le_of_eq ?_)
  rw [R418.toPlane_add, add_sub_cancel_left]

/-- Adding a constant does not change `dir` of an escaping path. -/
theorem dir_add_const {g : ℕ → ℤ × ℤ} (hg : Tendsto g atTop cofinite) (w : ℤ × ℤ) :
    dir (fun n => g n + w) = dir g := by
  refine Subset.antisymm ?_ (dir_subset_dir_add hg w)
  have hg' : Tendsto (fun n => g n + w) atTop cofinite :=
    (Equiv.addRight w).injective.tendsto_cofinite.comp hg
  have := dir_subset_dir_add hg' (-w)
  simpa using this

/-- `Dir(g)` measured from `g₀` equals the directions from the origin, for an escaping path. -/
theorem dirFrom_eq_dir {g : ℕ → ℤ × ℤ} (hg : Tendsto g atTop cofinite) : dirFrom g = dir g := by
  have : (fun n => g n - g 0) = fun n => g n + (-g 0) := by
    funext n; rw [sub_eq_add_neg]
  unfold dirFrom
  rw [this, dir_add_const hg]

end AhlbergHoffman.Bigeo.Part1
