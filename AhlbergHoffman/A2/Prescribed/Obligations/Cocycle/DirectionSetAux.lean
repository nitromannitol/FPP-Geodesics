/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.PartA.DirAux
public import AhlbergHoffman.R418.Trap.Compact
public import AhlbergHoffman.R418.Sector.Bigeodesic

/-!
# Helpers for the deterministic direction set: ball events and a zero-one selection

Topological and measure-theoretic helpers, independent of the lattice shifts.

* `dirSetAux_inter_ball_nonempty_iff`: on the metric event, the direction set of a ray meets an open
  ball iff the unit directions of the ray visit a slightly smaller closed ball infinitely often.
* `dirSetAux_exists_ae_eq`: if a family of closed sets `Kf ω` is detected by countably many events
  `Z q` (`Z q` holds iff `Kf ω` meets the `q`-th rational-radius ball) of probability `0` or `1`, then
  `Kf ω` is almost surely one fixed set.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- On the metric event the unit directions of a ray eventually lie on the unit circle. -/
theorem dirSetAux_unit_eventually {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x) :
    ∀ᶠ k in atTop, unitDir (g k) ∈ Metric.sphere (0 : Plane) 1 := by
  have hesc := AhlbergHoffman.R418.Trap.tendsto_cofinite_of_mem_rays hω.1 hg
  filter_upwards [hesc.eventually (eventually_cofinite_ne 0)] with k hk
  rw [mem_sphere_zero_iff_norm]
  exact AhlbergHoffman.R418.Sector.norm_unitDir hk

/-- On the metric event the direction set of a ray meets the open ball `B(c, ρ)` iff, for some `n`,
its unit directions lie infinitely often in the closed ball `B̄(c, ρ - 1/(n+1))`. -/
theorem dirSetAux_inter_ball_nonempty_iff {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x) (c : Plane) (ρ : ℝ) :
    (dir g ∩ Metric.ball c ρ).Nonempty ↔
      ∃ n : ℕ, ∃ᶠ k in atTop, unitDir (g k) ∈ Metric.closedBall c (ρ - 1 / ((n : ℝ) + 1)) := by
  have hunit := dirSetAux_unit_eventually hω hg
  constructor
  · rintro ⟨u, ⟨-, hu⟩, hub⟩
    rw [Metric.mem_ball] at hub
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hub)
    refine ⟨n, ?_⟩
    have hmem : u ∈ Metric.ball c (ρ - 1 / ((n : ℝ) + 1)) := by
      rw [Metric.mem_ball]
      linarith
    exact ((mapClusterPt_iff_frequently.1 hu) _ (Metric.isOpen_ball.mem_nhds hmem)).mono
      fun k hk => Metric.ball_subset_closedBall hk
  · rintro ⟨n, hn⟩
    have hne : NeBot (atTop ⊓ 𝓟 {k : ℕ | unitDir (g k) ∈
        Metric.closedBall c (ρ - 1 / ((n : ℝ) + 1))}) := frequently_iff_neBot.1 hn
    obtain ⟨u, hu, hcl⟩ := (isCompact_closedBall c (ρ - 1 / ((n : ℝ) + 1))).exists_mapClusterPt
      (f := atTop ⊓ 𝓟 {k : ℕ | unitDir (g k) ∈ Metric.closedBall c (ρ - 1 / ((n : ℝ) + 1))})
      (u := fun k => unitDir (g k))
      (tendsto_principal.2 (eventually_inf_principal.2 (Eventually.of_forall fun k hk => hk)))
    have hcl' : MapClusterPt u atTop (fun k => unitDir (g k)) := hcl.mono inf_le_left
    refine ⟨u, ⟨mem_sphere_zero_iff_norm.1
      (Metric.isClosed_sphere.mem_of_mapClusterPt hcl' hunit), hcl'⟩, ?_⟩
    rw [Metric.mem_ball]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hu' := Metric.mem_closedBall.1 hu
    linarith

/-- The `q`-th ball of a countable family: centre in a fixed dense sequence, rational radius. -/
noncomputable def dirSetAuxBall (q : ℕ × ℚ) : Set Plane :=
  Metric.ball (TopologicalSpace.denseSeq Plane q.1) (q.2 : ℝ)

/-- The countable family of balls is a basis around each point of an open set. -/
theorem dirSetAux_exists_ball_subset {V : Set Plane} (hV : IsOpen V) {u : Plane} (hu : u ∈ V) :
    ∃ q : ℕ × ℚ, u ∈ dirSetAuxBall q ∧ dirSetAuxBall q ⊆ V := by
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV u hu
  obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (half_pos hε)
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq Plane).exists_dist_lt u hr0
  refine ⟨(n, r), ?_, ?_⟩
  · rw [dirSetAuxBall, Metric.mem_ball]
    exact hn
  · intro v hv
    apply hεV
    rw [dirSetAuxBall, Metric.mem_ball] at hv
    rw [Metric.mem_ball]
    have h1 := dist_triangle v (TopologicalSpace.denseSeq Plane n) u
    simp only at hv
    rw [dist_comm u (TopologicalSpace.denseSeq Plane n)] at hn
    linarith

/-- If countably many events of probability `0` or `1` detect when a family of closed sets meets
the balls `dirSetAuxBall q`, the family is almost surely constant. -/
theorem dirSetAux_exists_ae_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Kf : Ω → Set Plane) (Z : ℕ × ℚ → Set Ω)
    (hZm : ∀ q, MeasurableSet (Z q)) (hZ : ∀ q, P (Z q) = 0 ∨ P (Z q) = 1)
    (hKZ : ∀ᵐ ω ∂P, ∀ q, ω ∈ Z q ↔ (Kf ω ∩ dirSetAuxBall q).Nonempty)
    (hcl : ∀ᵐ ω ∂P, IsClosed (Kf ω)) :
    ∃ K : Set Plane, ∀ᵐ ω ∂P, Kf ω = K := by
  refine ⟨{u | ∀ q, u ∈ dirSetAuxBall q → P (Z q) = 1}, ?_⟩
  have h1 : ∀ᵐ ω ∂P, ∀ q, (P (Z q) = 1 → ω ∈ Z q) ∧ (P (Z q) = 0 → ω ∉ Z q) := by
    rw [ae_all_iff]
    intro q
    rcases hZ q with h | h
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with ω hω
      exact ⟨fun h1 => absurd (h.symm.trans h1) zero_ne_one, fun _ => hω⟩
    · filter_upwards [(ae_mem_iff_measure_eq (hZm q).nullMeasurableSet).2 (h.trans measure_univ.symm)] with ω hω
      exact ⟨fun _ => hω, fun h0 => absurd (h.symm.trans h0) one_ne_zero⟩
  filter_upwards [hKZ, hcl, h1] with ω hω hclω h1ω
  ext u
  constructor
  · intro hu q hq
    have hZq : ω ∈ Z q := (hω q).2 ⟨u, hu, hq⟩
    rcases hZ q with h | h
    · exact absurd hZq ((h1ω q).2 h)
    · exact h
  · intro hu
    by_contra hnot
    obtain ⟨q, hq, hqsub⟩ := dirSetAux_exists_ball_subset hclω.isOpen_compl hnot
    obtain ⟨v, hvK, hvq⟩ := (hω q).1 ((h1ω q).1 (hu q hq))
    exact hqsub hvq hvK

end AhlbergHoffman.A2.Prescribed
