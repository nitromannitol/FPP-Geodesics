/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Angles

/-!
# Closed angular neighborhoods in the real plane
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartA

noncomputable def planeToComplex (u : Plane) : ℂ := ⟨u 0, u 1⟩

@[fun_prop] theorem continuous_planeToComplex : Continuous planeToComplex := by
  unfold planeToComplex
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

theorem planeToComplex_smul (r : ℝ) (u : Plane) :
    planeToComplex (r • u) = r • planeToComplex u := by
  apply Complex.ext <;> simp [planeToComplex]

theorem norm_planeToComplex (u : Plane) : ‖planeToComplex u‖ = ‖u‖ := by
  have hc := Complex.sq_norm (planeToComplex u)
  have hp := Convex.norm_sq_eq u
  have hnonneg := norm_nonneg (planeToComplex u)
  have hup := norm_nonneg u
  simp only [Complex.normSq_apply, planeToComplex] at hc
  dsimp only [planeToComplex] at hnonneg ⊢
  nlinarith only [hc, hp, hnonneg, hup]

theorem exists_closed_neighborhoods_argCCW {u v w : Plane}
    (h : ArgCCW (planeToComplex u) (planeToComplex v) (planeToComplex w)) :
    ∃ U V W : Set Plane, IsClosed U ∧ IsClosed V ∧ IsClosed W ∧
      U ∈ 𝓝 u ∧ V ∈ 𝓝 v ∧ W ∈ 𝓝 w ∧
      ∀ a ∈ U, ∀ b ∈ V, ∀ c ∈ W,
        ArgCCW (planeToComplex a) (planeToComplex b) (planeToComplex c) := by
  let C : Plane × Plane × Plane → ℂ × ℂ × ℂ :=
    fun p => (planeToComplex p.1, planeToComplex p.2.1, planeToComplex p.2.2)
  have hC : Continuous C := by
    dsimp only [C]
    fun_prop
  have hnear : {p | ArgCCW (planeToComplex p.1) (planeToComplex p.2.1)
      (planeToComplex p.2.2)} ∈ 𝓝 (u, v, w) :=
    (isOpen_argCCW.preimage hC).mem_nhds h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨Metric.closedBall u (ε / 2), Metric.closedBall v (ε / 2),
    Metric.closedBall w (ε / 2), Metric.isClosed_closedBall, Metric.isClosed_closedBall,
    Metric.isClosed_closedBall, Metric.closedBall_mem_nhds _ (half_pos hε),
    Metric.closedBall_mem_nhds _ (half_pos hε), Metric.closedBall_mem_nhds _ (half_pos hε),
    fun a ha b hb c hc => ?_⟩
  apply hball (a := (a, b, c))
  change dist (a, b, c) (u, v, w) < ε
  simp only [Prod.dist_eq, max_lt_iff]
  exact ⟨ha.trans_lt (half_lt_self hε), hb.trans_lt (half_lt_self hε),
    hc.trans_lt (half_lt_self hε)⟩

end AhlbergHoffman.A2.PartA
