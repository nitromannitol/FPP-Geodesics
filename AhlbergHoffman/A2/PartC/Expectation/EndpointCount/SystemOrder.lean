/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.SixRays

/-! # Combining the almost-sure six-ray order -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal Classical

namespace AhlbergHoffman.A2.PartC

theorem expectationEnd_six_rays_good (P : Measure Config)
    (hmetric : ∀ᵐ ω ∂P, IsMetricConfig ω)
    (Gm Gp Gn Gnr : Config → ℕ → ℤ × ℤ)
    (Km Kp Lm Lp : ℕ → Config → ℕ → ℤ × ℤ) (E : Config → ℕ → ℤ × ℤ)
    (hrays : ∀ᵐ ω ∂P, Gm ω ∈ rays ω 0 ∧ Gp ω ∈ rays ω 0 ∧
      Gn ω ∈ rays ω 0 ∧ Gnr ω ∈ rays ω 0)
    (hbase : ∀ᵐ ω ∂P, EndsCCW (Gm ω) (Gp ω) (Gn ω) ∧
      EndsCCW (Gn ω) (Gnr ω) (Gm ω))
    {d w : Plane} (hd : d = w)
    (hi : ∀ᵐ ω ∂P, ∀ n, Km n ω ∈ rays ω 0 ∧ Kp n ω ∈ rays ω 0 ∧
      dir (Km n ω) = {d} ∧ dir (Kp n ω) = {d} ∧
      EndsCCW (Gm ω) (Km n ω) (Kp n ω) ∧ EndsCCW (Gm ω) (Kp n ω) (Gp ω))
    (ho : ∀ᵐ ω ∂P, ∀ n, Lm n ω ∈ rays ω 0 ∧ Lp n ω ∈ rays ω 0 ∧
      w ∉ dir (Lm n ω) ∧ w ∉ dir (Lp n ω) ∧
      EndsCCW (Gm ω) (Gn ω) (Lm n ω) ∧ EndsCCW (Lp n ω) (Gnr ω) (Gp ω) ∧
      (EndsCCW (Gp ω) (Lp n ω) (Gn ω) ∨ Lp n ω = Gn ω))
    (he : ∀ᵐ ω ∂P, E ω ∈ rays ω 0 ∧ dir (E ω) = {-d} ∧ EndsCCW (Gn ω) (E ω) (Gnr ω))
    (hl : ∀ᵐ ω ∂P, ∀ n, EndsCCW (Gnr ω) (Lm n ω) (Gm ω) ∨ Lm n ω = Gnr ω) :
    ∀ᵐ ω ∂P, ∀ n,
      (∀ j : Fin 6, (![Lm n, Gm, Km n, Kp n, Gp, Lp n] j ω) ∈ rays ω 0) ∧ E ω ∈ rays ω 0 ∧
      (∀ i j : Fin 6, i < j →
        EndsCCW (![Lm n, Gm, Km n, Kp n, Gp, Lp n] j ω) (E ω)
          (![Lm n, Gm, Km n, Kp n, Gp, Lp n] i ω)) ∧
      dir (Km n ω) = {w} ∧ dir (Kp n ω) = {w} ∧ dir (E ω) = {-w} ∧
      w ∉ dir (Lm n ω) ∧ w ∉ dir (Lp n ω) := by
  subst d
  filter_upwards [hmetric, hrays, hbase, hi, ho, he, hl]
    with ω hω hg hb hi ho he hl n
  have hb2 := Barrier.endsCCW_middle_of_chain hω hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
    hb.1 hb.2.rotate.rotate
  have hr : ∀ j : Fin 6, (![Lm n, Gm, Km n, Kp n, Gp, Lp n] j ω) ∈ rays ω 0 := by
    intro j
    fin_cases j
    · exact (ho n).1
    · exact hg.1
    · exact (hi n).1
    · exact (hi n).2.1
    · exact hg.2.1
    · exact (ho n).2.1
  refine ⟨hr, he.1, ?_, (hi n).2.2.1, (hi n).2.2.2.1, he.2.1,
    (ho n).2.2.1, (ho n).2.2.2.1⟩
  have hvec (j : Fin 6) :
      ![Lm n, Gm, Km n, Kp n, Gp, Lp n] j ω =
        ![Lm n ω, Gm ω, Km n ω, Kp n ω, Gp ω, Lp n ω] j := by
    fin_cases j <;> rfl
  intro i j hij
  rw [hvec i, hvec j]
  exact expectation_six_ray_order hω (ho n).1 hg.1 (hi n).1 (hi n).2.1
    hg.2.1 (ho n).2.1 hg.2.2.1 hg.2.2.2 he.1 hb.1 hb2 hb.2
    (hi n).2.2.2.2.1 (hi n).2.2.2.2.2 (ho n).2.2.2.2.2.2 (hl n) he.2.2 i j hij

end AhlbergHoffman.A2.PartC
