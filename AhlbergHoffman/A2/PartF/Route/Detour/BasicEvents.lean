/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Detour
public import AhlbergHoffman.A2.PartD.Route.HeavyEdgesProb
public import AhlbergHoffman.A2.PartD.Route.HeavyEdgesRay

/-!
# Good events for detour resampling

Intersect the linear-length event at scale `2n` with
the heavy-edge event, then bound segment length below by the box separation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace DetourAux

open PartD

theorem norm_le_norm_add_length {x y : Vertex} (p : grid.Walk x y) :
    heavyNorm y ≤ heavyNorm x + p.length := by
  induction p with
  | nil => simp
  | @cons x z y hx p ih =>
    have := heavyNorm_adj hx
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

end DetourAux

theorem Route.F413 : Stmt.F413 := by
  intro P _ hP t₀ δ₀ γ hc
  obtain ⟨L, hL⟩ := hP.linearGeodesicLength
  have hlen : Tendsto (fun n => P (PartD.heavyEventLen (max L 0) n)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
      tendsto_atTop_mono (fun n : ℕ => (by omega : n ≤ 2 * n)) tendsto_id
    have ht : Tendsto (fun n => P (PartD.heavyEventLen L n)) atTop (𝓝 1) := hL.comp h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
      (fun n => measure_mono fun ω hω x y hx hy p hp hg => ?_) (fun n => prob_le_one)
    exact (hω x y hx hy p hp hg).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  refine ⟨max L 0, fun n => PartD.heavyEventLen (max L 0) n ∩
    PartD.heavyEventHeavy t₀ γ n, le_max_right _ _,
    fun n => (PartD.measurableSet_heavyEventLen _ n).inter
      (PartD.measurableSet_heavyEventHeavy _ _ n),
    PartD.heavy_tendsto_inter (PartD.measurableSet_heavyEventLen _)
      (PartD.measurableSet_heavyEventHeavy _ _) hlen hc.2.2.2.2, ?_⟩
  intro n ω hω
  refine ⟨hω.1, ?_⟩
  intro x y hx hy p hp hg
  have hy' : PartD.heavyNorm y = 2 * (n : ℤ) := by simpa using hy
  have hb := hω.2 x y hx hy' p hp hg
  have hn : n ≤ p.length := by
    have := DetourAux.norm_le_norm_add_length p
    change PartD.heavyNorm x = (n : ℤ) at hx
    omega
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hc.2.2.1.le) hb

end AhlbergHoffman.A2.PartF
