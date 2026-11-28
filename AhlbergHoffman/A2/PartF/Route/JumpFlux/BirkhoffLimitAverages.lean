/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Telescoping.HitMinusAverage
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Removing finitely many terms from convergent averages -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF.JumpFluxAux

/-- Fixed initial and terminal deletions preserve the limit of arithmetic averages. -/
theorem tendsto_trimmed_average {f : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, f i) / (n : ℝ)) atTop (𝓝 L))
    (a b : ℕ) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.Ico a (n - b), f i) / (n : ℝ)) atTop (𝓝 L) := by
  apply (tendsto_add_atTop_iff_nat b).mp
  have hratio := tendsto_natCast_div_add_atTop (𝕜 := ℝ) (b : ℝ)
  have hc := (tendsto_const_div_atTop_nhds_zero_nat (∑ i ∈ Finset.range a, f i)).comp
    (tendsto_add_atTop_nat b)
  have hl := (h.mul hratio).sub hc
  simp only [mul_one, sub_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop 1] with n ha hn
  rw [Nat.add_sub_cancel, Finset.sum_Ico_eq_sub _ ha, Nat.cast_add]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hn)
  dsimp only [Function.comp_apply]
  simp only [Nat.cast_add]
  have hnb : (n : ℝ) + b ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg (by exact_mod_cast hn) (Nat.cast_nonneg b))
  field_simp

/-- A frequent comparison of two convergent sequences compares their limits. -/
theorem le_of_frequently_le_of_tendsto {u v : ℕ → ℝ} {a b : ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b))
    (h : ∃ᶠ n in atTop, u n ≤ v n) : a ≤ b := by
  by_contra hn
  have hab : b < a := lt_of_not_ge hn
  obtain ⟨c, hbc, hca⟩ := exists_between hab
  obtain ⟨n, hn, huc, hvc⟩ := (h.and_eventually
    ((hu.eventually (lt_mem_nhds hca)).and (hv.eventually (gt_mem_nhds hbc)))).exists
  exact (not_lt_of_ge hn) (hvc.trans huc)

end AhlbergHoffman.A2.PartF.JumpFluxAux
