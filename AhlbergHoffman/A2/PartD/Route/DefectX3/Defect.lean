/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.DefectX3.Count
public import AhlbergHoffman.A2.PartD.Route.DefectX3.Fork

/-!
# Divergence of the competing defect

This proves the exact divergence statement. The positive-length finite-walk event supplies the
resampling reduction; the exact event of eligible heavy last edges is retained, but its nullity alone cannot
give this step.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- Simultaneously over all roots and all competing rays, the defect increases to infinity. -/
theorem ae_defect_tendsto_atTop_proof (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : IsCanonicalFamily P G r) :
    ∀ᵐ ω ∂P, ∃ B, IsBusemann ω (G ω 0) B ∧ ∀ v : ℤ × ℤ, ∀ g ∈ rays ω v, g ≠ G ω v →
      Monotone (fun j => (passageTime ω v (g j) : ℝ) - B v (g j)) ∧
        Tendsto (fun j => (passageTime ω v (g j) : ℝ) - B v (g j)) atTop atTop := by
  obtain ⟨t, δ, γ, _, hδ, hγ, hlow, hheavy⟩ := hP.downwardFiniteEnergy
  obtain ⟨Gfull, _, hGae, hgood, _⟩ := exists_finite_edit_good_set P hP hG
  have hnot (v y : ℤ × ℤ) : ∀ᵐ ω ∂P, ω ∉ defectX3PositiveFailure G δ v y := by
    apply ae_iff.mpr
    simpa only [not_not, ofPred_mem_eq] using
      defectX3_measure_positiveFailure_eq_zero P hP hG hδ hγ hlow hheavy v y
  have hall : ∀ᵐ ω ∂P, ∀ v y : ℤ × ℤ, ω ∉ defectX3PositiveFailure G δ v y :=
    ae_all_iff.mpr fun v => ae_all_iff.mpr fun y => hnot v y
  filter_upwards [hGae, hall] with ω hωG hnotω
  obtain ⟨hm, hr, hc⟩ := hgood ω hωG
  have hB := R418.isBusemann_familyBusemann hr hc 0
  refine ⟨R418.familyBusemann G ω, hB, fun v g hg hne => ?_⟩
  have hmono := (defect_nonneg_monotone_add hB hg).2.1
  refine ⟨hmono, tendsto_atTop_atTop_of_monotone' hmono ?_⟩
  intro hbdd
  obtain ⟨i, hfork, hsmall⟩ := exists_fork_of_bddAbove_defect hm hr hc hB hg hne hbdd (half_pos hδ)
  apply hnotω (g i) (g (i + 1))
  refine ⟨Ne.symm hfork, fun N hN => ?_⟩
  obtain ⟨p, hp, hlen, hget⟩ := R418.Trap.exists_walk_of_ray (R418.Trap.mem_rays_suffix hg i) N
  refine ⟨g (i + N), p, hlen, hp, hget 1 hN, fun j hj => ?_⟩
  rw [hget j hj]
  exact hsmall j

end AhlbergHoffman.A2.PartD
