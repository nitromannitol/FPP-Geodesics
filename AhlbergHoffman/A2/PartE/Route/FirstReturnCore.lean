/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Route.AeInverse

/-!
# The first-return map of a map inverted almost everywhere

`Route.AeInverse` replaces two measure preserving maps `T`, `R` that invert each other almost everywhere by the
measurable equivalence `e = aeInvEquiv` (equal to `T` on the invariant full set `aeInvSet μ T R`), and proves
the almost sure first-return facts (`inducedMap_spec_of_aeInv`). Here one needs in addition a measurable
full subset `U'` of `U` mapped into itself by both first-return maps, on which the facts hold at every point:

* `exists_firstReturn_core_of_ae_inverse_route`: `U' = aeInvSet μ T R ∩ biRecurrentSet e U`, the points of
  the invariant set that return to `U` infinitely often under `e` and under `e⁻¹`. The first-return maps of `T`,
  `R` are those of `e`, `e⁻¹` on `aeInvSet`, and the first-return maps of `e`, `e⁻¹` map `biRecurrentSet e U` into
  itself (`firstReturnMap_mem_biRecurrentSet`, `biRecurrentSet_symm`).

The almost sure two-sided returns `hret` of the statement are not needed: Poincaré recurrence for `e` gives them.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

/-- The first-return map of a set with almost sure
two-sided returns, for a map inverted only almost everywhere (`exists_firstReturn_core_of_ae_inverse`). -/
theorem exists_firstReturn_core_of_ae_inverse_route {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {T R : X → X} (hT : MeasurePreserving T μ μ) (hR : MeasurePreserving R μ μ)
    (hinv : ∀ᵐ x ∂μ, R (T x) = x ∧ T (R x) = x) {U : Set X} (hU : MeasurableSet U)
    :
    Measurable (returnTime T U) ∧ Measurable (inducedMap T U) ∧ Measurable (inducedBack R U) ∧
      MeasurePreserving (inducedMap T U) (μ[|U]) (μ[|U]) ∧
      MeasurePreserving (inducedBack R U) (μ[|U]) (μ[|U]) ∧
      ∃ U' ⊆ U, MeasurableSet U' ∧ μ (U \ U') = 0 ∧
        ∀ x ∈ U', 1 ≤ returnTime T U x ∧ inducedMap T U x ∈ U' ∧ inducedBack R U x ∈ U' ∧
          (∀ j : ℕ, 1 ≤ j → j < returnTime T U x → T^[j] x ∉ U) ∧
          inducedBack R U (inducedMap T U x) = x ∧ inducedMap T U (inducedBack R U x) = x := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := inducedMap_spec_of_aeInv hT hR hinv hU
  set e := aeInvEquiv hT hR with he
  have hae := ae_mem_aeInvSet hT hR hinv
  have hUb := ae_mem_biRecurrentSet_aeInvEquiv hT hR hinv hU
  refine ⟨h1, h2, h3, h4, h5, aeInvSet μ T R ∩ biRecurrentSet e U,
    fun x hx => biRecurrentSet_subset e U hx.2,
    (measurableSet_aeInvSet hT hR).inter (measurableSet_biRecurrentSet e hU), ?_, ?_⟩
  · rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae, hUb] with x hx hxb hxU
    exact hxU.2 ⟨hx, hxb hxU.1⟩
  · rintro x ⟨hx, hxb⟩
    have hpos : 0 < firstReturnTime e U x := firstReturnTime_pos_of_mem_biRecurrentSet hxb
    have hex : ∃ n, 0 < n ∧ e^[n] x ∈ U := firstReturnTime_pos_iff.1 hpos
    have hxb' : x ∈ biRecurrentSet e.symm U := by
      rw [biRecurrentSet_symm]
      exact hxb
    have hmap : inducedMap T U x = firstReturnMap e U x := inducedMap_aeInvEquiv_of_mem hT hR hx U
    have hback : inducedBack R U x = firstReturnMap e.symm U x :=
      inducedBack_aeInvEquiv_of_mem hT hR hx U
    have hrx : returnTime T U x = firstReturnTime e U x := returnTime_aeInvEquiv_of_mem hT hR hx U
    have hy : inducedMap T U x ∈ aeInvSet μ T R := iterate_mem_aeInvSet_left hx _
    have hz : inducedBack R U x ∈ aeInvSet μ T R := iterate_mem_aeInvSet_right hx _
    refine ⟨?_, ⟨hy, ?_⟩, ⟨hz, ?_⟩, ?_, ?_, ?_⟩
    · rw [hrx]
      exact hpos
    · rw [hmap]
      exact firstReturnMap_mem_biRecurrentSet hxb
    · rw [hback, ← biRecurrentSet_symm]
      exact firstReturnMap_mem_biRecurrentSet hxb'
    · intro j hj hjr
      rw [hrx] at hjr
      have := iterate_notMem_of_lt_firstReturnTime (T := e) (U := U) hj hjr
      rwa [iterate_aeInvEquiv_of_mem hT hR hx j] at this
    · rw [inducedBack_aeInvEquiv_of_mem hT hR hy U, hmap]
      exact firstReturnMap_symm_firstReturnMap hxb
    · rw [inducedMap_aeInvEquiv_of_mem hT hR hz U, hback]
      exact firstReturnMap_symm_firstReturnMap (T := e.symm) hxb'

end AhlbergHoffman.A2.PartE
