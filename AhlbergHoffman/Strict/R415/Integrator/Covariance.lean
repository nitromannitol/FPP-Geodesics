/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.WorldKeys
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic

/-! # World translations and the offset-window obstruction

The product law is invariant under lattice translations and finite phase
permutations. This does not imply covariance of the actual gauges: a fixed
registration of the conditioning windows does not permute them under a
fractional row shift. The arithmetic obstruction below concerns this
window formula. It is not an FPP counterexample.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Integrator

open Recipes Recipes.Output

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- The existing joint lattice translation, on the one world. Private
spatial indices and road-position classes both translate. -/
def latticeShift (I : Run P p S) (κ : KeyShift) (z : ℤ × ℤ) : I.Ω → I.Ω :=
  worldShift I.U I.periods I.plan.phaseSize κ z

/-- Every permutation preserves the actual uniform phase law. -/
theorem measurePreserving_phasePermutation (m : ℕ+) (e : Equiv.Perm (Fin (m : ℕ))) :
    MeasurePreserving e (World.phaseLaw m) (World.phaseLaw m) := by
  let : Nonempty (Fin (m : ℕ)) := ⟨⟨0, m.pos⟩⟩
  refine ⟨measurable_of_finite _, Measure.ext_of_singleton fun a => ?_⟩
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton a)]
  rw [show e ⁻¹' {a} = {e.symm a} by
    ext b; simp only [mem_preimage, mem_singleton_iff, ← e.eq_symm_apply]]
  simp only [World.phaseLaw, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]

/-- A coordinatewise permutation of phases; spatial primitives are kept.
This has an exact pointwise meaning, independent of conditional-expectation
versions. -/
def phaseSampleMap (I : Run P p S)
    (e : (WorldKey × (ℤ × ℤ)) → Equiv.Perm (Fin (I.plan.phaseSize : ℕ))) :
    (i : I.Coord) → Sample I.U i → Sample I.U i
  | .inl _ => id
  | .inr (.inl _) => id
  | .inr (.inr k) => e k

def phaseMap (I : Run P p S)
    (e : (WorldKey × (ℤ × ℤ)) → Equiv.Perm (Fin (I.plan.phaseSize : ℕ))) (ω : I.Ω) : I.Ω :=
  fun i => phaseSampleMap I e i (ω i)

theorem measurePreserving_phaseMap (I : Run P p S)
    (e : (WorldKey × (ℤ × ℤ)) → Equiv.Perm (Fin (I.plan.phaseSize : ℕ))) :
    MeasurePreserving (phaseMap I e) (I.Q F) (I.Q F) := by
  have hm (i : I.Coord) : Measurable (phaseSampleMap I e i) := by
    rcases i with _ | _ | k
    · exact measurable_id
    · exact measurable_id
    · change Measurable (e k)
      exact measurable_of_finite _
  refine ⟨measurable_pi_iff.mpr fun i => (hm i).comp (measurable_pi_apply i), ?_⟩
  change (Measure.infinitePi (World.coordinateLaw I.U I.periods I.plan.phaseSize F)).map
    (fun ω i => phaseSampleMap I e i (ω i)) = _
  rw [Measure.infinitePi_map_pi _ hm]
  congr 1
  funext i
  rcases i with _ | _ | k
  · exact Measure.map_id
  · exact Measure.map_id
  · exact (measurePreserving_phasePermutation I.plan.phaseSize (e k)).map_eq

end AhlbergHoffman.Strict.R415.Integrator
