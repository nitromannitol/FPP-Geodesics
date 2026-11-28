/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.CompletedWorldShift
public import AhlbergHoffman.Strict.R415.Closure.Improvement.PhasedGauge

@[expose] public noncomputable section
open MeasureTheory
open scoped Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Recipes.Output
variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- The lattice displacement of q/m transverse periods. Divisibility
in the coupling statement makes the integer divisions exact. -/
def rowVector (I : Run P p S) (o : Fin 2) (q : ℤ) : ℤ × ℤ :=
  ((q*(I.periods (Gauges.transverse o)).1)/(I.plan.phaseSize : ℕ),
    (q*(I.periods (Gauges.transverse o)).2)/(I.plan.phaseSize : ℕ))

/-- The residue of an arbitrary signed row shift in the finite phase group. -/
def rowResidue (I : Run P p S) (q : ℤ) : Fin (I.plan.phaseSize : ℕ) :=
  ⟨(q % (I.plan.phaseSize : ℕ)).toNat, by
    have hp : (0 : ℤ) < (I.plan.phaseSize : ℕ) := by exact_mod_cast I.plan.phaseSize.pos
    have h0 := Int.emod_nonneg q hp.ne'
    have h1 := Int.emod_lt_of_pos q hp
    omega⟩

/-- The completed-world row action. Re-pair weights across the retained band,
translate seed copies with U.shift, undo the lattice shift of phase keys,
and subtract q from phase VALUES with their keys fixed. No simultaneous
translation of different completed environments is asserted. -/
def completedRowShift (I : Run P p S) (w : WorldKey) (o : Fin 2) (q : ℤ) : I.Ω → I.Ω :=
  phaseMap I (fun _ => (finCycle (rowResidue I q)).symm) ∘
    phaseSiteShift I (fun _ => -rowVector I o q) ∘
      completedLatticeShift I w (rowVector I o q)

end AhlbergHoffman.Strict.R415.Closure
