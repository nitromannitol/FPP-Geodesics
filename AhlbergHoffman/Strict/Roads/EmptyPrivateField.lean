/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Statements.Roads.PrivateField
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! # The private field for deterministic road selectors -/

@[expose] public noncomputable section

open MeasureTheory

namespace AhlbergHoffman.Strict.Roads

def emptyPrivateField : PrivateField where
  Index := PEmpty
  Sample := Unit
  countable_index := inferInstance
  sampleMeasurable := ⊤
  law := fun _ => @Measure.dirac Unit ⊤ ()
  probability := fun _ => inferInstance
  location := PEmpty.elim
  shift := fun _ => Equiv.refl PEmpty
  shift_zero := rfl
  shift_add := by intro _ _ i; exact i.elim
  location_shift := by intro _ i; exact i.elim
  law_shift := by intro _ i; exact i.elim

end AhlbergHoffman.Strict.Roads
