/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.Basic

/-! # Almost invariant events for the full lattice group -/

@[expose] public section

open MeasureTheory Set Filter

namespace AhlbergHoffman.A2.PartC.Barrier

theorem latticeShift_comp (z y : ℤ × ℤ) (ω : Config) :
    latticeShift z (latticeShift y ω) = latticeShift (z + y) ω := by
  simp only [latticeShift_eq_shift, Shape.shift_shift, add_comm]

/-- Full-group ergodicity also applies to a measurable event invariant only almost surely.
The countable intersection of all its translates is an exactly invariant version. -/
theorem measure_zero_or_one_of_ae_latticeShift (P : Measure Config)
    (hP : IsTranslationErgodic P) {A : Set Config} (hA : MeasurableSet A)
    (hinv : ∀ z : ℤ × ℤ, latticeShift z ⁻¹' A =ᵐ[P] A) : P A = 0 ∨ P A = 1 := by
  let B : Set Config := ⋂ z : ℤ × ℤ, latticeShift z ⁻¹' A
  have hB : MeasurableSet B := MeasurableSet.iInter fun z => hA.preimage (hP.1 z).measurable
  have hBA : B =ᵐ[P] A := by
    have hh := EventuallyEqSet.countable_iInter hinv
    simpa only [iInter_const] using hh
  have hBinv (y : ℤ × ℤ) : latticeShift y ⁻¹' B = B := by
    ext ω
    simp only [B, mem_preimage, mem_iInter, latticeShift_comp]
    constructor
    · intro h z
      simpa only [sub_add_cancel] using h (z - y)
    · intro h z
      exact h (z + y)
  rcases hP.2 B hB hBinv with hzero | hone
  · exact Or.inl ((measure_congr hBA).symm.trans hzero)
  · exact Or.inr ((measure_congr hBA).symm.trans hone)

theorem ae_mem_of_ae_latticeShift_of_measure_ne_zero (P : Measure Config) [IsProbabilityMeasure P]
    (hP : IsTranslationErgodic P) {A : Set Config} (hA : MeasurableSet A)
    (hinv : ∀ z : ℤ × ℤ, latticeShift z ⁻¹' A =ᵐ[P] A) (hpos : P A ≠ 0) :
    ∀ᵐ ω ∂P, ω ∈ A := by
  have hone := (measure_zero_or_one_of_ae_latticeShift P hP hA hinv).resolve_left hpos
  apply ae_iff.mpr
  change P Aᶜ = 0
  rw [measure_compl hA (measure_ne_top P A), measure_univ, hone, tsub_self]

end AhlbergHoffman.A2.PartC.Barrier
