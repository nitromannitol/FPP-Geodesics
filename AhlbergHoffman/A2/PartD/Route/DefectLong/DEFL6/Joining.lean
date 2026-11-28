/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.Shape.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# The joint shift on the redraw joining (DEFL6)

The joint translation `(ω, ω') ↦ (θ_z ω, θ_z ω')`, its iterates, and the facts that it preserves
`P ⊗ κ` for a redraw kernel and that the marginals of `P ⊗ κ` are `P`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartD

def dlJointShift (z : ℤ × ℤ) (q : Config × Config) : Config × Config :=
  (latticeShift z q.1, latticeShift z q.2)

theorem measurable_dlJointShift (z : ℤ × ℤ) : Measurable (dlJointShift z) :=
  ((measurable_latticeShift z).comp measurable_fst).prodMk
    ((measurable_latticeShift z).comp measurable_snd)

theorem dlJointShift_iterate (z : ℤ × ℤ) (m : ℕ) (q : Config × Config) :
    (dlJointShift z)^[m] q = dlJointShift (m • z) q := by
  induction m with
  | zero =>
    simp only [Function.iterate_zero, id_eq, zero_smul]
    ext <;> simp [dlJointShift, latticeShift_zero]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, succ_nsmul]
    simp only [dlJointShift, latticeShift_latticeShift]

theorem dl_fst_compProd_map (P : Measure Config) [IsProbabilityMeasure P] (κ : Kernel Config Config)
    [IsMarkovKernel κ] : (P.compProd κ).map Prod.fst = P := by simpa [Measure.fst] using Measure.fst_compProd P κ

theorem measurePreserving_dlJointShift {P : Measure Config} [IsProbabilityMeasure P] {n t : ℤ × ℤ}
    {κ : Kernel Config Config} (hκ : IsRedrawKernel P n t κ) :
    MeasurePreserving (dlJointShift (tangent n)) (P.compProd κ) (P.compProd κ) := by
  refine ⟨measurable_dlJointShift _, ?_⟩
  have := hκ.2.2.2.2.2 1
  rw [one_smul] at this
  exact this
end AhlbergHoffman.A2.PartD
