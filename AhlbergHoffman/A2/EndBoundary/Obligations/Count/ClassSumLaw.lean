/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.A2.Prescribed.Main.AllRaysBusemannLinear
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ClassSumLawAux
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ClassSumLawAuxMeasurable

/-!
# The class sum of face suprema is measurable and covariant
Part II, Section 5.2 (H_F is nonnegative and measurable; countable realized directions, indexed without duplication by the first index; translation adds constants to the potentials and translates the groups, so H_F has the same law at every face).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- **The class sum of face suprema is measurable and covariant** (Part II, Section 5.2). For a
measurably enumerated covariant collection of represented ends there is a measurable family `S ω c` of values in
`[0, ∞]`, equal almost surely to the sum over the classes of ends with a common asymptote (counted at their first member)
of the face suprema at the unit face with corner `c`, such that translating the weights by `z` translates the face by
`z`. -/
theorem exists_measurable_covariant_slopeClass_sum (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hHB : IsEndCollection P H B) :
    ∃ S : Config → ℤ × ℤ → ENNReal, (∀ c, Measurable fun ω => S ω c) ∧
      (∀ z c : ℤ × ℤ, ∀ᵐ ω ∂P, S (latticeShift z ω) c = S ω (c + z)) ∧
      ∀ᵐ ω ∂P, ∀ c : ℤ × ℤ,
        S ω c = ∑' i : ℕ, Set.indicator {i : ℕ | ∀ m < i, ¬ ∃ r : Plane →L[ℝ] ℝ,
            BusemannLinearTo ω (H i ω 0) r ∧ BusemannLinearTo ω (H m ω 0) r}
          (fun i => faceSup ω (fun l : {l : ℕ // ∃ r : Plane →L[ℝ] ℝ,
            BusemannLinearTo ω (H i ω 0) r ∧ BusemannLinearTo ω (H l ω 0) r} => H l.1 ω) (fun l => B l.1 ω)
            (unitFace c)) i := by
  obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  have hae : ∀ᵐ ω ∂P, ∀ c : ℤ × ℤ,
      classSumLaw_sum H B ω (fun i l => ClassSumLawRel ω (H i ω 0) (H l ω 0)) c =
        classSumLaw_sum H B ω (fun i l => classSumLaw_Rs B i l ω) c := by
    filter_upwards [Prescribed.Main.all_rays_busemann_linear P hP μ hμ, hHB.2.2.1] with ω hω h3 c
    refine classSumLaw_sum_eq_of_linear H B ω h3 (fun i => ?_) c
    obtain ⟨ρ, ⟨-, -, hρ, -⟩, -⟩ := hω.1 0 (H i ω 0) ((h3 i).1.mem_rays 0)
    exact ⟨ρ, hρ⟩
  refine ⟨fun ω c => classSumLaw_sum H B ω (fun i l => classSumLaw_Rs B i l ω) c,
    fun c => measurable_classSumLaw_sum H B hHB.1 hHB.2.1 c, fun z c => ?_, ?_⟩
  · have hae' := (hP.ergodic.1 z).quasiMeasurePreserving.ae
      (p := fun ω' : Config => ∀ c : ℤ × ℤ,
        classSumLaw_sum H B ω' (fun i l => ClassSumLawRel ω' (H i ω' 0) (H l ω' 0)) c =
          classSumLaw_sum H B ω' (fun i l => classSumLaw_Rs B i l ω') c) hae
    filter_upwards [hae', hae, classSumLaw_sum_shift P hP H B hHB z c] with ω h1 h2 h3
    exact ((h1 c).symm.trans h3).trans (h2 (c + z))
  · filter_upwards [hae] with ω h c
    exact (h c).symm

end AhlbergHoffman.A2.EndBoundary
