/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.PartA.EndCongrAux
public import AhlbergHoffman.A2.PartA.EndTranslateAux
public import AhlbergHoffman.A2.PartA.TheoremC.SublevelAuxMeasurable
public import AhlbergHoffman.A2.PartC.Barrier.InvariantEvents

/-!
# The orientation of a triple of families is deterministic
Part III, Section 3 (lem:quad#orientation-borel, #orientation-invariant, #orientation-constant: the orientation of a reference triple is a Borel last-exit test, translation invariant, constant by ergodicity).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **The orientation of a triple of families is deterministic** (Part III, Section 3). For three
covariant coalescing families, either almost surely their ends at the origin are in counterclockwise order, or almost
surely they are not: the test is a Borel last-exit test, invariant under the lattice shifts, so full-group ergodicity
makes it constant. -/
theorem ae_endsCCW_or_ae_not_endsCCW (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (G : Fin 3 → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ i, IsCoalescingFamily P (G i)) :
    (∀ᵐ ω ∂P, EndsCCW (G 0 ω 0) (G 1 ω 0) (G 2 ω 0)) ∨
      ∀ᵐ ω ∂P, ¬ EndsCCW (G 0 ω 0) (G 1 ω 0) (G 2 ω 0) := by
  classical
  let E : Set Config := {ω | EndsCCW (G 0 ω 0) (G 1 ω 0) (G 2 ω 0)}
  have hrt : ∀ i, Measurable fun ω => G i ω 0 := fun i => (measurable_pi_apply 0).comp (hG i).1
  have hEm : MeasurableSet E :=
    AhlbergHoffman.A2.PartA.measurableSet_endsCCW (hrt 0) (hrt 1) (hrt 2)
  -- coalescence of the three rays from a common root with the three rays from the origin
  have hcongr : ∀ {a a' b b' c c' : ℕ → ℤ × ℤ}, Coalesce a a' → Coalesce b b' → Coalesce c c' →
      (EndsCCW a b c ↔ EndsCCW a' b' c') := by
    intro a a' b b' c c' ha hb hc
    have rot : ∀ {x y w : ℕ → ℤ × ℤ}, EndsCCW x y w ↔ EndsCCW y w x :=
      fun {x y w} => ⟨fun h => h.rotate, fun h => h.rotate.rotate⟩
    rw [AhlbergHoffman.A2.PartA.endsCCW_congr_coalesce_aux ha, rot,
      AhlbergHoffman.A2.PartA.endsCCW_congr_coalesce_aux hb, rot,
      AhlbergHoffman.A2.PartA.endsCCW_congr_coalesce_aux hc, rot]
  have hinv : ∀ z : ℤ × ℤ, latticeShift z ⁻¹' E =ᵐ[P] E := by
    intro z
    filter_upwards [ae_isMetricConfig P hP, ae_all_iff.2 fun i => (hG i).2.1,
      ae_all_iff.2 fun i => (hG i).2.2.1, ae_all_iff.2 fun i => (hG i).2.2.2] with ω hω hray hcov hco
    apply propext
    change EndsCCW (G 0 (latticeShift z ω) 0) (G 1 (latticeShift z ω) 0)
        (G 2 (latticeShift z ω) 0) ↔ EndsCCW (G 0 ω 0) (G 1 ω 0) (G 2 ω 0)
    have hsh : ∀ i, G i (latticeShift z ω) 0 = fun k => G i ω z k + -z := by
      intro i
      rw [hcov i 0 z, zero_add]
      funext k
      rw [sub_eq_add_neg]
    rw [hsh 0, hsh 1, hsh 2,
      AhlbergHoffman.A2.PartA.endsCCW_add_const_iff_of_mem_rays hω (hray 0 z) (hray 1 z)
        (hray 2 z) (-z)]
    exact hcongr (hco 0 z 0) (hco 1 z 0) (hco 2 z 0)
  rcases AhlbergHoffman.A2.PartC.Barrier.measure_zero_or_one_of_ae_latticeShift P hP.ergodic hEm
      hinv with h0 | h1
  · right
    have : ∀ᵐ ω ∂P, ω ∉ E := measure_eq_zero_iff_ae_notMem.1 h0
    exact this
  · left
    have : ∀ᵐ ω ∂P, ω ∈ E := by
      apply ae_iff.mpr
      change P Eᶜ = 0
      rw [measure_compl hEm (measure_ne_top P E), measure_univ, h1, tsub_self]
    exact this

end AhlbergHoffman.A2.Prescribed
