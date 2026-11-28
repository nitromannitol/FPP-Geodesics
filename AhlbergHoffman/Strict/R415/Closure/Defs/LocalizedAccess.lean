/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.AccessFields

/-! # Explicit local representatives of the access variables

Explicit formulas specify product-integral versions. Raw
physical formulas are retained under their own names; agreement
at every fixed local phase assignment is a separate statement.
-/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure.RealizedAccess
open Integrator Recipes Recipes.Access
variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- A fixed enlargement for the finitely many cut-window labels. It does
not use the test-polygon size or K. -/
def envelopeRadius (D : AccessDesign) (H : ℕ) : ℕ :=
  100 * (8 * H + 20 + D.labelRadius + D.window + 1)

/-- The wall phase keys in a prescribed horizontal index interval. All
rows of a given wall use its same normalized phase site. -/
def keys (I : Run P p S) (o : Fin 2) (R : ℕ) (c : ℤ × ℤ) :
    Fin (2*R+1) → WorldKey × (ℤ × ℤ) := fun i =>
  Gauges.phaseKey I (Gauges.wallCopy I (world o) (c.1 + (i : ℕ) - R))

/-- Spatial cells and the full finite phase list, including reference
anchors. -/
def neighborhood (I : Run P p S) (o : Fin 2) (R : ℕ) (c : ℤ × ℤ) : Set I.Coord :=
  (cell I o ⁻¹' ↑(cellBox c R) ∩ spatialSet I) ∪
    phaseCoord I '' Set.range (keys I o R c)

/-- Product-kernel version of U, on its stated local primitive set. -/
def localU (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ) : I.Ω → ℝ≥0∞ :=
  spatialKernel (I.Q F) (neighborhood I o (envelopeRadius D I.plan.H) c)
    (accessEnvelope hPF hp hMoment hμ D I o c)

/-- Product-kernel version of V on the same declared local set. -/
def localV (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ) : I.Ω → ℝ≥0∞ :=
  spatialKernel (I.Q F) (neighborhood I o (envelopeRadius D I.plan.H) c)
    (gaugeEnvelope hPF hp hMoment hμ D I o c)

/-- Cells meeting the enlarged box and height slab. The height enlargement
is bounded by the h-increments of a cell. -/
def testCells (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType)
    (z : Site) : Set (ℤ × ℤ) :=
  {c | c ∈ cellBox (siteVec z) (ty.box + D.margin) ∧
    let a := I.f.h (Output.outputDirection I.plan.g o)
    let b := I.f.h (Output.outputDirection I.plan.g (Gauges.transverse o))
    let t := ((c.1 - (siteVec z).1 : ℤ) : ℝ) * a +
      ((c.2 - (siteVec z).2 : ℤ) : ℝ) * b
    (ty.slabLow : ℝ) - (D.margin + 2) * (|a| + |b|) ≤ t ∧
      t ≤ (ty.slabHigh : ℝ) + (D.margin + 2) * (|a| + |b|)}

/-- The spatial-only charge with all phases kept, using the local U
representatives in both endpoint cells. -/
def charge (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType) (z : Site)
    (ω : I.Ω) : ℝ :=
  (((spatialKernel (I.Q F) (cell I o ⁻¹' testCells D I o ty z ∪ phaseSet I)
      (localU hPF hp hMoment hμ D I o (ty.inCell + siteVec z)) ω).toNNReal : ℝ) +
    ((spatialKernel (I.Q F) (cell I o ⁻¹' testCells D I o ty z ∪ phaseSet I)
      (localU hPF hp hMoment hμ D I o (ty.outCell + siteVec z)) ω).toNNReal : ℝ)) / I.β

/-- The actual charged reward before its final local representative. -/
def rawReward (D : AccessDesign) (I : Run P p S) (o : Fin 2) (z : Site) (t : Fin D.τ)
    (ω : I.Ω) : ℝ≥0 :=
  tunnelReward (improvement hPF hp hMoment hμ I o (D.type t) z ω)
    (charge hPF hp hMoment hμ D I o (D.type t) z ω)

/-- A finite deterministic radius containing a test, its endpoint windows,
and both endpoint-envelope phase lists. -/
def testRadius (D : AccessDesign) (H : ℕ) : ℕ :=
  envelopeRadius D H + D.margin + D.supportRadius +
    Finset.univ.sup (fun t : Fin D.τ =>
      (D.type t).box + (D.type t).window +
      ((D.type t).inCell.1.natAbs + (D.type t).inCell.2.natAbs) +
      ((D.type t).outCell.1.natAbs + (D.type t).outCell.2.natAbs) +
      (D.type t).incoming.index.natAbs + (D.type t).outgoing.index.natAbs) + 10

/-- The local tunnel reward used by the selected-tail field. Agreement
with `rawReward` is a separate statement. -/
def reward (D : AccessDesign) (I : Run P p S) (o : Fin 2) (z : Site) (t : Fin D.τ)
    (ω : I.Ω) : ℝ≥0 :=
  (spatialKernel (I.Q F) ((cell I o ⁻¹' testCells D I o (D.type t) z ∩ spatialSet I) ∪
      phaseCoord I '' Set.range (keys I o (testRadius D I.plan.H) (siteVec z)))
    (fun ω => (rawReward hPF hp hMoment hμ D I o z t ω : ℝ≥0∞)) ω).toNNReal

/-- The joint objective using the same local representatives of U and V. -/
def objective (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ) (ω : I.Ω) : ℝ≥0 :=
  jointObjective I.β (gaugeNorm D I)
    (cellEnvelope (I.Q F) (cell I o) (phaseSet I) (cellBox c D.supportRadius)
      (localU hPF hp hMoment hμ D I o c))
    (fun ω => (localV hPF hp hMoment hμ D I o c ω).toNNReal) ω

/-- The single candidate objective is minimized before the path is
selected. -/
def markError (D : AccessDesign) (I : Run P p S) (o : Fin 2) (z : ℤ × ℤ) (ω : I.Ω) : ℝ≥0 :=
  cutEnvelope D.candidates
    (fun j ω => objective hPF hp hMoment hμ D I o (z + markOffset D.markRadius j) ω)
    (separatedTuples D) ω

/-- One center charge dominates both endpoint mark errors through a fixed
local sum. -/
def error (D : AccessDesign) (I : Run P p S) (o : Fin 2) (z : Site) (ω : I.Ω) : ℝ≥0 :=
  ∑ z' ∈ cellBox (siteVec z) D.localRadius, markError hPF hp hMoment hμ D I o z' ω

/-- Each template uses its own diagram, environment, and physical wall
family. No template is forced into the other endpoint's thin diagram. -/
def tail (D : Fin 2 → AccessDesign) (θ : Fin 2 → ThinShape) (I : Run P p S)
    (a : Fin (I.plan.links : ℕ)) : I.Ω → ℝ≥0∞ :=
  let o := Links.templateOrientation I a
  selectedTail (θ o) I.N I.plan.T (reward hPF hp hMoment hμ (D o) I o)
    (error hPF hp hMoment hμ (D o) I o)

end AhlbergHoffman.Strict.R415.Closure.RealizedAccess
