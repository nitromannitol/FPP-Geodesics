/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.CutEvent

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure.RealizedAccess
open Integrator Recipes Recipes.Access
variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- Corridors halfway between successive sparse tests. -/
def corridorLabel (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (family : Fin 2) (k : ℤ) : RoadLabel :=
  ⟨family, (if family = 0 then (v 1 : ℕ) else (v 0 : ℕ)) + (Sp : ℕ)*k - (Sp : ℕ)/2⟩

/-- The physical grid uses canonical meetings of the actual roads in the
same primary world; the two windows are centered at their nominal intersection. -/
def corridorGrid (I : Run P p S) (o : Fin 2) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) : CorridorGrid I :=
  let A := fun k => road I o (corridorLabel Sp v 0 k)
  let B := fun l => road I o (corridorLabel Sp v 1 l)
  let meet := fun k l ω =>
    let c : ℤ × ℤ := ((corridorLabel Sp v 1 l).index, (corridorLabel Sp v 0 k).index)
    let a := centerLevel I o (corridorLabel Sp v 0 k) c ω - 1/2
    let b := centerLevel I o (corridorLabel Sp v 1 l) c ω - 1/2
    Recipes.Primary.meetPair (A k ω) (B l ω) (a-4) (a+4) (b-4) (b+4)
  { A := A, B := B
    gA := fun k => gauge hPF hp hMoment hμ I o (corridorLabel Sp v 0 k)
    gB := fun l => gauge hPF hp hMoment hμ I o (corridorLabel Sp v 1 l)
    mA := fun k l ω => (meet k l ω).1
    mB := fun k l ω => (meet k l ω).2 }

/-- **The exterior occurrence**: a vertex on the
incoming/outgoing road strictly beyond the observed height face, at the h-level
`K(|a|+|b|)` beyond the test slab, `K = margin + 100(8H+21)`, i.e. at a bounded parameter
distance from the cut windows. Its arms to the
attachment centers lie in the envelope windows, which `sourceDesign` scales by
`exteriorGeometryFactor`, and so does the corridor spacing. -/
def exterior (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType)
    (z : Site) (out : Bool) (ω : I.Ω) : ℤ :=
  let l := shiftLabel (if out then ty.outgoing else ty.incoming) z
  let x := Gauges.meshPoint I (world o) (toPlane (Gauges.displacement I (copy I o l) ω))
  let a := I.f.h (Recipes.Output.outputDirection I.plan.g o)
  let b := I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o))
  let level := (if out then (ty.slabHigh : ℝ) else (ty.slabLow : ℝ)) +
    (siteVec z).1*a + (siteVec z).2*b +
    (if out then 1 else -1)*(D.margin + 100*(8*I.plan.H+21))*(|a|+|b|)
  let u := if l.family = 0 then (level-x.2*b)/a-x.1 else (level-x.1*a)/b-x.2
  if out then ⌈cutParameter (road I o l ω) u⌉ else ⌊cutParameter (road I o l ω) u⌋

/-- A vertex beyond the longitudinal face of the observed CELL BOX, by the
fixed clock distance 100(8H+21). In the road's coordinates the face is its
longitudinal cell coordinate minus the nominal origin. No h-slope is inverted.
It is not used as the corridor exterior: its arms are at least `3Q` long and
outside every envelope window. -/
def clockExterior (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType)
    (z : Site) (out : Bool) (ω : I.Ω) : ℤ :=
  let l := shiftLabel (if out then ty.outgoing else ty.incoming) z
  let x := Gauges.meshPoint I (world o) (toPlane (Gauges.displacement I (copy I o l) ω))
  let c : ℝ := if l.family = 0 then (siteVec z).1 else (siteVec z).2
  let origin : ℝ := if l.family = 0 then x.1 else x.2
  let face := c + (if out then 1 else -1)*(ty.box + D.margin + 2 : ℕ)
  let u := face-origin + (if out then 1 else -1)*100*(8*I.plan.H+21)
  if out then ⌈cutParameter (road I o l ω) u⌉ else ⌊cutParameter (road I o l ω) u⌋

/-- All spatial primitive coordinates observed by the sparse test family.
Phase coordinates are parameters throughout. -/
def observed (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType)
    (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) : Set I.Coord :=
  {i | i ∈ spatialSet I ∧ ∃ w : Site, cell I o i ∈ testCells D I o ty (sparseSite Sp v w)}

/-- Finite grid paths avoiding the observation halo. The infimum below is
in the actual environment; it is not a new hypothesis about a network. -/
def exteriorWalk (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType)
    (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) {x y : ℤ × ℤ} (γ : grid.Walk x y) : Prop :=
  ∀ k, k ≤ γ.length → ∀ w : Site,
    let u := sourceFrame I o ((1/(I.n : ℝ)) • toPlane (γ.getVert k))
    (⌊u 0⌋,⌊u 1⌋) ∉ testCells {D with margin := D.margin+2} I o ty (sparseSite Sp v w)

/-- Exterior corrected passage value between two vertex portals. The
allowed path class is explicit and countable. -/
def detour (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType)
    (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (ω : I.Ω) (x y : ℤ × ℤ) (gx gy : ℝ) : ℝ :=
  (⨅ γ : grid.Walk x y, if exteriorWalk D I o ty Sp v γ then
    ((walkCost (environment I o ω) γ : ℝ) - I.f.h (toPlane y-toPlane x) - gy + gx : EReal)
      else ⊤).toReal / I.β

/-- Actual corridor terms, including exterior attachments; all gauges and
costs are in the template's own environment. -/
def rawTerm (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType)
    (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (e : CorridorTerm) (ω : I.Ω) : ℝ :=
  let ω := withPhases I π ω
  let C := corridorGrid hPF hp hMoment hμ I o Sp v
  match e with
  | .segA k l =>
    (P2.rawOccurrenceCost I.f.h (environment I o ω) (C.A k ω) (C.mA k l ω) (C.mA k (l+1) ω) -
      C.gA k ω (C.mA k (l+1) ω) + C.gA k ω (C.mA k l ω)) / I.β
  | .segB l k =>
    (P2.rawOccurrenceCost I.f.h (environment I o ω) (C.B l ω) (C.mB k l ω) (C.mB (k+1) l ω) -
      C.gB l ω (C.mB (k+1) l ω) + C.gB l ω (C.mB k l ω)) / I.β
  | .turn k l => (C.gA k ω (C.mA k l ω)-C.gB l ω (C.mB k l ω)) / I.β
  | .entry w =>
    let z := sparseSite Sp v w
    let l := shiftLabel ty.incoming z
    let u := exterior D I o ty z false ω
    let q := portalSW w
    detour D I o ty Sp v ω ((C.A q.1 ω).1.1 (C.mA q.1 q.2 ω))
      ((road I o l ω).1.1 u) (C.gB q.2 ω (C.mB q.1 q.2 ω))
      (gauge hPF hp hMoment hμ I o l ω u)
  | .exit w =>
    let z := sparseSite Sp v w
    let l := shiftLabel ty.outgoing z
    let u := exterior D I o ty z true ω
    let q := portalNE w
    detour D I o ty Sp v ω ((road I o l ω).1.1 u)
      ((C.A q.1 ω).1.1 (C.mA q.1 q.2 ω)) (gauge hPF hp hMoment hμ I o l ω u)
      (C.gA q.1 ω (C.mA q.1 q.2 ω))

/-- Explicit version which reads only unobserved coordinates. Fixed-template
a.e. agreement with `rawTerm` is established separately. -/
def term (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType)
    (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (e : CorridorTerm) : I.Ω → ℝ :=
  signedKernel (I.Q F) (observed D I o ty Sp v)ᶜ
    (rawTerm hPF hp hMoment hμ D I o ty Sp v π e)

/-- The signed endpoint calibration difference in the same environment.
Its signed expectation, not its absolute expectation, is bounded uniformly
in the square size. -/
def endpoint (I : Run P p S) (o : Fin 2) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (L : ℝ) (x : P4.Plane)
    (ω : I.Ω) : ℝ := by
  let ξ := withPhases I π ω
  let C := corridorGrid hPF hp hMoment hμ I o Sp v
  let p := C.pt ξ (squareLow L x)
  let q := C.pt ξ (squareHigh L x)
  exact -(Calibration.graphIncrement (Gauges.calibration hPF hp hMoment hμ I.f) (environment I o ξ) p q -
    I.f.h (q.val - p.val) - C.endGauge ξ (squareHigh L x) +
      C.startGauge ξ (squareLow L x)) / I.β

end AhlbergHoffman.Strict.R415.Closure.RealizedAccess
