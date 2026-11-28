/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Integrator.Frames
public import AhlbergHoffman.Strict.R415.Integrator.Data
public import AhlbergHoffman.Strict.R415.P2.Gauge.Interpolation
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

/-! # World-based road anchors and the four gauge recipes

Every random function below has domain `I.Ω`. Labels prescribe a road copy,
a marked period and an occurrence offset inside its closed period window.
Clamping the occurrence offset to that window also includes its two marked
endpoints, so every natural-number label denotes an actual road point.

The completed environment of an inserted baseline is reused precisely when
its entire tracking tube is retained by both environments. Otherwise the
label denotes the given road rule in the comparison environment, with the
same independently indexed private seed copy. This realizes a family of
additional road anchors in each world, without comparing unrelated weights
along the physical road. The canonical wall labels use their own world.

This module defines the recipes. Uniform local comparison and envelope
estimates are separate theorems; they are not asserted by a definition.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Gauges

open Integrator

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- A world key stores its orientation in the first coordinate's parity;
the quotient and the second coordinate store its actual translated start. -/
def orientation (w : WorldKey) : Fin 2 := ⟨(w.2.1 % 2).toNat, by omega⟩

def origin (w : WorldKey) : ℤ × ℤ := (w.2.1 / 2, w.2.2)

def worldKey (kind : WorldKind) (o : Fin 2) (z : ℤ × ℤ) : WorldKey :=
  (kind, (2 * z.1 + o.val, z.2))

/-- The orientation encoded in a physical world start is unchanged by decoding. -/
theorem orientation_worldKey (kind : WorldKind) (o : Fin 2) (z : ℤ × ℤ) :
    orientation (worldKey kind o z) = o := by
  apply Fin.ext
  have ho := o.isLt
  simp only [orientation, worldKey]
  omega

theorem origin_worldKey (kind : WorldKind) (o : Fin 2) (z : ℤ × ℤ) :
    origin (worldKey kind o z) = z := by
  apply Prod.ext
  · have ho := o.isLt
    simp only [origin, worldKey]
    omega
  · rfl

/-- Per-slot transition completion, with orientation separate from its physical
start. The primary and baseline completions are global. -/
def transitionWorld (I : Run P p S) (o side : Fin 2) (k : ℤ) : WorldKey :=
  worldKey (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o (k • I.periods o)

def transverse (o : Fin 2) : Fin 2 := ⟨1 - o.val, by omega⟩

def phaseFraction (I : Run P p S) (a : Fin (I.plan.phaseSize : ℕ)) : ℝ :=
  (a.val : ℝ) / (I.plan.phaseSize : ℝ)

/-- The lattice displacement of a rational offset. Divisibility side
conditions make this exactly `a/m` times the microscopic period. -/
def offsetVector (I : Run P p S) (z : ℤ × ℤ) (a : Fin (I.plan.phaseSize : ℕ)) : ℤ × ℤ :=
  (a.val * z.1 / (I.plan.phaseSize : ℕ), a.val * z.2 / (I.plan.phaseSize : ℕ))

def copyOrientation (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize) : Fin 2 :=
  match r.2 with
  | .inl _ => 0
  | .inr _ => 1

def periodCoordinates (I : Run P p S) (z : ℤ × ℤ) : ℝ × ℝ :=
  let y := abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane z)
  (y 0, y 1)

/-- Formula compatibility for the shared inverse shear. -/
theorem periodCoordinates_eq (I : Run P p S) (z : ℤ × ℤ) :
    periodCoordinates I z =
      let y := I.plan.g.frame ((1 / (I.n : ℝ)) • toPlane z)
      ((y 0 - (I.plan.g.s : ℝ) * y 1) / (1 - (I.plan.g.s : ℝ)^2),
        (y 1 - (I.plan.g.s : ℝ) * y 0) / (1 - (I.plan.g.s : ℝ)^2)) := by
  simp only [periodCoordinates, abFrame_zero, abFrame_one]

/-- Normalize a position-class representative into the half-open longitudinal
period. In particular the canonical wall class `jA mod ZB` has nominal origin
`jA`, rather than an arbitrary longitudinal translate. -/
def normalizedPosition (I : Run P p S) (o : Fin 2) (z : ℤ × ℤ) : ℤ × ℤ :=
  z - ⌊if o = 0 then (periodCoordinates I z).1 else (periodCoordinates I z).2⌋ • I.periods o

/-- Road-position classes store ABSOLUTE nominal lattice positions. A world's
start indexes its independent completion; it is not added again to a road's
position. This matches the spatial/position shift of
`Output.copyShift`, including per-slot transition worlds. -/
def copyOrigin (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize) : ℤ × ℤ :=
  match r.2 with
    | .inl q => normalizedPosition I 0 (Quotient.out q)
    | .inr q => normalizedPosition I 1 (Quotient.out q)

/-- Phase-free nominal origin, including the comparison mesh's offset.
It is deterministic, before the sample. -/
def nominalOrigin (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize) : ℤ × ℤ :=
  copyOrigin I r + offsetVector I (I.periods (transverse (orientation r.1.1))) r.1.2.1

/-- Relative wall phase at its spatially stored seed. Non-wall road rules
have the prescribed deterministic longitudinal phase zero. -/
def phase (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize) (ω : I.Ω) :
    Fin (I.plan.phaseSize : ℕ) :=
  if r.1.2.2 = RoadKind.wall then World.phases r.1.1 ω (copyOrigin I r)
  else ⟨0, I.plan.phaseSize.pos⟩

theorem measurable_phase (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize) :
    Measurable (phase I r) := by
  unfold phase
  split
  · exact (measurable_pi_apply (copyOrigin I r)).comp (World.measurable_phases r.1.1)
  · exact measurable_const

def displacement (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize) (ω : I.Ω) : ℤ × ℤ :=
  nominalOrigin I r + offsetVector I (I.periods (copyOrientation I r)) (phase I r ω)

/-- Scaled `(A,B)` coordinates relative to the world's actual start. -/
def meshPoint (I : Run P p S) (w : WorldKey) (x : Plane) : ℝ × ℝ :=
  let y := abFrame I.plan.g ((1 / (I.n : ℝ)) • (x - toPlane (origin w)))
  (y (orientation w), y (transverse (orientation w)))

/-- The shared frame has the previous explicit coordinate formula. -/
theorem meshPoint_eq (I : Run P p S) (w : WorldKey) (x : Plane) :
    meshPoint I w x =
      let y := I.plan.g.frame ((1 / (I.n : ℝ)) • (x - toPlane (origin w)))
      let o := orientation w
      ((y o - (I.plan.g.s : ℝ) * y (transverse o)) / (1 - (I.plan.g.s : ℝ)^2),
        (y (transverse o) - (I.plan.g.s : ℝ) * y o) / (1 - (I.plan.g.s : ℝ)^2)) := by
  let y := (1 / (I.n : ℝ)) • (x - toPlane (origin w))
  have h (o : Fin 2) : abFrame I.plan.g y o =
      (I.plan.g.frame y o - (I.plan.g.s : ℝ) * I.plan.g.frame y (transverse o)) /
        (1 - (I.plan.g.s : ℝ)^2) := by
    fin_cases o
    · exact abFrame_zero I.plan.g y
    · exact abFrame_one I.plan.g y
  have ht (o : Fin 2) : transverse (transverse o) = o := by fin_cases o <;> rfl
  refine Prod.ext (h (orientation w)) ?_
  have h₂ := h (transverse (orientation w))
  rw [ht] at h₂
  exact h₂

/-- Deterministic retained regions, including each common baseline's own
narrow tube. The roles exhaust
`WorldKind`; the access world retains the original environment. -/
def retainedRegion (I : Run P p S) (w : WorldKey) : Set Plane :=
  let s : ℝ := I.plan.g.s
  if w.1 = WorldKind.primary then {x | |(meshPoint I w x).2| ≤ 3 * s}
  else if w.1 = WorldKind.spare ∨ w.1 = WorldKind.spareBaseline then
    {x | |(meshPoint I w x).2 - 10 * s| ≤ 4 * (s / 1000)}
  else if w.1 = WorldKind.primaryBaseline then
    {x | |(meshPoint I w x).2| ≤ 4 * (s / 1000)}
  else if w.1 = WorldKind.incoming ∨ w.1 = WorldKind.outgoing then
    {x | -3 * s ≤ (meshPoint I w x).2 ∧ (meshPoint I w x).2 ≤ 13 * s}
  else Set.univ

def retained (I : Run P p S) (w : WorldKey) : Set Edge :=
  {e | ∀ x y : ℤ × ℤ, e.1 = s(x, y) →
    toPlane x ∈ retainedRegion I w ∧ toPlane y ∈ retainedRegion I w}

def environment (I : Run P p S) (w : WorldKey) (ω : I.Ω) : Config :=
  World.environment (retained I w) w ω

/-- Every edge intersecting the complete nominal tracking tube of a copy.
This deterministic set is used only to decide whether a preserved baseline
completion can be reused; it is not a random support assumption. -/
def trackingEdges (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize) : Set Edge :=
  {e | ∃ x y : ℤ × ℤ, e.1 = s(x, y) ∧ ∃ t : ℝ, ∃ θ : unitInterval,
    ‖I.plan.g.frame ((1 / (I.n : ℝ)) •
      ((1 - (θ : ℝ)) • toPlane x + (θ : ℝ) • toPlane y - toPlane (nominalOrigin I r)) -
      t • (if copyOrientation I r = 0 then Roads.directionA I.plan.g else Roads.directionB I.plan.g))‖ ≤
      (I.plan.g.s : ℝ) / 1000}

/-- Use an original private baseline completion only when its whole tracking
tube is retained in the comparison world. Other labels are actual copies
of the same input rule in that comparison world. -/
def inputWorld (I : Run P p S) (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize) : WorldKey :=
  if trackingEdges I r ⊆ retained I r.1.1 ∩ retained I w then r.1.1 else w

/-- Private road-position indices follow the actual phase displacement.
The spatial private indices are subsequently shifted by `World.road`. -/
def seedCopy (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize) (z : ℤ × ℤ) :
    RoadCopy I.periods I.plan.phaseSize :=
  (r.1, match r.2 with
    | .inl _ => .inl (z : RoadPosition (I.periods 0))
    | .inr _ => .inr (z : RoadPosition (I.periods 1)))

/-- The translated road at a fixed (deterministic) phase. -/
def roadAtPhase (I : Run P p S) (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize)
    (a : Fin (I.plan.phaseSize : ℕ)) : I.Ω → ParametrizedWalk :=
  let z := nominalOrigin I r + offsetVector I (I.periods (copyOrientation I r)) a
  let w' := inputWorld I w r
  match r.2 with
  | .inl _ => World.road I.roads.2.1 (retained I w') w' (seedCopy I r z) z
  | .inr _ => World.road I.roads.2.2 (retained I w') w' (seedCopy I r z) z

/-- Translated input road, on the common world. Phase changes
translate the weights, private spatial inputs, and private position class.
Its input marginal, tracking and local records must be proved using the
world projections, at each fixed phase. -/
def road (I : Run P p S) (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize)
    (ω : I.Ω) : ParametrizedWalk := roadAtPhase I w r (phase I r ω) ω

/-- Local occurrence offset decoded from a natural number. Every integer
offset occurs; the code does not refer to a global occurrence origin. -/
def occurrenceOffset (t : ℕ) : ℤ := if t % 2 = 0 then (t / 2 : ℕ) else -((t + 1) / 2 : ℕ)

/-- A point in the labeled closed marked period. Integer offsets enumerate
all vertex occurrences in that period; the clamp also supplies its endpoints. -/
def anchorParameter (I : Run P p S) (l : I.Λ) (ω : I.Ω) : ℝ :=
  let R := road I (labelWorld l) l.2.1 ω
  let k := l.2.2.1
  let a := cutParameter R k
  let b := cutParameter R (k + 1)
  max a (min ((⌊a⌋ + occurrenceOffset l.2.2.2 : ℤ) : ℝ) b)

def anchor (I : Run P p S) (l : I.Λ) (ω : I.Ω) : MetricGraphPoint :=
  Roads.walkPointGraph (road I (labelWorld l) l.2.1 ω) (anchorParameter I l ω)

theorem anchorParameter_zero (I : Run P p S) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (k : ℤ) (ω : I.Ω) :
    anchorParameter I (w, r, k, 0) ω = cutParameter (road I w r ω) k := by
  dsimp only [anchorParameter, occurrenceOffset]
  norm_num only [Nat.zero_mod, ite_true, Nat.zero_div, Nat.cast_zero, add_zero]
  exact max_eq_left ((min_le_left _ _).trans (Int.floor_le _))

/-- Deterministic nominal point of a label. Its entire marked period, phase
range and all occurrence labels remain within a fixed distance of this point. -/
def nominalPoint (I : Run P p S) (l : I.Λ) : Plane :=
  toPlane (nominalOrigin I l.2.1 + l.2.2.1 • I.periods (copyOrientation I l.2.1))

/-- Lexicographically first nearest index, with the lower integer chosen
at a tie. Registration is done once IN EACH offset mesh, independently of later label use.
Measurability is trivial (deterministic). The required locality estimates
are the uniform bounded-distance estimates for the registered anchors. -/
def registration (I : Run P p S) (a : Fin (I.plan.phaseSize : ℕ)) (l : I.Λ) : ℤ × ℤ :=
  let x := meshPoint I (labelWorld l) (nominalPoint I l)
  (⌈x.1 - 1/2⌉, ⌈x.2 - phaseFraction I a - 1/2⌉)

/-- Absolute column of the world start in the common frame. Registrations
are relative to that start, whereas wall-copy indices are absolute. -/
def originColumn (I : Run P p S) (w : WorldKey) : ℝ :=
  abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (origin w)) (orientation w)

/-- Absolute wall index above the world's local column zero. The rounding
also handles nonintegral lattice starts; period-aligned starts are exact. -/
def absoluteStartColumn (I : Run P p S) (w : WorldKey) : ℤ :=
  ⌊originColumn I w + 1 / 2⌋

theorem originColumn_worldKey_period (I : Run P p S) (kind : WorldKind)
    (o : Fin 2) (k : ℤ) : originColumn I (worldKey kind o (k • I.periods o)) = k := by
  have hp : toPlane (I.periods o) = (I.n : ℝ) •
      (if o = 0 then Roads.directionA I.plan.g else Roads.directionB I.plan.g) := by
    fin_cases o
    · exact Classical.choose_spec I.roads.2.1.period_lattice
    · exact Classical.choose_spec I.roads.2.2.period_lattice
  have hd : abFrame I.plan.g
      (if o = 0 then Roads.directionA I.plan.g else Roads.directionB I.plan.g) = Pi.single o 1 := by
    fin_cases o
    · exact abFrame_directionA I.plan.g
    · exact abFrame_directionB I.plan.g
  simp only [originColumn, origin_worldKey, orientation_worldKey, R418.toPlane_zsmul,
    hp, smul_smul, map_smul, hd, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  field_simp

@[simp] theorem originColumn_worldKey_zero (I : Run P p S) (kind : WorldKind) (o : Fin 2) :
    originColumn I (worldKey kind o 0) = 0 := by
  simpa only [zero_smul, Int.cast_zero] using originColumn_worldKey_period I kind o 0

theorem absoluteStartColumn_worldKey_period (I : Run P p S) (kind : WorldKind)
    (o : Fin 2) (k : ℤ) : absoluteStartColumn I (worldKey kind o (k • I.periods o)) = k := by
  simp only [absoluteStartColumn, originColumn_worldKey_period, Int.floor_intCast_add]
  norm_num

@[simp] theorem absoluteStartColumn_worldKey_zero (I : Run P p S) (kind : WorldKind) (o : Fin 2) :
    absoluteStartColumn I (worldKey kind o 0) = 0 := by
  simp only [absoluteStartColumn, originColumn_worldKey_zero, zero_add]
  norm_num

/-- Canonical wall copy through a comparison-mesh column, with the two
orientation cases using their corresponding original input road. -/
def wallCopy (I : Run P p S) (w : WorldKey) (j : ℤ) : RoadCopy I.periods I.plan.phaseSize :=
  ((w, ⟨0, I.plan.phaseSize.pos⟩, RoadKind.wall),
    if orientation w = 0 then .inr ((j • I.periods 0 : ℤ × ℤ) : RoadPosition (I.periods 1))
    else .inl ((j • I.periods 1 : ℤ × ℤ) : RoadPosition (I.periods 0)))

/-- Fixed reference label near the indicated offset-mesh vertex. Reference
anchors are marked wall cuts; the bounded network comparisons also apply to
these additional anchors. The formula is deterministic and does not depend
on an inventory of other labels. -/
def reference (I : Run P p S) (w : WorldKey) (a : Fin (I.plan.phaseSize : ℕ))
    (z : ℤ × ℤ) : I.Λ :=
  let r := wallCopy I w (z.1 + absoluteStartColumn I w)
  let y := meshPoint I w (toPlane (nominalOrigin I r))
  (w, r, ⌈(z.2 : ℝ) + phaseFraction I a - y.2 - 1/2⌉, 0)

/-- The microscopic spatial location of each actual world primitive.
For edges the unordered average is independent of endpoint order. -/
def primitiveLocation (I : Run P p S) : I.Coord → Plane
  | .inl (_, e) => Sym2.lift ⟨(fun x y : ℤ × ℤ => (1/2 : ℝ) • (toPlane x + toPlane y)),
      by intro x y; change (1/2 : ℝ) • (toPlane x + toPlane y) = (1/2 : ℝ) • (toPlane y + toPlane x); rw [add_comm]⟩ e.1
  | .inr (.inl (_, i)) => I.U.location i
  | .inr (.inr (_, x)) => toPlane x

/-- Half-open coarse-cell assignment of every world primitive, including
private locations. Each primitive is assigned once; disjoint cells therefore
use disjoint independent product coordinates. The offset a translates the
comparison mesh, not the physical primitive. This map is deterministic. -/
def cell (I : Run P p S) (w : WorldKey) (a : Fin (I.plan.phaseSize : ℕ)) (i : I.Coord) : ℤ × ℤ :=
  let x := meshPoint I w (primitiveLocation I i)
  (⌊x.1⌋, ⌊x.2 - phaseFraction I a⌋)

section Calibration

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- Fix one of the proved edge-measurable calibrations for the supplied face;
all comparison worlds evaluate this SAME function on their own environments.
No Ahlberg and Hoffman theorem or regularity assumption is used. -/
def calibration (f : FlatFace μ) : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ :=
  Classical.choose (Calibration.exists_flatFace_calibration hPF p hp hMoment hμ f)

theorem calibration_spec (f : FlatFace μ) :
    Calibration.IsCalibration P f.h (calibration hPF hp hMoment hμ f) :=
  Classical.choose_spec (Calibration.exists_flatFace_calibration hPF p hp hMoment hμ f)

/-- The centered calibration at the actual labeled road occurrence, in its
comparison world's environment and in original physical cost units.
Consumers need integrability at each registered anchor and the local-increment
approximation; absolute calibration potentials themselves are not asserted
local. -/
def potential (I : Run P p S) (l : I.Λ) (ω : I.Ω) : ℝ :=
  Calibration.graphPotential (calibration hPF hp hMoment hμ I.f) (environment I (labelWorld l) ω)
    (anchor I l ω) - I.f.h (anchor I l ω).val

/-- Conditional-expectation formula for comparison with the explicit spatial
product version. Equality to the actual gauge is a.e., not pointwise. Phases
are held fixed while the spatial inputs are integrated. Consumers need its
finite phase support and spatial locality, labelwise comparison bounds, and
covariance; these are separate theorems, not assumptions of this definition. -/
def projectedGauge (I : Run P p S) (l : I.Λ) : I.Ω → ℝ :=
  let V := potential hPF hp hMoment hμ I
  let R := 8 * I.plan.H + 20
  let w := labelWorld l
  let mphase := Fields.phaseSigma (I := I)
  fun ω => (∑ a : Fin (I.plan.phaseSize : ℕ),
    let z := registration I a l
    ((I.Q F)[V l | mphase] ω +
      (I.Q F)[(fun ω => V l ω - V (reference I w a (z + (4 * (R : ℤ), 4 * (R : ℤ)))) ω) |
        World.observation {i | cell I w a i ∈ Fields.square R z} ⊔ mphase] ω -
      (I.Q F)[(fun ω => V l ω - V (reference I w a (z + (4 * (R : ℤ), 4 * (R : ℤ)))) ω) |
        mphase] ω)) / (I.plan.phaseSize : ℝ)

/-- The gauge with explicit spatial-product versions of its three
conditional expectations. Keeping phases as parameters gives exact finite
phase support, with the same pointwise formula at every deterministic phase
template. -/
def gauge (I : Run P p S) (l : I.Λ) : I.Ω → ℝ :=
  let V := potential hPF hp hMoment hμ I
  let R := 8 * I.plan.H + 20
  let w := labelWorld l
  let Φ := Fields.phaseCoordinates (I := I)
  fun ω => (∑ a : Fin (I.plan.phaseSize : ℕ),
    let z := registration I a l
    let Δ := fun ω => V l ω -
      V (reference I w a (z + (4 * (R : ℤ), 4 * (R : ℤ)))) ω
    (Recipes.Access.signedKernel (I.Q F) Φ (V l) ω +
      Recipes.Access.signedKernel (I.Q F)
        ({i | cell I w a i ∈ Fields.square R z} ∪ Φ) Δ ω -
      Recipes.Access.signedKernel (I.Q F) Φ Δ ω)) / (I.plan.phaseSize : ℝ)

end Calibration
end AhlbergHoffman.Strict.R415.Recipes.Gauges
