/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Gauges
import Mathlib.Tactic

/-! # The physical signed link family on the common world

The variational class
retains fractional wall occurrences and the traversal order of every path
segment. Only wall bookkeeping is signed; physical traversals always have
their nonnegative physical costs. The extended infimum keeps an empty class
at top. `X` is its real-valued numerical representative, before division by
beta. Its agreement with a finite attained physical minimum is a separate theorem
at the scheduled large scales, not a postulated optimizer.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Links

open Integrator

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- The `(v,B)` coordinates (or their transposed counterpart) in scaled
space. The world start is subtracted in microscopic coordinates first. -/
def coordinates (I : Run P p S) (w : WorldKey) (x : Plane) : ℝ × ℝ :=
  let y := I.plan.g.frame ((1 / (I.n : ℝ)) • (x - toPlane (Gauges.origin w)))
  let o := Gauges.orientation w
  (y o - (I.plan.g.s : ℝ) * y (Gauges.transverse o), y (Gauges.transverse o))

/-- Extraction/access use (A,B) coordinates; the link band uses (v,B).
Its row height is precisely the transverse expression ξ₂+sξ₁ used by
the extraction hysteresis. -/
theorem coordinates_eq_meshPoint (I : Run P p S) (w : WorldKey) (x : Plane) :
    coordinates I w x =
      ((1 - (I.plan.g.s : ℝ)^2) * (Gauges.meshPoint I w x).1,
        (Gauges.meshPoint I w x).2 + (I.plan.g.s : ℝ) * (Gauges.meshPoint I w x).1) := by
  have hd : (1 - (I.plan.g.s : ℝ)^2) ≠ 0 :=
    (Deterministic.Slots.shear_den_pos (I.plan.g.s : ℝ)
      (by exact_mod_cast I.plan.g.s_pos.le)
      (Deterministic.Slots.geometry_s_lt_real I.plan.g)).ne'
  rw [Gauges.meshPoint_eq]
  dsimp only [coordinates]
  apply Prod.ext
  · dsimp only
    field_simp
  · dsimp only
    field_simp
    ring

/-- Start-relative coordinate of an ABSOLUTELY indexed canonical wall. -/
def columnCoordinate (I : Run P p S) (w : WorldKey) (j : ℤ) : ℝ :=
  (j : ℝ) - Gauges.originColumn I w

@[simp] theorem columnCoordinate_worldKey_zero (I : Run P p S) (kind : WorldKind)
    (o : Fin 2) (j : ℤ) : columnCoordinate I (Gauges.worldKey kind o 0) j = j := by
  rw [columnCoordinate, Gauges.originColumn_worldKey_zero, sub_zero]

theorem columnCoordinate_transitionWorld (I : Run P p S) (o side : Fin 2) (i j : ℤ) :
    columnCoordinate I (Gauges.transitionWorld I o side i) j = (j : ℝ) - i := by
  simp only [columnCoordinate, Gauges.transitionWorld, Gauges.originColumn_worldKey_period]

def wall (I : Run P p S) (w : WorldKey) (j : ℤ) (ω : I.Ω) : ParametrizedWalk :=
  Gauges.road I w (Gauges.wallCopy I w j) ω

/-- First occurrence of the nominal row height, with the actual wall phase
and origin subtracted. This is `c_{j,k}`; it includes pauses. -/
def center (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) : ℝ :=
  cutParameter (wall I w j ω)
    (row - (coordinates I w (toPlane (Gauges.displacement I (Gauges.wallCopy I w j) ω))).2)

/-- Ordered physical edge segments, including repeated traversals. -/
def segments {x y : MetricGraphPoint} : MetricGraphWalk x y → List (Plane × Plane)
  | .nil _ => []
  | .cons (y := z) _ tail => (x.val, z.val) :: segments tail

def segmentPoint (s : Plane × Plane) (θ : unitInterval) : Plane :=
  (1 - (θ : ℝ)) • s.1 + (θ : ℝ) • s.2

/-- The actual bounded-window crossing class. The extra nominal windows
are wider than the physical band plus road tracking error; on tracked
inputs they retain every competitor. All segment interiors and all
ordered pairs are tested, including within a single segment. -/
structure Crossing (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) where
  leftOccurrence : ℝ
  rightOccurrence : ℝ
  left_window : |(wall I w j ω).1.2 leftOccurrence -
    (wall I w j ω).1.2 (center I w j row ω)| ≤ (I.plan.g.s : ℝ) / 25
  right_window : |(wall I w (j + 1) ω).1.2 rightOccurrence -
    (wall I w (j + 1) ω).1.2 (center I w (j + 1) row ω)| ≤ (I.plan.g.s : ℝ) / 25
  path : MetricGraphWalk (Roads.walkPointGraph (wall I w j ω) leftOccurrence)
    (Roads.walkPointGraph (wall I w (j + 1) ω) rightOccurrence)
  endpoint_band : ∀ x ∈ ({walkPoint (wall I w j ω) leftOccurrence,
    walkPoint (wall I w (j + 1) ω) rightOccurrence} : Set Plane),
    |(coordinates I w x).2 - row| ≤ (I.plan.g.s : ℝ) / 50
  endpoint_strip : ∀ x ∈ ({walkPoint (wall I w j ω) leftOccurrence,
    walkPoint (wall I w (j + 1) ω) rightOccurrence} : Set Plane),
    (columnCoordinate I w j) * (1 - (I.plan.g.s : ℝ)^2) - (I.plan.g.s : ℝ) / 20 ≤ (coordinates I w x).1 ∧
    (coordinates I w x).1 ≤ ((columnCoordinate I w j) + 1) * (1 - (I.plan.g.s : ℝ)^2) + (I.plan.g.s : ℝ) / 20
  endpoint_drawdown : (coordinates I w (walkPoint (wall I w j ω) leftOccurrence)).1 -
    (I.plan.g.s : ℝ) / 20 ≤ (coordinates I w (walkPoint (wall I w (j + 1) ω) rightOccurrence)).1
  band : ∀ (i : Fin (segments path).length) (θ : unitInterval),
    |(coordinates I w (segmentPoint ((segments path).get i) θ)).2 - row| ≤ (I.plan.g.s : ℝ) / 50
  strip : ∀ (i : Fin (segments path).length) (θ : unitInterval),
    (columnCoordinate I w j) * (1 - (I.plan.g.s : ℝ)^2) - (I.plan.g.s : ℝ) / 20 ≤
      (coordinates I w (segmentPoint ((segments path).get i) θ)).1 ∧
    (coordinates I w (segmentPoint ((segments path).get i) θ)).1 ≤
      ((columnCoordinate I w j) + 1) * (1 - (I.plan.g.s : ℝ)^2) + (I.plan.g.s : ℝ) / 20
  drawdown : ∀ (i k : Fin (segments path).length) (θ φ : unitInterval),
    (i.val < k.val ∨ (i = k ∧ θ ≤ φ)) →
    (coordinates I w (segmentPoint ((segments path).get i) θ)).1 - (I.plan.g.s : ℝ) / 20 ≤
      (coordinates I w (segmentPoint ((segments path).get k) φ)).1

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- Gauge at a marked wall occurrence. All occurrences of a label use the
same fixed offset average. -/
def markedGauge (I : Run P p S) (w : WorldKey) (j : ℤ) (ω : I.Ω) (k : ℤ) : ℝ :=
  Gauges.gauge hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, k, 0) ω

def interpolatedGauge (I : Run P p S) (w : WorldKey) (j : ℤ) (ω : I.Ω) (u : ℝ) : ℝ :=
  P2.interpolatedGauge I.f.h (Gauges.environment I w ω) (wall I w j ω)
    (markedGauge hPF hp hMoment hμ I w j ω) u

/-- Center-adjusted physical crossing cost after cancellation of the two
attachment gauges. This is the link objective itself, not a defect
or a normalized surrogate. Physical costs retain original units. -/
def cost (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (c : Crossing I w j row ω) : ℝ :=
  P2.rawOccurrenceCost I.f.h (Gauges.environment I w ω) (wall I w j ω)
      (center I w j row ω) c.leftOccurrence +
    ((metricGraphWalkCost (Gauges.environment I w ω) c.path : ℝ) -
      I.f.h (walkPoint (wall I w (j + 1) ω) c.rightOccurrence -
        walkPoint (wall I w j ω) c.leftOccurrence)) +
    P2.rawOccurrenceCost I.f.h (Gauges.environment I w ω) (wall I w (j + 1) ω)
      c.rightOccurrence (center I w (j + 1) row ω) +
    interpolatedGauge hPF hp hMoment hμ I w j ω (center I w j row ω) -
    interpolatedGauge hPF hp hMoment hμ I w (j + 1) ω (center I w (j + 1) row ω)

/-- Extended physical infimum, with the honest top value on an empty
crossing class. Finiteness, attainment, measurable local versions and the
vertex-endpoint reduction are separate theorems. -/
def infimum (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) : EReal :=
  ⨅ c : Crossing I w j row ω, (cost hPF hp hMoment hμ I w j row ω c : EReal)

/-- Full column/row numerical link field, at row spacing `1/phaseSize`.
Its equality with the attained minimum is required on the scheduled
full-probability tracked-input event. Empty/infinite extended values are
not interpreted as physical paths by this numerical projection.
Consumers need measurability, fixed support, row covariance and entire-column
independence; these are proved separately. -/
def rowValue (I : Run P p S) (w : WorldKey) (j k : ℤ) (ω : I.Ω) : ℝ :=
  (infimum hPF hp hMoment hμ I w j ((k : ℝ) / (I.plan.phaseSize : ℝ)) ω).toReal

/-- The two primary orientations, repeated if the finite type inventory is
larger. A numeric condition `2 ≤ plan.links` makes `primaryLink` select the
two distinct orientations. -/
def templateOrientation (I : Run P p S) (a : Fin (I.plan.links : ℕ)) : Fin 2 :=
  ⟨a.val % 2, Nat.mod_lt _ (by norm_num)⟩

/-- Index of each primary direction in the finite link-type list.
This is deterministic; it adds no spatial input. Its orientation identity
uses only the numeric condition `2 ≤ plan.links`. -/
def primaryLink (I : Run P p S) (o : Fin 2) : Fin (I.plan.links : ℕ) :=
  ⟨o.val % (I.plan.links : ℕ), Nat.mod_lt _ I.plan.links.pos⟩

/-- Actual unnormalized link at slot i's midpoint row `(i+1/2)s`, on the
ONE world, for the finite type's primary orientation. No division by beta
occurs here. The analytic cap consumers use `X a 0`; physical slots use
`X a i`. Equality to the row field follows when phase denominators
are cleared. Measurability/locality and attainment are not assumed. -/
def X (I : Run P p S) (a : Fin (I.plan.links : ℕ)) (i : ℤ) (ω : I.Ω) : ℝ :=
  let w := Gauges.worldKey WorldKind.primary (templateOrientation I a) 0
  (infimum hPF hp hMoment hμ I w i (((i : ℝ) + 1/2) * (I.plan.g.s : ℝ)) ω).toReal

end Gauged
end AhlbergHoffman.Strict.R415.Recipes.Links
