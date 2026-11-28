/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Integrator.ProductKernel
public import AhlbergHoffman.Strict.R415.World
public import AhlbergHoffman.Strict.R415.Recipes.Access.Selected
public import AhlbergHoffman.Strict.R415.P10.OrderedAssembly
public import AhlbergHoffman.Strict.R415.P7.Links.Matched
public import AhlbergHoffman.Strict.R415.P2.Gauge.Projection

/-! # Shared data for the eight construction hypotheses

These records contain data, not proofs of construction steps. In particular no record
inhabits the contraction theorem.

The fields are ordered: structural constants,
then `D`, `s`, `ε`, then the finite menu and geometry, then `C`, `c0` and thresholds,
then the input road pair. Both output directions use the same world.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Integrator

open P10

/-- Structural constants, chosen once for a face, before s and all caps. -/
structure Constants where
  CTr : ℝ
  ROut : ℝ
  C₁ : ℝ
  C₀ : ℝ
  Hstar : ℝ
  Gstar : ℝ
  Lstar : ℝ
  CV : ℝ

/-- Exactly the small-parameter requests made by OrderedAssembly. -/
structure Request (k : Constants) where
  D : ℕ+
  hD : 1000 * k.CTr ≤ (D : ℝ)
  hL : k.ROut ≤ 10 * (D : ℝ)
  η : ℝ
  hη : 0 < η
  s : ℚ
  hs : 0 < s
  hsη : (s : ℝ) < min η (1 / 10)
  ε : ℝ
  hε : 0 < ε
  hsD : (D : ℝ) * k.C₁ * s < 1 / 4
  hεD : (D : ℝ) * ε < 1 / 4

/-- Numerical choices and geometry, all before the scale or road law.
`e` is the extraction error; `ζ` is the matched-cap/primary error. -/
structure Plan {μ : PlaneNorm} (f : FlatFace μ) where
  g : RoadGeometry f
  /-- The single thin-diagram shape shared by extraction and selected access
  losses. Its matrix and numeric bounds are chosen before the input roads. -/
  thinShape : Recipes.Access.ThinShape
  phaseSize : ℕ+
  links : ℕ+
  M₀ : ℝ
  J : ℕ+
  ζ : ℝ
  δ : ℝ
  Kδ : ℝ
  A : ℝ
  c : ℝ
  e : ℝ
  T : ℝ
  C : ℝ
  a₀ : ℝ
  ν : ℝ
  q : ℕ
  lengthPower : ℕ
  H : ℕ
  Cnet : ℝ

/-- A schedule of choices with a uniform quantifier order. -/
structure Schedule (μ : PlaneNorm) where
  constants : FlatFace μ → Constants
  plan : (f : FlatFace μ) → Request (constants f) → Plan f
  threshold : (f : FlatFace μ) → Request (constants f) →
    (C c₀ : ℝ) → 0 < C → 0 < c₀ → ℕ+ × ℕ+

/-- One admitted input, on the progression and doubled initialization cap.
No scale, direction or private-field default is used on an invalid input. -/
structure Run {μ : PlaneNorm} (P : Measure Config) [IsProbabilityMeasure P]
    (p : ℝ) (S : Schedule μ) where
  f : FlatFace μ
  request : Request (S.constants f)
  C : ℝ
  c₀ : ℝ
  hC : 0 < C
  hc₀ : 0 < c₀
  n : ℕ+
  divisible : ((S.threshold f request C c₀ hC hc₀).1 : ℕ) ∣ (n : ℕ)
  large : (S.threshold f request C c₀ hC hc₀).2 ≤ n
  roads : RoadPair P f (S.plan f request).g n
  lower : c₀ ≤ pairMean P f (S.plan f request).g n roads
  upper : pairMean P f (S.plan f request).g n roads ≤
    2 * C * (n : ℝ) ^ initializationExponent p

namespace Run

variable {μ : PlaneNorm} {P : Measure Config} [IsProbabilityMeasure P]
  {p : ℝ} {S : Schedule μ} (I : Run P p S)

abbrev plan := S.plan I.f I.request
abbrev constants := S.constants I.f
abbrev U := I.roads.1

/-- The microscopic periods already certified by the two input roads. -/
def periods : Fin 2 → ℤ × ℤ :=
  Fin.cases (Classical.choose I.roads.2.1.period_lattice)
    (fun _ => Classical.choose I.roads.2.2.period_lattice)

abbrev Ω := World I.U I.periods I.plan.phaseSize
abbrev Λ := Label I.periods I.plan.phaseSize
abbrev Coord := Primitive I.U I.periods I.plan.phaseSize

def Q (F : Measure ℝ≥0) : Measure I.Ω := World.law I.U I.periods I.plan.phaseSize F

instance (F : Measure ℝ≥0) [IsProbabilityMeasure F] : IsProbabilityMeasure (I.Q F) := by
  unfold Q
  infer_instance

def β : ℝ := pairMean P I.f I.plan.g I.n I.roads
def N : ℕ := (I.n : ℕ) ^ I.plan.lengthPower

theorem β_pos : 0 < I.β := I.hc₀.trans_le I.lower
theorem N_pos : 1 ≤ I.N := one_le_pow₀ I.n.pos

end Run

/-- Random fields on the common world. Gauge references are fixed once;
there is no inventory parameter in the definition of a label's gauge. -/
structure Fields {μ : PlaneNorm} {P : Measure Config} [IsProbabilityMeasure P]
    {p : ℝ} {S : Schedule μ} (I : Run P p S) where
  registration : Fin (I.plan.phaseSize : ℕ) → I.Λ → ℤ × ℤ
  potential : I.Λ → I.Ω → ℝ
  reference : WorldKey → Fin (I.plan.phaseSize : ℕ) → (ℤ × ℤ) → I.Λ
  cell : WorldKey → Fin (I.plan.phaseSize : ℕ) → I.Coord → ℤ × ℤ
  /-- Link family indexed by link type and slot (period) `i`, as in `L_i = X_i/β + E_i`.
  The numerical cap uses the slot-0 representatives `fun a => X a 0`. -/
  X : Fin (I.plan.links : ℕ) → ℤ → I.Ω → ℝ
  primaryLink : Fin 2 → Fin (I.plan.links : ℕ)
  baseline : Fin 2 → ℤ → I.Ω → ℝ
  error : Fin 2 → ℤ → I.Ω → ℝ
  tail : Fin (I.plan.links : ℕ) → I.Ω → ℝ≥0∞
  good : Set I.Ω
  transition : Fin 2 → Fin 2 → ℤ → I.Ω → ℝ
  charge : ℝ → Fin 2 → ℤ → I.Ω → ℝ
  output : ℝ → Fin 2 → I.Ω → ParametrizedWalk

namespace Fields

variable {μ : PlaneNorm} {P : Measure Config} [IsProbabilityMeasure P]
  {p : ℝ} {S : Schedule μ} {I : Run P p S} (v : Fields I)

def square (H : ℕ) (z : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {u | |u.1 - z.1| ≤ H ∧ |u.2 - z.2| ≤ H}

@[instance_reducible] def cells (w : WorldKey) (a : Fin (I.plan.phaseSize : ℕ))
    (H : ℕ) (z : ℤ × ℤ) : MeasurableSpace I.Ω :=
  World.observation {i | v.cell w a i ∈ square H z}

/-- Phase coordinates are parameters of the spatial product integration. -/
def phaseCoordinates : Set I.Coord := {i | ∃ w x, i = .inr (.inr (w, x))}

/-- Phase parameters are held fixed while integrating the spatial inputs.
The source later proves dependence on only finitely many of these phases. -/
@[instance_reducible] def phaseSigma : MeasurableSpace I.Ω :=
  World.observation (phaseCoordinates (I := I))

/-- Normalized physical primary minimum in its common endpoint convention. -/
def Z (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  min (v.baseline o i ω) (v.X (v.primaryLink o) i ω / I.β + v.error o i ω)

def positivePrimary (o : Fin 2) (ω : I.Ω) : ℝ := max (v.Z o 0 ω) 0
def W (M : ℝ) (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ := P8.clip M M (v.Z o i ω)

def flagProbability (F : Measure ℝ≥0) (M : ℝ) (o : Fin 2) : ℝ :=
  (I.Q F {ω | M < v.positivePrimary o ω}).toReal

def test (o side : Fin 2) (i : ℤ) : Set I.Ω :=
  {ω | |v.transition o side i ω| ≤ I.plan.Kδ}

def signedOutput (M : ℝ) (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  ruleSignedPeriod I.f.h (World.weights ω) (v.output M o ω) i

end Fields

/-- Shared witnesses, with no mathematical conclusion in any field. -/
structure Construction (P : Measure Config) [IsProbabilityMeasure P] (p : ℝ) (μ : PlaneNorm) where
  schedule : Schedule μ
  fields : (I : Run P p schedule) → Fields I

end AhlbergHoffman.Strict.R415.Integrator
