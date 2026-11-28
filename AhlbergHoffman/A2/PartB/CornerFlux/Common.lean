/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.SlopeSet
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Common definitions for the corner variation path

These are the definitions and the hypothesis forms used in the proof of `exists_gap_dir_singleton`.
The hypothesis forms record the conclusions on tight paths, coalescing families, the circular variation
estimate, inward prefix density, cofinality and endpoint limits of Busemann values; this module imports
no module that proves them.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

abbrev Vertex := ℤ × ℤ
abbrev Ray := ℕ → Vertex
abbrev Cocycle := Vertex → Vertex → ℝ

/-- A rooted ray strictly between the two boundary ends. -/
def Interior (Ga Gb : Config → Vertex → Ray) (ω : Config) (x : Vertex) (g : Ray) : Prop :=
  g ∈ rays ω x ∧ EndsCCW (Ga ω x) g (Gb ω x)

/-- Additivity in the two lattice arguments. -/
def Additive (B : Cocycle) : Prop := ∀ x y z, B x z = B x y + B y z

/-- A ray calibrated at each step by the given cocycle. -/
def TightFor (ω : Config) (B : Cocycle) (g : Ray) : Prop :=
  g ∈ rays ω (g 0) ∧
    ∀ k, B (g k) (g (k + 1)) = (passageTime ω (g k) (g (k + 1)) : ℝ)

abbrev EdgeIndex := Vertex × Fin 2

/-- The head of a positively oriented lattice edge. -/
def edgeHead (e : EdgeIndex) : Vertex :=
  e.1 + if e.2 = 0 then (1, 0) else (0, 1)

/-- The summable weights in the variation parameter. -/
noncomputable def edgeCoeff (e : EdgeIndex) : ℝ := (2 : ℝ) ^ (-(|e.1.1| + |e.1.2| : ℤ))

/-- Evaluation of a cocycle on a positively oriented lattice edge. -/
def edgeValue (B : Cocycle) (e : EdgeIndex) : ℝ := B e.1 (edgeHead e)

/-- The derivative of the potential based at the origin. -/
noncomputable def Profile (B : Config → ℝ → Cocycle) (ω : Config) (t : ℝ)
    (x : Vertex) : ℝ := deriv (fun r => B ω r 0 x) t

/-- An edge index after changing the lattice origin. -/
def shiftEdge (z : Vertex) (e : EdgeIndex) : EdgeIndex := (e.1 - z, e.2)

/-- Weighted speed after changing the lattice origin. -/
noncomputable def mShift (B : Config → ℝ → Cocycle) (ω : Config) (z : Vertex)
    (t : ℝ) : ℝ :=
  ∑' e : EdgeIndex, edgeCoeff (shiftEdge z e) *
    |deriv (fun r => edgeValue (B ω r) e) t|

/-- The variation parameter after changing the lattice origin. -/
noncomputable def rParam (_L : Config → ℝ) (B : Config → ℝ → Cocycle)
    (ω : Config) (z : Vertex) (t : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..t, mShift B ω z r

/-- The conclusion on inward prefix density. -/
def InwardAt (ω : Config) (Ga Gb : Config → Vertex → Ray) : Prop :=
  ∀ x m,
    (∃ g, g ∈ rays ω x ∧ EndsCCW (Ga ω x) g (Gb ω x) ∧ AgreeUpTo g (Ga ω x) m) ∧
      ∃ g, g ∈ rays ω x ∧ EndsCCW (Ga ω x) g (Gb ω x) ∧ AgreeUpTo g (Gb ω x) m

/-- The conclusion on cofinality, with its separate rayhood and order premises. -/
def CofinalAt (ω : Config) (Ga Gb : Config → Vertex → Ray) : Prop :=
  ∀ (x : Vertex) (gs : ℕ → Ray),
    (∀ n, gs n ∈ rays ω x ∧ EndsCCW (Ga ω x) (gs n) (Gb ω x)) →
    ∀ g' : Ray, g' ∈ rays ω (g' 0) →
      EndsCCW (Ga ω (g' 0)) g' (Gb ω (g' 0)) →
      (Tendsto gs atTop (𝓝 (Ga ω x)) →
        ∀ᶠ n in atTop, EndsCCW (Ga ω x) (gs n) g') ∧
      (Tendsto gs atTop (𝓝 (Gb ω x)) →
        ∀ᶠ n in atTop, EndsCCW g' (gs n) (Gb ω x))

/-- The conclusion on endpoint limits of Busemann values. -/
def EndpointLimitAt (ω : Config) (Ga Gb : Config → Vertex → Ray) : Prop :=
  ∀ (x₀ : Vertex) (gs : ℕ → Ray) (Bs : ℕ → Cocycle) (Ba Bb : Cocycle),
    (∀ n, gs n ∈ rays ω x₀ ∧ EndsCCW (Ga ω x₀) (gs n) (Gb ω x₀)) →
    (∀ n, IsBusemann ω (gs n) (Bs n)) →
    IsBusemann ω (Ga ω x₀) Ba → IsBusemann ω (Gb ω x₀) Bb →
      (Tendsto gs atTop (𝓝 (Ga ω x₀)) →
        ∀ x y, Tendsto (fun n => Bs n x y) atTop (𝓝 (Ba x y))) ∧
      (Tendsto gs atTop (𝓝 (Gb ω x₀)) →
        ∀ x y, Tendsto (fun n => Bs n x y) atTop (𝓝 (Bb x y)))

/-- The finite cyclic variation inequality. -/
def FiniteCyclicVariation (ω : Config) : Prop :=
  ∀ {k : ℕ} {g : Fin k → Ray},
    (∀ i, g i ∈ rays ω (g i 0)) →
    (∀ i j l : Fin k, i < j → j < l → EndsCCW (g i) (g j) (g l)) →
    ∀ {B : Fin k → Cocycle}, (∀ i, IsBusemann ω (g i) (B i)) →
      ∀ x y, ∑ i : Fin k, |B (finRotate k i) x y - B i x y| ≤
        4 * (passageTime ω x y : ℝ)

/-- The facts used in the proof of `exists_gap_dir_singleton`, bundled as fields. -/
structure GapFacts (P : Measure Config) (Ga Gb : Config → Vertex → Ray) : Prop where
  metric : ∀ᵐ ω ∂P, IsMetricConfig ω
  inward : ∀ᵐ ω ∂P, (∃ x g, Interior Ga Gb ω x g) → InwardAt ω Ga Gb
  cofinal : ∀ᵐ ω ∂P, CofinalAt ω Ga Gb
  endpoint : ∀ᵐ ω ∂P, EndpointLimitAt ω Ga Gb
  variation : ∀ ω, IsMetricConfig ω → FiniteCyclicVariation ω
  tight_path : ∀ {ω} {B : Cocycle}, IsCocycle B → IsDominated ω B → ∀ {g : Ray},
    (∀ k, IsTightSuccessor ω B (g k) (g (k + 1))) →
      g ∈ rays ω (g 0) ∧ ∀ i j, i ≤ j →
        B (g i) (g j) = (passageTime ω (g i) (g j) : ℝ)
  canonical : ∀ {ω}, IsMetricConfig ω →
      ∀ {H : Vertex → Ray}, (∀ x, H x ∈ rays ω x) →
      (∀ x y, Coalesce (H x) (H y)) → ∀ {B : Cocycle},
      IsBusemann ω (H 0) B →
        (∀ x, IsBusemann ω (H x) B) ∧
        (∀ x k j, H (H x k) j = H x (k + j)) ∧
        ∀ x y, IsTightSuccessor ω B x y ↔ y = H x 1

@[simp] theorem edgeCoeff_pos (e : EdgeIndex) : 0 < edgeCoeff e := by
  exact zpow_pos (by norm_num) _

theorem Additive.self {B : Cocycle} (hB : Additive B) (x : Vertex) : B x x = 0 := by
  have h := hB x x x
  linarith only [h]

theorem Additive.eq_sub {B : Cocycle} (hB : Additive B) (x y : Vertex) :
    B x y = B 0 y - B 0 x := by
  have h := hB 0 x y
  linarith only [h]

@[simp] theorem rParam_zero (L : Config → ℝ) (B : Config → ℝ → Cocycle)
    (ω : Config) (z : Vertex) : rParam L B ω z 0 = 0 := by
  simp only [rParam, intervalIntegral.integral_same]

end AhlbergHoffman.A2.PartB.CornerFlux
