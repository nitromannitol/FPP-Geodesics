/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core.HalfPlane
public import AhlbergHoffman.A2.PartD.Core.Paths
public import AhlbergHoffman.Statements.RaySegment
public import AhlbergHoffman.Statements.IsBusemann
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Half-plane sites, restricted rays, the redraw joining and the competing event

Definitions for the finite-edit defect lemma and for the restricted-drift display in the proof of
the drift theorem, used by `Obligations/Defect.lean`. Conventions: a forward half-plane is
`{x : n · x ≥ n · t}` for an axial or diagonal integer normal `n`; its boundary sites are
`p_j = t + b(n) + j τ`, `τ = (-n₂, n₁)`, `b(n) = 0` (axial) or `(n₁, 0)` (diagonal, the staircase peaks).
Restricted passage times are values in `[0, ∞]` (`passageTimeIn`); `siteTime` keeps them there, and
`IsSiteBusemann` passes to real differences only along the indices where they are finite (its first clause),
so no infinite value is converted to a real number.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- `n` is an axial or diagonal integer normal: `n ≠ 0` and `|n₁|, |n₂| ≤ 1`. -/
def IsAxialOrDiagonal (n : ℤ × ℤ) : Prop := n ≠ 0 ∧ |n.1| ≤ 1 ∧ |n.2| ≤ 1

/-- The primitive tangent `τ = (-n₂, n₁)` of the boundary line of the half-plane with normal `n`
(the period `τ = p_{j+1} - p_j`). The formula makes sense for every `n`, but it is only used for an axial or
diagonal normal. -/
def tangent (n : ℤ × ℤ) : ℤ × ℤ := (-n.2, n.1)

/-- The forward half-plane `{x : n · x ≥ n · t}` through `t` with normal `n`. It is only used with an axial or
diagonal normal, the hypothesis `IsAxialOrDiagonal n`. -/
def fwdHalfPlane (n t : ℤ × ℤ) : Set (ℤ × ℤ) := halfPlane n (n.1 * t.1 + n.2 * t.2)

/-- The boundary site `p_j` of `fwdHalfPlane n t`: `p_j = (0, j)` for `{x₁ ≥ 0}`, the staircase
peaks `p_j = (j, 1 - j)` for `{x₁ + x₂ ≥ 0}`; here translated by `t`. The sites are meant for an axial or
diagonal normal only; for other `n` the formula has no meaning in the argument and is never used. -/
def bdrySite (n t : ℤ × ℤ) (j : ℤ) : ℤ × ℤ :=
  t + (if n.1 ≠ 0 ∧ n.2 ≠ 0 then (n.1, 0) else 0) + (j * (tangent n).1, j * (tangent n).2)

/-- The edges of the lattice with both endpoints in `H` (the coordinates `ω|_H`). -/
def edgesIn (H : Set (ℤ × ℤ)) : Set Edge := {e | ∀ v ∈ (e : Sym2 (ℤ × ℤ)), v ∈ H}

/-- `W_j = T_H(p_j, p_{j+1})`, the restricted passage time between consecutive boundary sites,
as a value in `[0, ∞]`. -/
noncomputable def siteTime (ω : Config) (n t : ℤ × ℤ) (j : ℤ) : ℝ≥0∞ :=
  passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t j) (bdrySite n t (j + 1))

/-- `b` is the restricted Busemann function of the path `g` between boundary sites: for every
site `p_i` the restricted passage times `T_H(p_i, g_k)` are finite for all large `k` (this holds when the tail of
`g` lies in `H`), and `b i j = B_g^H(p_i, p_j) = lim_k [T_H(p_i, g_k) - T_H(p_j, g_k)]` for all sites `p_i, p_j` (the
limits exist). -/
def IsSiteBusemann (ω : Config) (n t : ℤ × ℤ) (g : ℕ → ℤ × ℤ) (b : ℤ → ℤ → ℝ) : Prop :=
  (∀ i : ℤ, ∀ᶠ k in atTop, passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t i) (g k) ≠ ⊤) ∧
    ∀ i j : ℤ, Tendsto (fun k =>
      (passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t i) (g k)).toReal -
        (passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t j) (g k)).toReal) atTop (𝓝 (b i j))

/-- `g` is a `T_H`-geodesic ray inside `H`: a nearest-neighbour path in `H`
each of whose segments realizes the restricted passage time. -/
def IsRayIn (ω : Config) (H : Set (ℤ × ℤ)) (g : ℕ → ℤ × ℤ) : Prop :=
  ∃ hg : ∀ k, grid.Adj (g k) (g (k + 1)), (∀ k, g k ∈ H) ∧
    ∀ i m, (walkCost ω (raySegment g hg i m) : ℝ≥0∞) = passageTimeIn ω H (g i) (g (i + m))

/-- `R i` are the restricted rays from the boundary sites `p_i`: the `T_H(p_a, ·)`-paths to the
`G`-tail stabilize to a `T_H`-ray `R_a` coalescing with `G` (`R_a = G(p_a)` when `a` is good). -/
def IsRestrictedRays (ω : Config) (n t : ℤ × ℤ) (Gω : ℤ × ℤ → ℕ → ℤ × ℤ) (R : ℤ → ℕ → ℤ × ℤ) : Prop :=
  ∀ i, R i 0 = bdrySite n t i ∧ IsRayIn ω (fwdHalfPlane n t) (R i) ∧ Coalesce (R i) (Gω 0) ∧
    ((∀ k, Gω (bdrySite n t i) k ∈ fwdHalfPlane n t) → R i = Gω (bdrySite n t i))

/-- `R` is a measurable, `τ`-covariant family of restricted rays for `G`. -/
def IsRestrictedRayFamily (P : Measure Config) (n t : ℤ × ℤ) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (R : Config → ℤ → ℕ → ℤ × ℤ) : Prop :=
  (∀ i k, Measurable fun ω => R ω i k) ∧ (∀ᵐ ω ∂P, IsRestrictedRays ω n t (G ω) (R ω)) ∧
    ∀ᵐ ω ∂P, ∀ m : ℤ, R (latticeShift (m • tangent n) ω) =
      fun i k => R ω (i + m) k - m • tangent n

/-- `κ` is the conditionally independent joining kernel over the coordinates in `H`
(conditionally independent given `ω|_H = ω'|_H`, the joining is `θ_τ`-stationary):
`κ ω` depends only on `ω|_H`, redraws the coordinates outside `H`, `P ⊗ κ` has second marginal `P`, is symmetric
(conditional independence of the two copies) and is invariant under joint translation by multiples of `τ`. -/
def IsRedrawKernel (P : Measure Config) (n t : ℤ × ℤ) (κ : Kernel Config Config) : Prop :=
  IsMarkovKernel κ ∧
    (∀ ω ω₁ : Config, (∀ e ∈ edgesIn (fwdHalfPlane n t), ω e = ω₁ e) → κ ω = κ ω₁) ∧
    (∀ᵐ ω ∂P, ∀ᵐ ω'' ∂(κ ω), ∀ e ∈ edgesIn (fwdHalfPlane n t), ω'' e = ω e) ∧
    (P.compProd κ).map Prod.snd = P ∧ (P.compProd κ).map Prod.swap = P.compProd κ ∧
    ∀ m : ℤ, (P.compProd κ).map (Prod.map (latticeShift (m • tangent n)) (latticeShift (m • tangent n))) =
      P.compProd κ

/-- The defect `d_r(v, g_j) = T(v, g_j) - B(v, g_j)` of the vertex `g_j` of a path `g` from `v`, for the
Busemann function `B` of the canonical ray. -/
noncomputable def defect (ω : Config) (B : ℤ × ℤ → ℤ × ℤ → ℝ) (v : ℤ × ℤ) (g : ℕ → ℤ × ℤ) (j : ℕ) : ℝ :=
  (passageTime ω v (g j) : ℝ) - B v (g j)

/-- The competing event `A = A(v', P, Q, δ)` of the finite-edit defect lemma: there is a ray from `v'`
starting with the path `P` all of whose defects are at most `δ/2`, while the canonical ray from `v'` starts with
the path `Q` (taken with `|Q| = |P|`, `Q ≠ P`, so the two prefixes are incompatible). -/
def competingEvent (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (δ : ℝ) (v' : ℤ × ℤ) (P Q : List (ℤ × ℤ)) : Set Config :=
  {ω | ∃ B, IsBusemann ω (G ω 0) B ∧ (∃ g ∈ cyl ω v' P, ∀ j, defect ω B v' g j ≤ δ / 2) ∧
    G ω v' ∈ cyl ω v' Q}

end AhlbergHoffman.A2.PartD
