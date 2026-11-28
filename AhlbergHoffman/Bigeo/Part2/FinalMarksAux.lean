/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core

/-!
# The marks of the proof that there is no bigeodesic

Definitions used by the helpers of the final argument (`Obligations/Final.lean`).

* `baseMark S P R₀ R M K k₁` is the base-filtered mark `J̃_M(k) = J_M(k) 1{X ∈ R̃_k(K)}` at the site
  `k = (k₁, 0)`, with `R = R(M)`.
* `SameBin S j ρ ρ'`: the labels `ρ`, `ρ'` lie in one open bin `(α, β)_J` of the level-`j` partition.
* `thinMark S P R₀ R M K l Smax j m` is the thinned mark `J_{M,j}(k)` at the grid site `k = (m l, 0)`: `J̃_M(k)` holds and
  no other grid site `y` with `|y₁ - k₁| ≤ S(M)` and `J̃_M(y)` carries a label in the same level-`j` bin.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- The base-filtered mark `J̃_M(k)` at the site `(k₁, 0)` (line 1598): the mark `J_M(k)` with `R = R(M)`, and the base
environment lies in `R̃_k(K)`. -/
def baseMark (S : PertSetup μ D₀) (P : Measure Config) (R₀ R : ℕ) (M K : ℝ) (k₁ : ℤ) : Set TripleConfig :=
  {ω | S.gainMark P R₀ R M k₁ ω ∧ baseEnv ω ∈ S.D.tildeR S.J (S.J.site k₁) K}

/-- The labels `ρ`, `ρ'` lie in one open bin of the level-`j` partition of the chart (line 1600). -/
def SameBin (S : PertSetup μ D₀) (j : ℕ) (ρ ρ' : Plane →L[ℝ] ℝ) : Prop :=
  ∃ α β : Plane →L[ℝ] ℝ, S.DJ.IsBin j α β ∧ ρ ∈ S.J.openBin α β ∧ ρ' ∈ S.J.openBin α β

/-- The thinned mark `J_{M,j}(k)` at the grid site `k = (m l, 0)` (line 1600): `J̃_M(k)` holds and no other grid site
`y = (m' l, 0)` with `|y₁ - k₁| ≤ Smax` and `J̃_M(y)` has its label in the same level-`j` bin as the label at `k`. -/
def thinMark (S : PertSetup μ D₀) (P : Measure Config) (R₀ R : ℕ) (M K : ℝ) (l : ℕ) (Smax : ℝ) (j : ℕ)
    (m : ℤ) : Set TripleConfig :=
  {ω | ω ∈ baseMark S P R₀ R M K (m * l) ∧
    ∀ m' : ℤ, m' ≠ m → |(((m' - m) * l : ℤ) : ℝ)| ≤ Smax → ω ∈ baseMark S P R₀ R M K (m' * l) →
      ¬ SameBin S j (S.label P (m * l) R ω) (S.label P (m' * l) R ω)}

end AhlbergHoffman.Bigeo.Part2
