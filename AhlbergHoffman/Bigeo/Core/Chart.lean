/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core.Paths
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.R418.Geometry.Frame

/-!
# Charts, their ray order, nested partitions

* `IsChartBase μ D₀`: `D₀` is a countable dense subset of the dual sphere `𝒮`, symmetric under
  negation, containing every `ρ ∈ 𝒮` whose contact sector `S_ρ` has more than one point. (It is a
  parameter of every chart.)
* `upperDual μ F`: `𝒮⁺ = {ρ ∈ 𝒮 : ∃ d ∈ S_ρ, d₂ > 0}` in the lattice frame `F`.
* `chartArc μ F ρl ρr`: the compact arc `J = [ρ_ℓ, ρ_r]` of a chart, written as the labels of `𝒮⁺` whose
  order coordinate `r(ρ) = ρ(e₁)` lies in `[r(ρ_ℓ), r(ρ_r)]`. Since `r` is injective on `𝒮⁺`, an
  open arc of `𝒮`, this is the arc of `𝒮` between `ρ_ℓ` and `ρ_r` through `𝒮⁺`; property (i) of a chart
  puts the arc inside `𝒮⁺`, so the two descriptions agree.
* `Chart μ D₀`: a lattice frame `(e₁, e₂)` (the `Frame` of `R418`: an additive lattice symmetry with its
  orthonormal plane frame; coordinates `w₁ = (F.R w).1`, `w₂ = (F.R w).2`), distinct endpoints
  `ρ_ℓ, ρ_r ∈ D₀` ordered by `r(ρ_ℓ) < r(ρ_r)`, and constants `c_J, s_J > 0` with property (i): every
  `ρ ∈ J` and every `d ∈ S_ρ` have `d₂ ≥ c_J` and `d₂ > 2 s_J |d₁|`. (Property (ii), the injectivity of
  `r` on `𝒮⁺`, and (iii), the countable cover, are theorems.)
* `Chart.r`, `Chart.interior` (`J°`), `Chart.negArc` (`-J`), `Chart.width` (`W_J`), `Chart.openBin` (the
  open bin `(α, β)_J`), chart coordinates `Chart.x1`, `Chart.x2`, horizontal sites
  `Chart.site k₁ = (k₁, 0)`, rows `Chart.row N = {w₂ = N}` and the first-arrival order `Chart.ArrivesLeft`.
* `ChartPartition J`: nested finite label sets `{ρ_ℓ, ρ_r} ⊆ D_{J,1} ⊆ D_{J,2} ⊆ ⋯ ⊆ J`
  whose union `D_J` is dense in `J` (indexed from `0`: `D 0 = D_{J,1}`); `ChartPartition.IsBin j α β`:
  `α, β` are consecutive members of `D_{J,j+1}` in the order `r`, so that `(α, β)_J` is a bin of the
  partition `Π_{j+1}`.
* `IsUpperRay J ω g`, `IsLowerRay J ω g`: `g` is a ray (self-avoiding) with label in `J`,
  resp. in `-J`.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Bigeo

open R418

/-- **The base label set `D₀`** (line 1146): a countable dense subset of `𝒮` (the supporting functionals),
symmetric under negation, containing every `ρ ∈ 𝒮` with `|S_ρ| > 1` (more than one contact direction).
Density is in the norm topology of the dual space. -/
def IsChartBase (μ : PlaneNorm) (D₀ : Set (Plane →L[ℝ] ℝ)) : Prop :=
  D₀.Countable ∧ (∀ ρ ∈ D₀, IsSupporting μ ρ) ∧ (∀ ρ ∈ D₀, -ρ ∈ D₀) ∧
    (∀ ρ, IsSupporting μ ρ → (contactArc μ ρ).Nontrivial → ρ ∈ D₀) ∧
    ∀ ρ, IsSupporting μ ρ → ∀ ε > 0, ∃ q ∈ D₀, ‖q - ρ‖ < ε

/-- **The open upper arc** `𝒮⁺ = {ρ ∈ 𝒮 : ∃ d ∈ S_ρ, d₂ > 0}` of the dual sphere in the frame `F`,
with `d₂ = ⟪e₂, d⟫`. -/
def upperDual (μ : PlaneNorm) (F : Frame) : Set (Plane →L[ℝ] ℝ) :=
  {ρ | IsSupporting μ ρ ∧ ∃ d ∈ contactArc μ ρ, 0 < inner ℝ F.e₂ d}

/-- **The arc** `J = [ρ_ℓ, ρ_r]` of a chart in the frame `F` (lines 1148–1150): the labels of `𝒮⁺` whose
order coordinate `r(ρ) = ρ(e₁)` lies between `r(ρ_ℓ)` and `r(ρ_r)`. -/
def chartArc (μ : PlaneNorm) (F : Frame) (ρl ρr : Plane →L[ℝ] ℝ) : Set (Plane →L[ℝ] ℝ) :=
  {ρ | ρ ∈ upperDual μ F ∧ ρl F.e₁ ≤ ρ F.e₁ ∧ ρ F.e₁ ≤ ρr F.e₁}

/-- **A chart**: a lattice frame `(e₁, e₂)`, a compact arc `J = [ρ_ℓ, ρ_r]`
of `𝒮` with distinct endpoints in `D₀`, ordered by `r(ρ) = ρ(e₁)` from left to right, and constants
`c_J, s_J > 0` with the cone property: for every `ρ ∈ J` and every `d ∈ S_ρ`, `d₂ ≥ c_J` and `d₂ > 2 s_J |d₁|`. -/
structure Chart (μ : PlaneNorm) (D₀ : Set (Plane →L[ℝ] ℝ)) where
  /-- the lattice coordinate frame `(e₁, e₂)` -/
  F : Frame
  /-- the left endpoint `ρ_ℓ` -/
  ρl : Plane →L[ℝ] ℝ
  /-- the right endpoint `ρ_r` -/
  ρr : Plane →L[ℝ] ℝ
  /-- the constant `c_J` -/
  c : ℝ
  /-- the constant `s_J` -/
  s : ℝ
  ρl_mem : ρl ∈ D₀
  ρr_mem : ρr ∈ D₀
  ρl_upper : ρl ∈ upperDual μ F
  ρr_upper : ρr ∈ upperDual μ F
  r_lt : ρl F.e₁ < ρr F.e₁
  c_pos : 0 < c
  s_pos : 0 < s
  /-- property (i): contact directions of labels in `J` lie in the cone `d₂ ≥ c_J`, `d₂ > 2 s_J |d₁|` -/
  sector : ∀ ρ ∈ chartArc μ F ρl ρr, ∀ d ∈ contactArc μ ρ,
    c ≤ inner ℝ F.e₂ d ∧ 2 * s * |inner ℝ F.e₁ d| < inner ℝ F.e₂ d

namespace Chart

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀)

/-- The arc `J = [ρ_ℓ, ρ_r]` of the chart. -/
def arc : Set (Plane →L[ℝ] ℝ) := chartArc μ J.F J.ρl J.ρr

/-- The order coordinate `r(ρ) = ρ(e₁)`. -/
def r (ρ : Plane →L[ℝ] ℝ) : ℝ := ρ J.F.e₁

/-- The relative interior `J°` of the arc: `r(ρ_ℓ) < r(ρ) < r(ρ_r)`. -/
def interior : Set (Plane →L[ℝ] ℝ) := {ρ | ρ ∈ J.arc ∧ J.r J.ρl < J.r ρ ∧ J.r ρ < J.r J.ρr}

/-- The opposite arc `-J` (line 1173: lower rays have labels in `-J`). -/
def negArc : Set (Plane →L[ℝ] ℝ) := {ρ | -ρ ∈ J.arc}

/-- `W_J = r(ρ_r) - r(ρ_ℓ)` (display `eq:WJ`, line 1165). -/
def width : ℝ := J.r J.ρr - J.r J.ρl

/-- The open bin `(α, β)_J = {ρ ∈ J : r(α) < r(ρ) < r(β)}` (line 1163). -/
def openBin (α β : Plane →L[ℝ] ℝ) : Set (Plane →L[ℝ] ℝ) :=
  {ρ | ρ ∈ J.arc ∧ J.r α < J.r ρ ∧ J.r ρ < J.r β}

/-- The first chart coordinate `w₁` of a lattice point. -/
def x1 (w : ℤ × ℤ) : ℤ := (J.F.R w).1

/-- The second chart coordinate `w₂` of a lattice point. -/
def x2 (w : ℤ × ℤ) : ℤ := (J.F.R w).2

/-- The horizontal site `(k₁, 0)` in chart coordinates (lines 1394–1397, 1446: grid sites `k = (k₁, 0)`). -/
def site (k₁ : ℤ) : ℤ × ℤ := J.F.R.symm (k₁, 0)

/-- The horizontal row `{w : w₂ = N}` in chart coordinates (line 1178). -/
def row (N : ℤ) : Set (ℤ × ℤ) := {w | J.x2 w = N}

/-- The path `p` **arrives strictly left of** `q` on the row `{w₂ = N}` (line 1178): their first arrivals
`p_i`, `q_j` on the row satisfy `(p_i)₁ < (q_j)₁`. -/
def ArrivesLeft (p q : ℕ → ℤ × ℤ) (N : ℤ) : Prop :=
  ∃ i j : ℕ, IsFirstArrival p (J.row N) i ∧ IsFirstArrival q (J.row N) j ∧ J.x1 (p i) < J.x1 (q j)

theorem arc_def : J.arc = chartArc μ J.F J.ρl J.ρr := rfl

theorem isSupporting_of_mem_arc {ρ : Plane →L[ℝ] ℝ} (hρ : ρ ∈ J.arc) : IsSupporting μ ρ :=
  hρ.1.1

theorem ρl_mem_arc : J.ρl ∈ J.arc := ⟨J.ρl_upper, le_rfl, J.r_lt.le⟩

theorem ρr_mem_arc : J.ρr ∈ J.arc := ⟨J.ρr_upper, J.r_lt.le, le_rfl⟩

theorem width_pos : 0 < J.width := sub_pos.2 J.r_lt

theorem interior_subset_arc : J.interior ⊆ J.arc := fun _ h => h.1

theorem openBin_subset_arc (α β : Plane →L[ℝ] ℝ) : J.openBin α β ⊆ J.arc := fun _ h => h.1

theorem x1_site (k₁ : ℤ) : J.x1 (J.site k₁) = k₁ := by simp [x1, site]

theorem x2_site (k₁ : ℤ) : J.x2 (J.site k₁) = 0 := by simp [x2, site]

theorem x1_add (v w : ℤ × ℤ) : J.x1 (v + w) = J.x1 v + J.x1 w := J.F.fst_add v w

theorem x2_add (v w : ℤ × ℤ) : J.x2 (v + w) = J.x2 v + J.x2 w := J.F.snd_add v w

theorem site_add (a b : ℤ) : J.site (a + b) = J.site a + J.site b := by
  simp only [site, ← map_add, Prod.mk_add_mk, add_zero]

/-- Property (i) at a contact direction. -/
theorem sector_mem {ρ : Plane →L[ℝ] ℝ} (hρ : ρ ∈ J.arc) {d : Plane} (hd : d ∈ contactArc μ ρ) :
    J.c ≤ inner ℝ J.F.e₂ d ∧ 2 * J.s * |inner ℝ J.F.e₁ d| < inner ℝ J.F.e₂ d :=
  J.sector ρ hρ d hd

end Chart

/-- **Nested partitions of a chart**: finite label sets `D 0 ⊆ D 1 ⊆ ⋯ ⊆ J` (also written
`D_{J,1} ⊆ D_{J,2} ⊆ ⋯`) containing both endpoints, whose union `D_J` is dense in `J`. -/
structure ChartPartition {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀) where
  /-- the finite level sets `D_{J,j+1}` -/
  D : ℕ → Finset (Plane →L[ℝ] ℝ)
  ends : J.ρl ∈ D 0 ∧ J.ρr ∈ D 0
  mono : Monotone D
  sub : ∀ j, (↑(D j) : Set (Plane →L[ℝ] ℝ)) ⊆ J.arc
  dense : J.arc ⊆ closure (⋃ j, (↑(D j) : Set (Plane →L[ℝ] ℝ)))

namespace ChartPartition

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} {J : Chart μ D₀} (DJ : ChartPartition J)

/-- The countable dense label set `D_J = ⋃_j D_{J,j}` of the chart. -/
def all : Set (Plane →L[ℝ] ℝ) := ⋃ j, (↑(DJ.D j) : Set (Plane →L[ℝ] ℝ))

/-- `(α, β)_J` is a **bin** of the partition at level `j` (line 1163): `α, β` are consecutive members of
`D_{J,j+1}` in increasing order of `r`. -/
def IsBin (j : ℕ) (α β : Plane →L[ℝ] ℝ) : Prop :=
  α ∈ DJ.D j ∧ β ∈ DJ.D j ∧ J.r α < J.r β ∧ ∀ γ ∈ DJ.D j, ¬ (J.r α < J.r γ ∧ J.r γ < J.r β)

theorem all_subset_arc : DJ.all ⊆ J.arc := iUnion_subset fun j => DJ.sub j

theorem all_countable : DJ.all.Countable := countable_iUnion fun j => (DJ.D j).countable_toSet

theorem isBin_mem_arc {j : ℕ} {α β : Plane →L[ℝ] ℝ} (h : DJ.IsBin j α β) :
    α ∈ J.arc ∧ β ∈ J.arc :=
  ⟨DJ.sub j h.1, DJ.sub j h.2.1⟩

end ChartPartition

/-- An **upper ray** of the chart: a self-avoiding nearest-neighbour path every finite segment of which is a
geodesic (`Function.Injective g ∧ IsRay ω g`) whose label lies in `J` (its Busemann function is linear to some
`ρ ∈ J`; on `Ω₀` the label `ρ_g` is unique). -/
def IsUpperRay {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀) (ω : Config)
    (g : ℕ → ℤ × ℤ) : Prop :=
  Function.Injective g ∧ IsRay ω g ∧ ∃ ρ ∈ J.arc, BusemannLinearTo ω g ρ

/-- A **lower ray** of the chart: a self-avoiding ray (`Function.Injective g ∧ IsRay ω g`) whose label lies
in `-J` (its Busemann function is linear to `-ρ` for some `ρ ∈ J`). -/
def IsLowerRay {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀) (ω : Config)
    (g : ℕ → ℤ × ℤ) : Prop :=
  Function.Injective g ∧ IsRay ω g ∧ ∃ ρ ∈ J.arc, BusemannLinearTo ω g (-ρ)

end AhlbergHoffman.Bigeo
