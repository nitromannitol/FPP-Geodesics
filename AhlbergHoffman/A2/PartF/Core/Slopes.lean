/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.PartB.CornerFlux.Common
public import AhlbergHoffman.A2.PartD.Core.Paths
public import AhlbergHoffman.A2.Statements.LatticeSymmetry
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.ToPlane
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Slope classes, the chart, the cut order and the one-sided objects

Throughout, `D = slopeSet P` is the slope
set, slopes are supporting functionals `Plane →L[ℝ] ℝ`, and the shape norm `μ` is a parameter (its
specification `IsShapeNorm P μ` is a hypothesis of the statements that use it).

Objects that the proof constructs by a limit or a choice are **data with a specification**: the canonical families and
their Busemann cocycles (`Canon`, `IsCanon`), the chart
(`Chart`, `IsChart`) and the one-sided objects (`OneSided`, `IsOneSided`). Every statement that uses such
data takes the data and its specification as hypotheses; the existence of data satisfying each specification is
proved separately. No definition below has a default value outside its natural domain.

* `IsSlopeNet D Q` — the countable dense `D₄`-closed net `Q ⊆ D` containing the gap endpoints;
* `flatSlopes`, `cornerSlopes`, `badSlopes`, `smoothSlopes` — `D_flat`, `D_corner`, `D_bad`, `D_sm`;
* `Canon`, `IsCanon` — the canonical families `G_r` and their Busemann cocycles `B_r`, `r ∈ D`;
* `bigeoSlopes ω x`, `bigeoSlopesAll ω` — `Sbi(x; ω)`, `Sbi(ω)`;
* `Chart`, `Chart.arc`, `Chart.int`, `Chart.negArc`, `Chart.r`, `sJ`, `rotCLM`, `Chart.rStar`, `Chart.openBin`,
  `Chart.closedBin`, `Chart.C1`, `IsChart` — the chart `J = [ρ_ℓ, ρ_r]` with (C1), (C2);
* `IsChartArc` — the chart conditions without (C2): the cut-order chain and the bin measurability
  use only these, and the zero-one law that produces (C2) uses them;
* `cutLE`, `cutLT` — the cut order `⪯` at `Γ⋆ = end(G_{r⋆}(x))`;
* `labelRays ω x ρ` — `𝓘_ρ(x) = {g ∈ Tree_x(ω) : ρ(g) = ρ}`;
* `accLeft`, `accRight`, `leftFilter`, `rightFilter` — `D_acc^∓` and the one-sided approach along `Q ∩ J`;
* `OneSided`, `IsOneSided` — `G_{ρ±}`, `B_{ρ±}`, `G_{(-ρ)±}`, `B_{(-ρ)±}` for `ρ ∈ D ∩ int(J)`;
* `jumpSet` — `𝒥(ω) = {ρ ∈ D ∩ int(J) : B_{ρ+} ≠ B_{ρ-}}`.

Rays from `x` are `ℕ → ℤ × ℤ` (`PartB.CornerFlux.Ray`); `ℕ → ℤ × ℤ` carries the product topology over the discrete
`ℤ × ℤ`, so `Tendsto f l (𝓝 g)` for rays is prefix convergence (`∀ n, ∀ᶠ i in l, f i n = g n`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- Slopes: continuous linear functionals on the plane (supporting functionals of the shape when they matter). -/
abbrev Slope := Plane →L[ℝ] ℝ

/-! ### The slope net and the slope classes (lines 181–185) -/

/-- **The slope net `Q`**: a countable subset of `D` that is dense in `D`, contains every endpoint of
a component of `𝒮 \ D` (the endpoints `a, b` of every gap of `D`), and is closed under `D₄` (the quarter turn
`Rot` and the reflection `(x₁, x₂) ↦ (x₁, -x₂)`, acting on slopes by composition). -/
def IsSlopeNet (D Q : Set Slope) : Prop :=
  Q ⊆ D ∧ Q.Countable ∧ D ⊆ closure Q ∧ (∀ a b : Slope, IsGap D a b → a ∈ Q ∧ b ∈ Q) ∧
    ∀ q ∈ Q, (∃ q' ∈ Q, ∀ x, q' x = q (planeRot x)) ∧ ∃ q' ∈ Q, ∀ x, q' x = q (planeRefl x)

/-- `D_flat = {ρ ∈ D : |S_ρ| > 1}`: slopes with more than one contact direction. -/
def flatSlopes (μ : PlaneNorm) (D : Set Slope) : Set Slope :=
  {ρ | ρ ∈ D ∧ (contactArc μ ρ).Nontrivial}

/-- `D_corner = ⋃_{p ∈ ∂B corner} (D ∩ I_p)`. -/
def cornerSlopes (μ : PlaneNorm) (D : Set Slope) : Set Slope :=
  {ρ | ρ ∈ D ∧ ∃ p : Plane, IsCorner μ p ∧ ρ ∈ supportSet μ p}

/-- `D_bad = D_flat ∪ D_corner ∪ Q`. -/
def badSlopes (μ : PlaneNorm) (D Q : Set Slope) : Set Slope :=
  flatSlopes μ D ∪ cornerSlopes μ D ∪ Q

/-- `D_sm = D \ D_bad`: the smooth slopes. -/
def smoothSlopes (μ : PlaneNorm) (D Q : Set Slope) : Set Slope :=
  D \ badSlopes μ D Q

/-! ### Canonical families and their Busemann cocycles ((I6), (I7)) -/

/-- The canonical data of (I6)–(I7): a family `G r` of rays (`G r ω x = G_r(x; ω)`) and its Busemann cocycle
`B r ω = B_{G_r}^ω` for every slope `r`; only `r ∈ D` matters (`IsCanon`). -/
structure Canon where
  /-- The canonical families `G_r`. -/
  G : Slope → Config → Vertex → Ray
  /-- Their Busemann cocycles `B_r = B_{G_r}`. -/
  B : Slope → Config → Vertex → Vertex → ℝ

/-- Specification of the canonical data (I6)–(I7): for every `r ∈ D`, `G r` is a canonical (measurable, covariant,
coalescing, Busemann-linear to `r`) family and, almost surely, `B r ω` is the Busemann function of `G r ω x` at
every root `x`. -/
def IsCanon (P : Measure Config) (C : Canon) : Prop :=
  ∀ r ∈ slopeSet P, IsCanonicalFamily P (C.G r) r ∧ ∀ᵐ ω ∂P, ∀ x : Vertex, IsBusemann ω (C.G r ω x) (C.B r ω)

/-! ### Realized bigeodesic slopes (line 199) -/

/-- `Sbi(x; ω) = {ρ(q⁺) : q oriented bigeodesic with q₀ = x}`: the slopes to which the forward ray
`q⁺ = (q_j)_{j ≥ 0}` of a bigeodesic `q` with `q₀ = x` (distinct vertices) is Busemann-linear. -/
def bigeoSlopes (ω : Config) (x : Vertex) : Set Slope :=
  {ρ | ∃ q : ℤ → Vertex, Function.Injective q ∧ IsBigeodesic ω q ∧ q 0 = x ∧
    BusemannLinearTo ω (fun n : ℕ => q n) ρ}

/-- `Sbi(ω) = ⋃_x Sbi(x; ω)`. -/
def bigeoSlopesAll (ω : Config) : Set Slope :=
  ⋃ x : Vertex, bigeoSlopes ω x

/-! ### The chart (lines 203–207) -/

/-- The chart constant `s_J = 1/3`. -/
noncomputable def sJ : ℝ := 1 / 3

/-- The counterclockwise quarter turn `Rot(x₁, x₂) = (-x₂, x₁)` as a continuous linear map. -/
noncomputable def rotCLM : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := planeRot
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [planeRot, add_comm]
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp [planeRot] }

/-- The endpoints of the chart `J = [ρ_ℓ, ρ_r]`. -/
structure Chart where
  /-- The left endpoint `ρ_ℓ`. -/
  ρl : Slope
  /-- The right endpoint `ρ_r`. -/
  ρr : Slope

namespace Chart

variable (μ : PlaneNorm) (J : Chart)

/-- The closed arc `J = [ρ_ℓ, ρ_r] ⊆ 𝒮`, ordered clockwise from `ρ_ℓ` to `ρ_r`: its endpoints and
the supporting functionals `ρ` with `(ρ_ℓ, ρ, ρ_r)` in clockwise, i.e. `(ρ_r, ρ, ρ_ℓ)` in counterclockwise, order. -/
def arc : Set Slope :=
  {ρ | IsSupporting μ ρ ∧ (ρ = J.ρl ∨ ρ = J.ρr ∨ SlopeCCW J.ρr ρ J.ρl)}

/-- The interior `int(J)`: the supporting functionals strictly between `ρ_ℓ` and `ρ_r` clockwise. -/
def int : Set Slope :=
  {ρ | IsSupporting μ ρ ∧ SlopeCCW J.ρr ρ J.ρl}

/-- The opposite arc `-J`. -/
def negArc : Set Slope :=
  {ρ | -ρ ∈ J.arc μ}

/-- The order coordinate `r(ρ) = ρ(e₁)` (part of the cone-height lemma). -/
noncomputable def r (ρ : Slope) : ℝ :=
  ρ (toPlane (1, 0))

/-- `r⋆ = Rot⁻¹ ρ_ℓ`: the slope `ρ_ℓ ∘ Rot`, whose contact set is `Rot⁻¹ S_{ρ_ℓ}`. -/
noncomputable def rStar : Slope :=
  J.ρl.comp rotCLM

/-- The open bin `(α, β)_J = {ρ ∈ J : r(α) < r(ρ) < r(β)}`. -/
def openBin (α β : Slope) : Set Slope :=
  {ρ | ρ ∈ J.arc μ ∧ r α < r ρ ∧ r ρ < r β}

/-- The closed bin `[α, β]_J = {ρ ∈ J : r(α) ≤ r(ρ) ≤ r(β)}`. -/
def closedBin (α β : Slope) : Set Slope :=
  {ρ | ρ ∈ J.arc μ ∧ r α ≤ r ρ ∧ r ρ ≤ r β}

/-- Property (C1): the contact directions `⋃_{ρ ∈ J} S_ρ` lie in an open angular arc of width
`w < 20°` (centre `c`), and that arc lies in the cone `{d ∈ S¹ : d₂ > 2 s_J |d₁|}`. -/
def C1 : Prop :=
  ∃ c : Plane, ‖c‖ = 1 ∧ ∃ w : ℝ, w < Real.pi / 9 ∧
    (∀ ρ ∈ J.arc μ, ∀ d ∈ contactArc μ ρ, InnerProductGeometry.angle d c < w / 2) ∧
    ∀ d : Plane, ‖d‖ = 1 → InnerProductGeometry.angle d c < w / 2 → 2 * sJ * |d 0| < d 1

end Chart

/-- **The chart**: endpoints `ρ_ℓ ≠ ρ_r` in `Q` that are supporting functionals, property (C1),
and property (C2) `P(Sbi(ω) ∩ int(J) ≠ ∅) = 1`. -/
def IsChart (P : Measure Config) (μ : PlaneNorm) (Q : Set Slope) (J : Chart) : Prop :=
  J.ρl ∈ Q ∧ J.ρr ∈ Q ∧ J.ρl ≠ J.ρr ∧ IsSupporting μ J.ρl ∧ IsSupporting μ J.ρr ∧ J.C1 μ ∧
    ∀ᵐ ω ∂P, ∃ x : Vertex, ∃ ρ ∈ bigeoSlopes ω x, ρ ∈ J.int μ

/-- **The chart arc**: the conditions of the chart without (C2), i.e. endpoints `ρ_ℓ ≠ ρ_r` in `Q`
that are supporting functionals, and property (C1). The cut-order chain and the measurability of the bin
families are proved from these alone; the zero-one law, which produces (C2), uses that
measurability, so its statements are made for chart arcs. -/
def IsChartArc (μ : PlaneNorm) (Q : Set Slope) (J : Chart) : Prop :=
  J.ρl ∈ Q ∧ J.ρr ∈ Q ∧ J.ρl ≠ J.ρr ∧ IsSupporting μ J.ρl ∧ IsSupporting μ J.ρr ∧ J.C1 μ

/-- A chart is a chart arc. -/
theorem IsChart.isChartArc {P : Measure Config} {μ : PlaneNorm} {Q : Set Slope} {J : Chart}
    (hJ : IsChart P μ Q J) : IsChartArc μ Q J :=
  ⟨hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2.1, hJ.2.2.2.2.1, hJ.2.2.2.2.2.1⟩

/-! ### The cut order (line 208) -/

/-- The cut order `g ⪯ h` on the rays from `x`: the end order cut immediately clockwise of
`Γ⋆ = end(G_{r⋆}(x))`, with minimum `Γ⋆` (`PartD.EndsLE`). -/
def cutLE (C : Canon) (J : Chart) (ω : Config) (x : Vertex) (g h : Ray) : Prop :=
  PartD.EndsLE (C.G J.rStar ω x) g h

/-- The strict cut order `g ≺ h` (`PartD.EndsLT`). -/
def cutLT (C : Canon) (J : Chart) (ω : Config) (x : Vertex) (g h : Ray) : Prop :=
  PartD.EndsLT (C.G J.rStar ω x) g h

/-- `𝓘_ρ(x) = {g ∈ Tree_x(ω) : ρ(g) = ρ}`: the rays from `x` that are Busemann-linear to `ρ`. It
is also written `𝓘_ρ(x) = [G_{ρ+}(x), G_{ρ-}(x)]` (formalized as `endInterval`); that the two agree
almost surely for `ρ ∈ D ∩ int(J)` is proved separately. -/
def labelRays (ω : Config) (x : Vertex) (ρ : Slope) : Set Ray :=
  {g | g ∈ rays ω x ∧ BusemannLinearTo ω g ρ}

/-! ### Accumulation sets and one-sided objects (lines 212–218) -/

/-- `D_acc^-`: the slopes `ρ ∈ D ∩ int(J)` accumulated from the left in `Q ∩ J`, i.e. with slopes
`q ∈ Q ∩ J` whose coordinate `r(q) < r(ρ)` is arbitrarily close to `r(ρ)`. -/
def accLeft (μ : PlaneNorm) (D Q : Set Slope) (J : Chart) : Set Slope :=
  {ρ | ρ ∈ D ∧ ρ ∈ J.int μ ∧ ∀ ε > 0, ∃ q ∈ Q ∩ J.arc μ, Chart.r ρ - ε < Chart.r q ∧ Chart.r q < Chart.r ρ}

/-- `D_acc^+`: the slopes `ρ ∈ D ∩ int(J)` accumulated from the right in `Q ∩ J`. -/
def accRight (μ : PlaneNorm) (D Q : Set Slope) (J : Chart) : Set Slope :=
  {ρ | ρ ∈ D ∧ ρ ∈ J.int μ ∧ ∀ ε > 0, ∃ q ∈ Q ∩ J.arc μ, Chart.r ρ < Chart.r q ∧ Chart.r q < Chart.r ρ + ε}

/-- The approach `q ∈ Q ∩ J`, `r(q) ↑ r(ρ)`. -/
noncomputable def leftFilter (μ : PlaneNorm) (Q : Set Slope) (J : Chart) (ρ : Slope) : Filter Slope :=
  comap Chart.r (𝓝[<] Chart.r ρ) ⊓ 𝓟 (Q ∩ J.arc μ)

/-- The approach `q ∈ Q ∩ J`, `r(q) ↓ r(ρ)`. -/
noncomputable def rightFilter (μ : PlaneNorm) (Q : Set Slope) (J : Chart) (ρ : Slope) : Filter Slope :=
  comap Chart.r (𝓝[>] Chart.r ρ) ⊓ 𝓟 (Q ∩ J.arc μ)

/-- The one-sided objects for `ρ ∈ D ∩ int(J)`: `Gp ρ ω x = G_{ρ+}(x)`,
`Gm ρ ω x = G_{ρ-}(x)`, `Bp ρ ω = B_{ρ+}`, `Bm ρ ω = B_{ρ-}`, and on the opposite side `Gnp ρ = G_{(-ρ)+}`,
`Gnm ρ = G_{(-ρ)-}`, `Bnp ρ = B_{(-ρ)+}`, `Bnm ρ = B_{(-ρ)-}`. -/
structure OneSided where
  /-- `G_{ρ+}(x; ω)`. -/
  Gp : Slope → Config → Vertex → Ray
  /-- `G_{ρ-}(x; ω)`. -/
  Gm : Slope → Config → Vertex → Ray
  /-- `B_{ρ+}^ω(x, y)`. -/
  Bp : Slope → Config → Vertex → Vertex → ℝ
  /-- `B_{ρ-}^ω(x, y)`. -/
  Bm : Slope → Config → Vertex → Vertex → ℝ
  /-- `G_{(-ρ)+}(x; ω)`. -/
  Gnp : Slope → Config → Vertex → Ray
  /-- `G_{(-ρ)-}(x; ω)`. -/
  Gnm : Slope → Config → Vertex → Ray
  /-- `B_{(-ρ)+}^ω(x, y)`. -/
  Bnp : Slope → Config → Vertex → Vertex → ℝ
  /-- `B_{(-ρ)-}^ω(x, y)`. -/
  Bnm : Slope → Config → Vertex → Vertex → ℝ

/-- One side of the specification at `(ω, ρ, x, y)`: along the approach `F` (accumulated side, `acc`) the families
`G q`, `G (-q)` converge in prefix and their cocycles converge to the given values; on an isolated side they are
the canonical objects of `ρ` and `-ρ`. -/
def OneSideSpec (C : Canon) (acc : Prop) (F : Filter Slope) (ρ : Slope) (ω : Config) (x y : Vertex)
    (g gn : Ray) (b bn : ℝ) : Prop :=
  (acc → Tendsto (fun q => C.G q ω x) F (𝓝 g) ∧ Tendsto (fun q => C.B q ω x y) F (𝓝 b) ∧
      Tendsto (fun q => C.G (-q) ω x) F (𝓝 gn) ∧ Tendsto (fun q => C.B (-q) ω x y) F (𝓝 bn)) ∧
    (¬ acc → g = C.G ρ ω x ∧ b = C.B ρ ω x y ∧ gn = C.G (-ρ) ω x ∧ bn = C.B (-ρ) ω x y)

/-- **Specification of the one-sided objects**: almost surely, for every `ρ ∈ D ∩ int(J)` and all
`x, y`, the `+` objects are the limits along `q ∈ Q ∩ J`, `r(q) ↓ r(ρ)` when `ρ ∈ D_acc^+` and the canonical objects
`G_ρ`, `B_ρ` (resp. `G_{-ρ}`, `B_{-ρ}`) otherwise, and the `-` objects likewise with `r(q) ↑ r(ρ)` and `D_acc^-`. -/
def IsOneSided (P : Measure Config) (μ : PlaneNorm) (Q : Set Slope) (J : Chart) (C : Canon) (O : OneSided) :
    Prop :=
  ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x y : Vertex,
    OneSideSpec C (ρ ∈ accRight μ (slopeSet P) Q J) (rightFilter μ Q J ρ) ρ ω x y
        (O.Gp ρ ω x) (O.Gnp ρ ω x) (O.Bp ρ ω x y) (O.Bnp ρ ω x y) ∧
      OneSideSpec C (ρ ∈ accLeft μ (slopeSet P) Q J) (leftFilter μ Q J ρ) ρ ω x y
        (O.Gm ρ ω x) (O.Gnm ρ ω x) (O.Bm ρ ω x y) (O.Bnm ρ ω x y)

/-- The jump set `𝒥(ω) = {ρ ∈ D ∩ int(J) : B_{ρ+}^ω ≠ B_{ρ-}^ω}`. -/
def jumpSet (P : Measure Config) (μ : PlaneNorm) (J : Chart) (O : OneSided) (ω : Config) : Set Slope :=
  {ρ | ρ ∈ slopeSet P ∧ ρ ∈ J.int μ ∧ O.Bp ρ ω ≠ O.Bm ρ ω}

/-! ### Basic API -/

theorem rotCLM_apply (x : Plane) : rotCLM x = planeRot x := rfl

theorem smoothSlopes_subset (μ : PlaneNorm) (D Q : Set Slope) : smoothSlopes μ D Q ⊆ D :=
  sdiff_subset

theorem Chart.int_subset_arc (μ : PlaneNorm) (J : Chart) : J.int μ ⊆ J.arc μ :=
  fun _ h => ⟨h.1, Or.inr (Or.inr h.2)⟩

theorem Chart.openBin_subset_arc (μ : PlaneNorm) (J : Chart) (α β : Slope) : J.openBin μ α β ⊆ J.arc μ :=
  fun _ h => h.1

theorem accLeft_subset (μ : PlaneNorm) (D Q : Set Slope) (J : Chart) : accLeft μ D Q J ⊆ D ∩ J.int μ :=
  fun _ h => ⟨h.1, h.2.1⟩

theorem accRight_subset (μ : PlaneNorm) (D Q : Set Slope) (J : Chart) : accRight μ D Q J ⊆ D ∩ J.int μ :=
  fun _ h => ⟨h.1, h.2.1⟩

theorem jumpSet_subset (P : Measure Config) (μ : PlaneNorm) (J : Chart) (O : OneSided) (ω : Config) :
    jumpSet P μ J O ω ⊆ slopeSet P ∩ J.int μ :=
  fun _ h => ⟨h.1, h.2.1⟩

end AhlbergHoffman.A2.PartF
