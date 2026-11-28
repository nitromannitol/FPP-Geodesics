/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core.Cones
public import AhlbergHoffman.A2.Statements.LatticeShift

/-!
# Bigeodesic families `Qbi`, the telescoping objects

Definitions of the families `Qbi_{x,I,P_*}(ω)`, of the telescoping objects. Almost-sure events (`Ω_1`, `Ω_2`, `Ω_{1,fin}`) are not part of the definitions: every set below is
defined for every `ω` by its formula, and the statements say `∀ᵐ ω ∂P, …`.

`Sbi(x; ω)` is exactly `bigeoSlopes ω x` (Slopes.lean); `mem_bigeoSlopes_iff_Qbi_nonempty`
records `ρ ∈ Sbi(x; ω) ↔ Qbi_{x,{ρ}}(ω) ≠ ∅`.

* `pathSpace x` — `𝒫_x`, the two-sided infinite nearest-neighbour paths with `q₀ = x`;
* `IsSimplePathFrom x P` — `P_*` is a finite simple nearest-neighbour path from `x` (written, as in
  `PartD.cyl`, by its vertices `P` after the root; its length is `k₀ = P.length`);
* `IsRationalBin μ Q J α β` — `I = (α, β)_J` is a rational bin: `α, β ∈ Q ∩ J`, `r(α) < r(β)`;
* `Qbi ω x I P`, `Qbi₀ ω x I` — `Qbi_{x,I,P_*}(ω)` and `Qbi_{x,I}(ω) = Qbi_{x,I,(x)}(ω)`;
* `horizLattice H₀` — `Λ = Λ_{H₀} = ℓ(H₀) ℤ e₁`;
* `triExcess ω y w⁻ w⁺` — `Δ(y; w⁻, w⁺) = T(y, w⁻) + T(y, w⁺) - T(w⁻, w⁺)`;
* `IsBinEventFamily` — `B_I(x)`, `x ∈ Λ`, a `θ_{ℓ e₁}`-covariant Borel event family inside the bin event;
* `IsFirstReturn` — `y = y_I(x)`, the first return to `B_I` along `Λ`;
* `crossingSum`, `IsCrossingExcess` — `B_α(y, x) + B_{-β}(y, x)` and `X_I(x)`;
* `UsesEdge q e` — `e ∈ E(q)` for a bigeodesic `q`;
* `slopesThroughEdge`, `heavyConeEvent`, `heavyEdgeCount` — `{ρ ∈ int(J) : ∃ q bigeodesic through e₀, ρ(q⁺) = ρ}`,
  the event `{ω_{e₀} > t₀, max_{u ∈ K₁(0)} H_J(u; ω) ≤ H₀}` and `N_{e₀}(H₀; ω)`;
* `edgeBinEvent` — `A^I_{e₀}(H₀)` (the Borel event of the proof that the expected count is finite);
* `heavyBigeoSlopes`, `heavyEventA`, `horizontalSet` — `Sbi^heavy(x; ω)`, `A_{H₀}(x)`, `S_{H₀}(x, ρ; ω)`.
-/

@[expose] public section

open Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-! ### Path spaces and the families `Qbi` (lines 66, 258–262) -/

/-- `𝒫_x`: the two-sided infinite nearest-neighbour paths `q = (q_j)_{j ∈ ℤ}` rooted at `q₀ = x`.
(The compact topology is the product topology on `ℤ → ℤ²`, `ℤ²` discrete.) -/
def pathSpace (x : Vertex) : Set (ℤ → Vertex) :=
  {q | q 0 = x ∧ ∀ i : ℤ, grid.Adj (q i) (q (i + 1))}

/-- `P_*` is a finite simple nearest-neighbour path from `x`: `(x, P₁, …, P_{k₀})` has distinct
vertices and consecutive vertices adjacent. `P` is the list `[P₁, …, P_{k₀}]` of the vertices after the root, as
in `PartD.cyl`; `k₀ = P.length`, and `P = []` is the path `(x)` with no prefix constraint. -/
def IsSimplePathFrom (x : Vertex) (P : List Vertex) : Prop :=
  (x :: P).Nodup ∧ (x :: P).IsChain grid.Adj

/-- A **rational bin** `I = (α, β)_J`: `α, β ∈ Q ∩ J` with `r(α) < r(β)`; the bin itself is
`J.openBin μ α β`. -/
def IsRationalBin (μ : PlaneNorm) (Q : Set Slope) (J : Chart) (α β : Slope) : Prop :=
  α ∈ Q ∧ α ∈ J.arc μ ∧ β ∈ Q ∧ β ∈ J.arc μ ∧ Chart.r α < Chart.r β

/-- **`Qbi_{x,I,P_*}(ω)`**, for a slope set `I` (a rational bin
`I = (α, β)_J` or `int(J)`) and a finite path `P_*` from `x` given by `P` (the vertices after the root, `k₀ = P.length`):
the bigeodesics `q` with `q₀ = x` (distinct vertices, every finite segment geodesic) whose forward ray `q⁺ = (q_j)_{j ≥ 0}`
is Busemann-linear to a slope `ρ ∈ I` (the label `ρ(q⁺)` is unique, a theorem) and with `q⁺[0, k₀] = P_*`. -/
def Qbi (ω : Config) (x : Vertex) (I : Set Slope) (P : List Vertex) : Set (ℤ → Vertex) :=
  {q | q 0 = x ∧ Function.Injective q ∧ IsBigeodesic ω q ∧
    (∃ ρ ∈ I, BusemannLinearTo ω (fun n : ℕ => q n) ρ) ∧
    PartD.pathPrefix (fun n : ℕ => q n) P.length = P}

/-- `Qbi_{x,I}(ω) := Qbi_{x,I,(x)}(ω)`: the empty prefix, no constraint on `q⁺[0, 0]`. -/
def Qbi₀ (ω : Config) (x : Vertex) (I : Set Slope) : Set (ℤ → Vertex) :=
  Qbi ω x I []

/-- `e ∈ E(q)` for a doubly infinite path `q`: `q` traverses the edge `e` between two
consecutive vertices `q_j, q_{j+1}`, `j ∈ ℤ`. -/
def UsesEdge (q : ℤ → Vertex) (e : Edge) : Prop :=
  ∃ n : ℤ, s(q n, q (n + 1)) = (e : Sym2 Vertex)

/-! ### The telescoping objects of the telescoping bound -/

/-- The lattice `Λ = Λ_{H₀} = ℓ(H₀) ℤ e₁ = {(ℓ k, 0) : k ∈ ℤ}`, `ℓ = ell H₀`. -/
def horizLattice (H₀ : ℝ) : Set Vertex :=
  {v | ∃ k : ℤ, v = ((ell H₀ : ℤ) * k, 0)}

/-- `Δ(y; w⁻, w⁺) = T(y, w⁻) + T(y, w⁺) - T(w⁻, w⁺)`; its nonnegativity is a property. -/
noncomputable def triExcess (ω : Config) (y wm wp : Vertex) : ℝ :=
  (passageTime ω y wm : ℝ) + passageTime ω y wp - passageTime ω wm wp

/-- **The event family `B_I(x)`**, `x ∈ Λ_{H₀}`: for every `x ∈ Λ`, `B x` is Borel, contained in
`{H_J(x; ω) ≤ H₀, Sbi(x; ω) ∩ I ≠ ∅}` (without the clause `ω ∈ Ω_1`, which the statements say almost surely)
and `θ_{ℓ e₁}`-covariant: `B x = θ_x⁻¹ B 0` (`latticeShift x ⁻¹' B 0`). It is a hypothesis family, not a
constructed object. Instances built from `C` (through `coneHeight`) satisfy the clauses
only after intersection with a shift-invariant Borel full event `Ω'` (`B x ∩ Ω'`), which the statements applying
the telescoping argument construct. -/
def IsBinEventFamily (C : Canon) (J : Chart) (H₀ : ℝ) (I : Set Slope) (B : Vertex → Set Config) : Prop :=
  ∀ x ∈ horizLattice H₀, MeasurableSet (B x) ∧
    B x ⊆ {ω | coneHeight C J ω x ≤ (H₀ : EReal) ∧ (bigeoSlopes ω x ∩ I).Nonempty} ∧
    B x = latticeShift x ⁻¹' B 0

/-- **The first return `y = y_I(x)`**: `y` is the minimum of `{y ∈ Λ ∩ (x, ∞)e₁ : ω ∈ B_I(y)}`,
i.e. `y ∈ Λ_{H₀}`, `y₁ > x₁`, `ω ∈ B y`, and no `y' ∈ Λ_{H₀}` with `y'₁ > x₁`, `ω ∈ B y'` has `y'₁ < y₁`.
A relation, since the minimum exists only almost surely on `B_I(x)`. -/
def IsFirstReturn (H₀ : ℝ) (B : Vertex → Set Config) (x : Vertex) (ω : Config) (y : Vertex) : Prop :=
  y ∈ horizLattice H₀ ∧ x.1 < y.1 ∧ ω ∈ B y ∧
    ∀ y' ∈ horizLattice H₀, x.1 < y'.1 → ω ∈ B y' → y.1 ≤ y'.1

/-- `B_α(y, x) + B_{-β}(y, x)`: the sum of the Busemann cocycles of the canonical families
`G_α` and `G_{-β}` (`C.B α`, `C.B (-β)`) evaluated at `(y, x)`. -/
noncomputable def crossingSum (C : Canon) (α β : Slope) (ω : Config) (x y : Vertex) : ℝ :=
  C.B α ω y x + C.B (-β) ω y x

/-- **`X_I(x; ω) = v`**: `X_I(x) = (B_α(y_I(x), x) + B_{-β}(y_I(x), x)) 1_{B_I(x)}`, i.e. `v = 0`
off `B_I(x)` and `v = crossingSum C α β ω x y` for the first return `y = y_I(x)` on `B_I(x)`. A relation: on `B_I(x)`
the value is defined only where the first return exists (almost surely), so no default value is
chosen elsewhere. -/
def IsCrossingExcess (H₀ : ℝ) (C : Canon) (α β : Slope) (B : Vertex → Set Config) (x : Vertex) (ω : Config)
    (v : ℝ) : Prop :=
  (ω ∈ B x → ∃ y, IsFirstReturn H₀ B x ω y ∧ v = crossingSum C α β ω x y) ∧ (ω ∉ B x → v = 0)

/-! ### The heavy-edge slope count and the finite vertex slope multiplicity -/

/-- `{ρ ∈ int(J) : ∃ q bigeodesic through e₀ with ρ(q⁺) = ρ}`: the slopes in `int(J)` to which
the forward ray `q⁺` of a bigeodesic `q` traversing the edge `e₀` is Busemann-linear. -/
def slopesThroughEdge (μ : PlaneNorm) (J : Chart) (ω : Config) (e₀ : Edge) : Set Slope :=
  {ρ | ρ ∈ J.int μ ∧ ∃ q : ℤ → Vertex, Function.Injective q ∧ IsBigeodesic ω q ∧ UsesEdge q e₀ ∧
    BusemannLinearTo ω (fun n : ℕ => q n) ρ}

/-- The event `{ω_{e₀} > t₀, max_{u ∈ K₁(0)} H_J(u; ω) ≤ H₀}`: the edge `e₀` is heavy (`t₀` is the
threshold of the finite-energy clause of Assumption A2) and the cone heights of `K₁(0)` are at most `H₀`. -/
def heavyConeEvent (C : Canon) (J : Chart) (t₀ H₀ : ℝ) (e₀ : Edge) : Set Config :=
  {ω | t₀ < (ω e₀ : ℝ) ∧ ∀ u ∈ boxK 1 0, coneHeight C J ω u ≤ (H₀ : EReal)}

/-- **`N_{e₀}(H₀; ω)`**: `|{ρ ∈ int(J) : ∃ q bigeodesic through e₀ with ρ(q⁺) = ρ}|` times the
indicator `1_{ω_{e₀} > t₀, max_{u ∈ K₁(0)} H_J(u; ω) ≤ H₀}`, with the cardinality in `ℕ∞` (the count may be
infinite a priori; its finiteness in expectation is proved separately) cast to `[0, ∞]`, and the
product with the indicator read with the convention `∞ · 0 = 0` (`Set.indicator`). -/
noncomputable def heavyEdgeCount (μ : PlaneNorm) (C : Canon) (J : Chart) (t₀ H₀ : ℝ) (e₀ : Edge) :
    Config → ℝ≥0∞ :=
  (heavyConeEvent C J t₀ H₀ e₀).indicator fun ω => ((slopesThroughEdge μ J ω e₀).encard : ℝ≥0∞)

/-- The Borel event `A^I_{e₀}(H₀)` of the proof that the expected count is finite (without `ω ∈ Ω_1`):
`max_{u ∈ K₁(0)} H_J(u; ω) ≤ H₀`, `ω_{e₀} > t₀` and `∃ q ∈ Qbi_{0,I}(ω)` with `e₀ ∈ E(q)`. -/
def edgeBinEvent (C : Canon) (J : Chart) (t₀ H₀ : ℝ) (e₀ : Edge) (I : Set Slope) : Set Config :=
  heavyConeEvent C J t₀ H₀ e₀ ∩ {ω | ∃ q ∈ Qbi₀ ω 0 I, UsesEdge q e₀}

/-! ### Heavy slopes and the horizontal sets of the two-sided infinitude -/

/-- **`Sbi^heavy(x; ω)`**: the slopes `ρ ∈ int(J)` such that some edge `e ∋ x` with `ω_e > t₀` is
traversed by a `q ∈ Qbi_{x,int(J)}(ω)` with `ρ(q⁺) = ρ` (`q⁺` Busemann-linear to `ρ`). -/
def heavyBigeoSlopes (μ : PlaneNorm) (J : Chart) (t₀ : ℝ) (ω : Config) (x : Vertex) : Set Slope :=
  {ρ | ρ ∈ J.int μ ∧ ∃ e : Edge, x ∈ (e : Sym2 Vertex) ∧ t₀ < (ω e : ℝ) ∧
    ∃ q ∈ Qbi₀ ω x (J.int μ), BusemannLinearTo ω (fun n : ℕ => q n) ρ ∧ UsesEdge q e}

/-- **`A_{H₀}(x)`**, without the clause `ω ∈ Ω_1` (the statements say it almost surely):
`max_{u ∈ K₁(x)} H_J(u; ω) ≤ H₀` and `Sbi^heavy(x; ω) ≠ ∅`. -/
def heavyEventA (μ : PlaneNorm) (C : Canon) (J : Chart) (t₀ H₀ : ℝ) (x : Vertex) : Set Config :=
  {ω | (∀ u ∈ boxK 1 x, coneHeight C J ω u ≤ (H₀ : EReal)) ∧ (heavyBigeoSlopes μ J t₀ ω x).Nonempty}

/-- **`S_{H₀}(x, ρ; ω)`**: `{y ∈ x + Λ_{H₀} : ω ∈ A_{H₀}(y), ρ ∈ Sbi^heavy(y; ω)}`. -/
def horizontalSet (μ : PlaneNorm) (C : Canon) (J : Chart) (t₀ H₀ : ℝ) (x : Vertex) (ρ : Slope) (ω : Config) :
    Set Vertex :=
  {y | y - x ∈ horizLattice H₀ ∧ ω ∈ heavyEventA μ C J t₀ H₀ y ∧ ρ ∈ heavyBigeoSlopes μ J t₀ ω y}

/-! ### Basic API -/

section API

variable {ω : Config} {x : Vertex} {I I' : Set Slope} {P : List Vertex} {q : ℤ → Vertex}

theorem mem_Qbi :
    q ∈ Qbi ω x I P ↔ q 0 = x ∧ Function.Injective q ∧ IsBigeodesic ω q ∧
      (∃ ρ ∈ I, BusemannLinearTo ω (fun n : ℕ => q n) ρ) ∧
      PartD.pathPrefix (fun n : ℕ => q n) P.length = P :=
  Iff.rfl

theorem mem_Qbi₀ :
    q ∈ Qbi₀ ω x I ↔ q 0 = x ∧ Function.Injective q ∧ IsBigeodesic ω q ∧
      (∃ ρ ∈ I, BusemannLinearTo ω (fun n : ℕ => q n) ρ) :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, rfl⟩⟩

theorem Qbi.isBigeodesic (h : q ∈ Qbi ω x I P) : IsBigeodesic ω q :=
  h.2.2.1

theorem Qbi.injective (h : q ∈ Qbi ω x I P) : Function.Injective q :=
  h.2.1

theorem Qbi.zero (h : q ∈ Qbi ω x I P) : q 0 = x :=
  h.1

theorem Qbi_mono (h : I ⊆ I') : Qbi ω x I P ⊆ Qbi ω x I' P :=
  fun _ hq => ⟨hq.1, hq.2.1, hq.2.2.1, (fun ⟨ρ, hρ, hl⟩ => ⟨ρ, h hρ, hl⟩) hq.2.2.2.1, hq.2.2.2.2⟩

/-- The segments `(q_i, q_{i+1})` of a bigeodesic are edges of `ℤ²` (bigeodesics are nearest-neighbour
paths). -/
theorem adj_of_isBigeodesic (hq : IsBigeodesic ω q) (i : ℤ) : grid.Adj (q i) (q (i + 1)) := by
  obtain ⟨hg, -⟩ := hq i
  simpa using hg 0

theorem Qbi_subset_pathSpace : Qbi ω x I P ⊆ pathSpace x :=
  fun _ hq => ⟨hq.1, adj_of_isBigeodesic hq.2.2.1⟩

/-- `ρ ∈ Sbi(x; ω) ↔ Qbi_{x,{ρ}}(ω) ≠ ∅`: `bigeoSlopes ω x` is `Sbi(x; ω)`. -/
theorem mem_bigeoSlopes_iff_Qbi_nonempty {ρ : Slope} :
    ρ ∈ bigeoSlopes ω x ↔ (Qbi₀ ω x {ρ}).Nonempty := by
  constructor
  · rintro ⟨q, hinj, hbi, h0, hl⟩
    exact ⟨q, h0, hinj, hbi, ⟨ρ, rfl, hl⟩, rfl⟩
  · rintro ⟨q, h0, hinj, hbi, ⟨ρ', hρ', hl⟩, -⟩
    rw [Set.mem_singleton_iff] at hρ'
    subst hρ'
    exact ⟨q, hinj, hbi, h0, hl⟩

theorem mem_horizLattice {H₀ : ℝ} {v : Vertex} : v ∈ horizLattice H₀ ↔ ∃ k : ℤ, v = ((ell H₀ : ℤ) * k, 0) :=
  Iff.rfl

end API

end AhlbergHoffman.A2.PartF
