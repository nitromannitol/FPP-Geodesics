/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core.Cross
public import AhlbergHoffman.A2.PartE.Core.Excess
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Core.Metric

/-!
# Interior tight graphs, the event `Ω_**`, contour rays and the contour bigeodesic

Definitions for the contour argument (the interior-graph proposition, the divergence lemma and the
theorem on the contour bigeodesic).

* `unitStep`, `ContourField`, `fieldRay G ω u x` — a compatible geodesic graph `𝒢_u(ω)` is an arrow field: one
  nearest-neighbour direction at every vertex (the first neighbour `y` in `Σ₄`); its
  trajectory from `x` is `γ_u(x; ω)`. Consecutive vertices are adjacent (`fieldRay_adj`).
* `IsContourGraph P Ga Gb D G` — the specification for the family `𝒢_u(ω)`
  (`u ∈ K(ω) ∩ (0, 𝔏(ω))`): Borel in `(ω, u)` at every vertex; almost surely every `γ_u(x; ω)` is a `b_u`-tight ray in
  `𝒪_J(x)`; `(θ_z, r_z)`-covariant. The specification is existential: the construction via `ℐ_u^*` is the proof
  that such a family exists.
* `IsFamilyAt H ω` — the pointwise content at `ω` of an environmental coalescing family: a geodesic ray
  `H ω x` from every root, all of them coalescing, and covariant, `H(θ_z ω)(x) = H ω (x + z) - z` for every `z`, `x`
  (the three almost sure clauses of `IsCoalescingFamily`, at one `ω`).
* `IsContourEvent P Gm Ga Gb D G Ω` — the specification of the event `Ω = Ω_**` on which the contour argument works: Borel, of probability one, invariant under the lattice shifts, and at every `ω ∈ Ω` the
  properties of the data that are used at a fixed `ω` (metric configuration, the canonical families
  `G_{-a}`, `G_a`, `G_b` at `ω` (the larger event `Ω_0 ⊇ Ω_**` contains the existence theorem for the canonical families of slopes `-a`, `a`, `b ∈ Q`),
  `VariationPath`, covariance of `b`, `r_z`, `K(ω)`, `𝒟(ω)` and of the graph under every shift, tight interior
  graph rays, the divergence of the canonical rays). Other almost sure results of the earlier sections hold almost surely and enter the proofs.
* `leftRay`, `rightRay`, `sideRay` — `g_n^- = γ_{t^+}(x̃_n^-; ω)`, `g_n^+ = γ_{t^-}(x̃_n^+; ω)`;
  `sideTime` — `u_σ(ω)` (`t^+` for `σ = -`, `t^-` for `σ = +`).
* `goodSet` — `Σ_good^+`, `hitSet` — `Λ_*^σ(χ)`, `sigmaSet` — `Σ_σ`,
  `sigmaMeasure` — `P_σ = P_+(· | Σ_σ)`; `lineSucc` — the successor `succ_χ` along `L_*^σ(χ)`:
  the contour bigeodesic `L_*^σ(χ)` is the vertex set `Λ_*^σ(χ)` oriented by
  `succ_χ`.
* `driftObservable` — `f(χ) = (b_{t^+} - B_a)(x̃_0^-, x̃_{-1}^-)`; `boundedSet` — `U_M^0`.

The sign `σ ∈ {-, +}` is a `Bool`: `false` is `-` (left rays `g_n^-`), `true` is `+` (right rays `g_n^+`).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- The four nearest-neighbour unit steps of `ℤ²` (`Σ₄`). -/
def unitStep : Fin 4 → Vertex := ![(1, 0), (0, 1), (-1, 0), (0, -1)]

/-- An arrow field for every environment and parameter: `G ω u x` is the direction of the arrow of `𝒢_u(ω)` at
`x`. -/
abbrev ContourField : Type := Config → ℝ → Vertex → Fin 4

/-- The trajectory `γ_u(x; ω)` of the arrow field `𝒢_u(ω)` from `x`. -/
def fieldRay (G : ContourField) (ω : Config) (u : ℝ) (x : Vertex) : Ray :=
  arrowPath (fun y => unitStep (G ω u y)) x

/-- The specification of the interior-graph proposition for a family of arrow fields
`𝒢_u(ω)`, `u ∈ K(ω) ∩ (0, 𝔏(ω))`: Borel in `(ω, u)` at every vertex; almost surely, for every such `u` and every
`x`, the trajectory `γ_u(x; ω)` is a `b_u`-tight ray (`TightFor`: a geodesic ray with `b_u(γ_k, γ_{k+1}) = T(γ_k,
γ_{k+1})`) in `𝒪_J(x)`; and `(θ_z, r_z)`-covariant: `𝒢_{r_z(u)}(θ_z ω)(x) = 𝒢_u(ω)(x + z)`, i.e.
`γ_{r_z(u)}(x; θ_z ω) = γ_u(x + z; ω) - z`. -/
structure IsContourGraph (P : Measure Config) (Ga Gb : Config → Vertex → Ray) (D : VarData)
    (G : ContourField) : Prop where
  measurable : ∀ x : Vertex, Measurable fun p : Config × ℝ => G p.1 p.2 x
  tight : ∀ᵐ ω ∂P, ∀ u ∈ D.nodes ω ∩ Ioo 0 (D.L ω), ∀ x : Vertex,
    TightFor ω (D.b ω u) (fieldRay G ω u x) ∧ fieldRay G ω u x ∈ gapRays Ga Gb ω x
  covariant : ∀ z : Vertex, ∀ᵐ ω ∂P, ∀ u ∈ D.nodes ω ∩ Ioo 0 (D.L ω), ∀ x : Vertex,
    G (latticeShift z ω) (rParam D.L D.b ω z u) x = G ω u (x + z)

/-- `H` is an environmental coalescing family at `ω`: `H ω x` is a geodesic ray from `x` for every
root `x`, any two of them coalesce, and `H` is covariant at `ω`: `H(θ_z ω)(x) = H ω (x + z) - z` for all `z`, `x`.
These are the three almost sure clauses of `IsCoalescingFamily`, at the single environment `ω`. -/
def IsFamilyAt (H : Config → Vertex → Ray) (ω : Config) : Prop :=
  (∀ x : Vertex, H ω x ∈ rays ω x) ∧ (∀ x y : Vertex, Coalesce (H ω x) (H ω y)) ∧
    ∀ z x : Vertex, H (latticeShift z ω) x = fun k => H ω (x + z) k - z

/-- The specification of the event `Ω = Ω_**`: a Borel event of probability one,
invariant under every lattice shift, at every point of which the configuration is metric and the data have the
properties the contour argument uses at a fixed `ω`: the canonical families `G_{-a}` (`Gm`), `G_a`, `G_b` are coalescing
families at `ω` (the larger event `Ω_0` includes the conclusion of the existence theorem for the canonical
families, for `-a`, `a`, `b ∈ Q`), the variation path and the covariance of `b`, of the reparametrizations `r_z`,
of `K(ω)` and of `𝒟(ω)` under every shift (the parametrization lemma), the tight interior graph rays and their
covariance (the interior-graph proposition), and the divergence of the canonical excess (the divergence lemma). -/
structure IsContourEvent (P : Measure Config) (Gm Ga Gb : Config → Vertex → Ray) (D : VarData)
    (G : ContourField) (Ω : Set Config) : Prop where
  measurableSet : MeasurableSet Ω
  full : P Ωᶜ = 0
  invariant : ∀ (z : Vertex) (ω : Config), latticeShift z ω ∈ Ω ↔ ω ∈ Ω
  metric : ∀ ω ∈ Ω, IsMetricConfig ω
  families : ∀ ω ∈ Ω, IsFamilyAt Gm ω ∧ IsFamilyAt Ga ω ∧ IsFamilyAt Gb ω
  path : ∀ ω ∈ Ω,
    VariationPath ω Ga Gb (D.L ω) (D.b ω) (D.τ ω) (D.σ ω) (D.b ω 0) (D.b ω (D.L ω))
  cocycle_covariant : ∀ ω ∈ Ω, ∀ z : Vertex, ∀ t ∈ Icc 0 (D.L ω), ∀ x y : Vertex,
    D.b (latticeShift z ω) (rParam D.L D.b ω z t) x y = D.b ω t (x + z) (y + z)
  param_zero : ∀ ω ∈ Ω, ∀ z : Vertex, rParam D.L D.b ω z 0 = 0
  param_length : ∀ ω ∈ Ω, ∀ z : Vertex, rParam D.L D.b ω z (D.L ω) = D.L (latticeShift z ω)
  param_monotone : ∀ ω ∈ Ω, ∀ z : Vertex, MonotoneOn (rParam D.L D.b ω z) (Icc 0 (D.L ω))
  nodes_covariant : ∀ ω ∈ Ω, ∀ z : Vertex, rParam D.L D.b ω z '' D.nodes ω = D.nodes (latticeShift z ω)
  goodTimes_covariant : ∀ ω ∈ Ω, ∀ z : Vertex,
    rParam D.L D.b ω z '' D.goodTimes ω = D.goodTimes (latticeShift z ω)
  graph_tight : ∀ ω ∈ Ω, ∀ u ∈ D.nodes ω ∩ Ioo 0 (D.L ω), ∀ x : Vertex,
    TightFor ω (D.b ω u) (fieldRay G ω u x) ∧ fieldRay G ω u x ∈ gapRays Ga Gb ω x
  graph_covariant : ∀ ω ∈ Ω, ∀ z : Vertex, ∀ u ∈ D.nodes ω ∩ Ioo 0 (D.L ω), ∀ x : Vertex,
    G (latticeShift z ω) (rParam D.L D.b ω z u) x = G ω u (x + z)
  diverge : ∀ ω ∈ Ω, CanonicalDiverge Ga Gb D ω

section Rays

variable (D : VarData) (G : ContourField)

/-- The left ray `g_n^- = γ_{t^+}(x̃_n^-; ω)` of a state `χ = (ω, t, s, e⃗)`. -/
noncomputable def leftRay (ξ : CrossState D) (n : ℤ) : Ray :=
  fieldRay G ξ.ω (D.tUpper ξ.ω ξ.t (Ioo_subset_Icc_self ξ.time_window)) (xMinus D ξ n)

/-- The right ray `g_n^+ = γ_{t^-}(x̃_n^+; ω)` of a state `χ = (ω, t, s, e⃗)`. -/
noncomputable def rightRay (ξ : CrossState D) (n : ℤ) : Ray :=
  fieldRay G ξ.ω (D.tLower ξ.ω ξ.t (Ioo_subset_Icc_self ξ.time_window)) (xPlus D ξ n)

/-- `g_n^σ`: `g_n^-` for `σ = -` (`false`), `g_n^+` for `σ = +` (`true`). -/
noncomputable def sideRay (ξ : CrossState D) (σ : Bool) (n : ℤ) : Ray :=
  if σ then rightRay D G ξ n else leftRay D G ξ n

/-- `u_σ(ω)`: `t^+` if `σ = -` (`false`), `t^-` if `σ = +` (`true`), at the time of the state. -/
noncomputable def sideTime (ξ : CrossState D) (σ : Bool) : ℝ :=
  if σ then D.tLower ξ.ω ξ.t (Ioo_subset_Icc_self ξ.time_window)
  else D.tUpper ξ.ω ξ.t (Ioo_subset_Icc_self ξ.time_window)

/-- `Σ_good^+`: the states `χ ∈ Σ_cross^+` with `ω ∈ Ω_**` (here `Ω`), `x̃_n^±(χ)/n → c u_J` as
`n → ±∞` for some `c = |v(χ)| > 0`, all left rays `g_n^-` coalescing into one end `e^-(χ) ∈ 𝒪_J`, all right rays
`g_n^+` coalescing into one end `e^+(χ) ∈ 𝒪_J`, and `end(G_a) ≺ e^+(χ) ≺ e^-(χ) ≺ end(G_b)` in the order of global
ends cut immediately clockwise of `Γ_⋆ = end(G_{-a})` (`Gm = G_{-a}`; `PartD.EndsLT`). -/
def goodSet (Gm Ga Gb : Config → Vertex → Ray) (Ω : Set Config) (u : Plane) :
    Set (CrossState D) :=
  {ξ | ξ ∈ plusSet D Ω u ∧ ξ.ω ∈ Ω ∧
    (∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xMinus D ξ n)) atTop (𝓝 (c • u)) ∧
      Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xMinus D ξ (-(n : ℤ)))) atTop (𝓝 (-(c • u))) ∧
      Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xPlus D ξ n)) atTop (𝓝 (c • u)) ∧
      Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xPlus D ξ (-(n : ℤ)))) atTop (𝓝 (-(c • u)))) ∧
    (∀ m n : ℤ, Coalesce (leftRay D G ξ m) (leftRay D G ξ n)) ∧
    (∀ m n : ℤ, Coalesce (rightRay D G ξ m) (rightRay D G ξ n)) ∧
    EndsCCW (Ga ξ.ω 0) (leftRay D G ξ 0) (Gb ξ.ω 0) ∧
    EndsCCW (Ga ξ.ω 0) (rightRay D G ξ 0) (Gb ξ.ω 0) ∧
    EndsLT (Gm ξ.ω 0) (Ga ξ.ω 0) (rightRay D G ξ 0) ∧
    EndsLT (Gm ξ.ω 0) (rightRay D G ξ 0) (leftRay D G ξ 0) ∧
    EndsLT (Gm ξ.ω 0) (leftRay D G ξ 0) (Gb ξ.ω 0)}

/-- `Λ_*^σ(χ) = liminf_{N → +∞} V(g_{-N}^σ(χ)) = ⋃_{N₀ ≥ 1} ⋂_{N ≥ N₀} V(g_{-N}^σ(χ))`. -/
def hitSet (ξ : CrossState D) (σ : Bool) : Set Vertex :=
  ⋃ N₀ ∈ Ici (1 : ℕ), ⋂ N ∈ Ici N₀, range (sideRay D G ξ σ (-(N : ℤ)))

/-- `Σ_σ = {χ ∈ Σ_good^+ : Λ_*^σ(χ) ≠ ∅}`. -/
def sigmaSet (Gm Ga Gb : Config → Vertex → Ray) (Ω : Set Config) (u : Plane) (σ : Bool) :
    Set (CrossState D) :=
  {ξ | ξ ∈ goodSet D G Gm Ga Gb Ω u ∧ (hitSet D G ξ σ).Nonempty}

/-- `P_σ = P_+(· | Σ_σ)`. -/
noncomputable def sigmaMeasure (P : Measure Config) (Gm Ga Gb : Config → Vertex → Ray) (Ω : Set Config)
    (u : Plane) (σ : Bool) : Measure (CrossState D) :=
  (plusMeasure P D Ω u)[|sigmaSet D G Gm Ga Gb Ω u σ]

/-- The successor `succ_χ(v) = 𝒢_{u_σ(ω)}(ω)(v)` along the contour bigeodesic `L_*^σ(χ)`. -/
noncomputable def lineSucc (ξ : CrossState D) (σ : Bool) (v : Vertex) : Vertex :=
  fieldRay G ξ.ω (sideTime D ξ σ) v 1

end Rays

/-- The observable `f(χ) = (b_{t^+(ω)}^ω - B_a^ω)(x̃_0^-(χ), x̃_{-1}^-(χ))` of the proof that the corner end
intervals are empty, with `B_a = b_0` (parametrization lemma). -/
noncomputable def driftObservable (D : VarData) (ξ : CrossState D) : ℝ :=
  D.b ξ.ω (D.tUpper ξ.ω ξ.t (Ioo_subset_Icc_self ξ.time_window)) (xMinus D ξ 0) (xMinus D ξ (-1)) -
    D.b ξ.ω 0 (xMinus D ξ 0) (xMinus D ξ (-1))

/-- `U_M^0 = {χ ∈ Σ_good^+ : T_ω(x̃_0^-, x̃_0^+) ≤ M}`. -/
def boundedSet (D : VarData) (G : ContourField) (Gm Ga Gb : Config → Vertex → Ray) (Ω : Set Config)
    (u : Plane) (M : ℕ) : Set (CrossState D) :=
  {ξ | ξ ∈ goodSet D G Gm Ga Gb Ω u ∧ (passageTime ξ.ω (xMinus D ξ 0) (xPlus D ξ 0) : ℝ) ≤ M}

/-! ### Basic API -/

section API

theorem unitStep_adj (v : Vertex) (i : Fin 4) : grid.Adj v (v + unitStep i) := by
  rw [grid, SimpleGraph.fromRel_adj]
  refine ⟨?_, ?_⟩
  · fin_cases i <;> simp [unitStep, Prod.ext_iff]
  · fin_cases i <;> simp [unitStep, Prod.ext_iff]

/-- Consecutive vertices of a field trajectory are adjacent. -/
theorem fieldRay_adj (G : ContourField) (ω : Config) (u : ℝ) (x : Vertex) (k : ℕ) :
    grid.Adj (fieldRay G ω u x k) (fieldRay G ω u x (k + 1)) := by
  rw [fieldRay, arrowPath_succ]
  exact unitStep_adj _ _

theorem fieldRay_zero (G : ContourField) (ω : Config) (u : ℝ) (x : Vertex) :
    fieldRay G ω u x 0 = x := rfl

/-- Compatibility: the trajectory from a vertex of `γ_u(x)` is the tail of `γ_u(x)`. -/
theorem fieldRay_add (G : ContourField) (ω : Config) (u : ℝ) (x : Vertex) (k j : ℕ) :
    fieldRay G ω u (fieldRay G ω u x k) j = fieldRay G ω u x (k + j) :=
  arrowPath_add _ x k j

variable {D : VarData} {G : ContourField}

theorem sideRay_false (ξ : CrossState D) (n : ℤ) : sideRay D G ξ false n = leftRay D G ξ n := rfl

theorem sideRay_true (ξ : CrossState D) (n : ℤ) : sideRay D G ξ true n = rightRay D G ξ n := rfl

theorem goodSet_subset_plusSet {Gm Ga Gb : Config → Vertex → Ray} {Ω : Set Config} {u : Plane} :
    goodSet D G Gm Ga Gb Ω u ⊆ plusSet D Ω u :=
  fun _ h => h.1

theorem sigmaSet_subset_goodSet {Gm Ga Gb : Config → Vertex → Ray} {Ω : Set Config} {u : Plane}
    (σ : Bool) : sigmaSet D G Gm Ga Gb Ω u σ ⊆ goodSet D G Gm Ga Gb Ω u :=
  fun _ h => h.1

theorem mem_hitSet {ξ : CrossState D} {σ : Bool} {v : Vertex} :
    v ∈ hitSet D G ξ σ ↔ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → v ∈ range (sideRay D G ξ σ (-(N : ℤ))) := by
  simp [hitSet]

end API

end AhlbergHoffman.A2.PartE
