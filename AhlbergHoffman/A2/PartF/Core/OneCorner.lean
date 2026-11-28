/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Contour.Basic
public import AhlbergHoffman.A2.PartF.Core.Slopes
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Statements.PassageTime
public import Mathlib.Probability.ConditionalProbability

/-!
# The one-corner crossing system (cell form)

Definitions for the one-corner crossing system. `C : Canon` gives the canonical families `G_r` and their Busemann cocycles `B_r`
(`IsCanon` is a hypothesis of the statements); `r₁, r₂` are the two slopes of `D ∩ int(I_p)`, `a` the
left endpoint of `I_p = [a, b]`, and `u = u_p = p/|p|` (`IsCornerDir`).

**Cell form.** The written crossing system runs over the triangulation `𝒯_tri` and its six oriented edges
`E⃗_tri^0`, with the piecewise affine interpolant `A^aff` of `A`. As in `PartB.CornerFlux` and
`PartE.Core.Cross`, a state is here a directed crossing of a regular level `s` of `A` through a lattice edge of a
dual cell `q` (edge `i : Fin 4` of the square `q`, from `corner q i` to `corner q (i + 1)`), and the step `S` moves to
the next crossed lattice edge (the reference cell has four edges instead of the six oriented edges of `𝒯_tri` at
`0`; only the diagonal crossings of `𝒯_tri` are skipped; the reference edges of the eastward and northward crossings
are the right and top edges of the reference cell, the translates by `e₁` and `e₂` of the written `{0, e₂}` and
`{0, e₁}`). The level curve `Γ` and its sequence of crossed lattice
edges are as in the written proof. As in `PartE`, the higher endpoint `x⁻ = corner q i` has `A > s`, the lower endpoint
`x⁺ = corner q (i + 1)` has `A < s`, and the written `S` (orientation with `{A^aff > s}` on the left) is the
corner-flux *predecessor* (`Contour.predData`). Neither `𝒯_tri`, nor `A^aff`, nor the planar fact in
triangulated form is defined here: the planar fact is proved separately in cell form.

**Why the crossing system of `PartE` is not reused.** The `CrossState D` of `PartE` has a time
`t ∈ (0, 𝔏(ω))`, and its `crossSet`, `crossMeasure`, `crossStep` are those of the *marked* system: `crossSet` asks
`t ∈ D.goodTimes ω` (`∑_e c_e |∂_t b_t(e)| = 1`, `r_z' = m_z`), and `crossStep = translatedPredecessor` moves
`(ω, t, s)` to `(θ_z ω, r_z(t), (s - a_t(z)) / m_z(t))` (and is the identity, an `if` fallback, where the translated
profile law `TransAt` fails). For the level function `A` of the one-corner theorem (one cocycle, no time) the shift is
`S(ω, s, e⃗) = (θ_{z₁} ω, s - A(z₁), e⃗₁)` without rescaling or reparametrization; with the dummy family
`b_t = (1 - t) B_{r₁} + t B_{r₂}` on `𝔏 = 1` the marked shift would have `m_z(t) = ∑_e c_{e-z} |A(e)| ≠ 1`, `TransAt`
would fail and `crossStep` would be the junk identity. So the crossing system of the one-corner theorem is defined directly,
without a time, mirroring `CrossingState` and the maps of `PartE`; the cell step `Contour.succData`/`predData` of `PartB`,
the orbit maps (`crossAt`, `zPos`, `xMinus`, `xPlus`, `HasVelocity`, `plusSet`, `plusMeasure`) and the pockets
(`pocketLine`, `pocketVertices`, `outerVertices`) have the same definitions as in `PartE`. The states carry only the raw
data `(ω, s, q, i)`: `s ∉ A(ℤ²)` and `A(x⁻) > s > A(x⁺)` are the predicate `IsCrossing` (the clauses of `Σ_cross`),
not fields, because the shifted state `(θ_{z₁} ω, s - A(z₁), 0, i₁)` is again a crossing only almost surely (it
uses `A^{θ_z ω}(x) = A^ω(x + z) - A^ω(z)`, proved in `PartF`); with proof fields `S` would need a
junk fallback, and as a total formula on raw data `S` has none (the formula is that of the written proof for every `ω`).

* `level C r₁ r₂ ω` — the cocycle `A(x) = (B_{r₂} - B_{r₁})(0, x)`; the crossing system below is for any
  level function `A : Config → Vertex → ℝ`, and the one-corner theorem takes `A := level C r₁ r₂`;
* `State`, `IsCrossing`, `crossSet` — the states `(ω, s, q, i)` and `Σ_cross`;
* `crossMeasure` — `dM = P(dω) 1{A(x⁺) < s < A(x⁻)} ds` on `Σ_cross`;
* `crossNext`, `crossPrev`, `moveBack`, `crossStep`, `crossBack` — the fixed-environment cell step, the marked shift
  `(ω, s, q, i) ↦ (θ_q ω, s - A(q), 0, i)` and the bijection `S` with its inverse `S⁻¹`;
* `crossAt`, `zPos`, `xMinus`, `xPlus`, `crossedEdge`, `crossMid`, `midDisp` — the orbit data `ẽ_n(χ)`, `z_n(χ)`,
  `x̃_n^±(χ)`, the closed crossed edge, the midpoints and `d_mid`;
* `HasVelocity`, `plusSet`, `plusMeasure` — `v(χ) = lim x̃_n^±(χ)/n`, `Σ_cross^+ = {v · u_p > 0}`, `P_+ = M(· | Σ_cross^+)`;
* `drift` — `f(χ) = (B_{r₂} - B_a)(x̃_0^-, x̃_{-1}^-)`; `boundedSet` — `U_M`;
* `leftRay`, `rightRay`, `pocketLine`, `pocketVertices`, `outerVertices`, `pocketClosure` — `G_{r₂}(x̃_n^-)`,
  `G_{r₁}(x̃_n^+)`, the curve `Λ_n` and the lattice vertices of `W_n`, `U_n` and `W̄_n`;
* `rayCurve`, `CrossedEdgeClear`, `meetVertices` — the polygonal curve of a ray, the condition
  `ẽ_{-N} ∩ (ẽ_0 ∪ G_a(x̃_0^-)) = ∅` at `N ≥ N_*(χ)` and the set containing `w_N`;
* `IsCornerDir`, `IsSmoothDir` — `u_p = p/|p|` and `S_ρ = {u_ρ}` for `ρ ∈ D_sm`.

The corollary on bigeodesic rays needs no further definition: `ρ(q^±)` is the relation `BusemannLinearTo ω q^± ρ`, `q⁺ = fun n : ℕ => q n`,
`q⁻ = fun n : ℕ => q (-n)`, `D_sm = smoothSlopes μ D Q`, `Dir(g) = dir g` (`AhlbergHoffman.dir`), `u_ρ` is
`IsSmoothDir`.

Not defined here: the almost-sure events `Ω_*`, `Ω_1`; the velocity as a function (`v(χ)` is the relation
`HasVelocity`, existence a.e. is proved separately); `N_*(χ)` and `w_N` as values (existential data: `N_*` is a threshold
for `CrossedEdgeClear`, `w_N ∈ meetVertices`); `M(χ)`, `N_k`, `M_0` (existential data of the application of the ergodic theorem);
the sums `S_N^{(-)}` and the displays, the compact-loop and finiteness claims and the
properties `z_{n+m} = z_n + z_m ∘ S^n`, `π_Ω # P_+ ≪ P` (all proved separately).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour

namespace OneCorner

/-! ### The cocycle `A` (line 153) -/

/-- The cocycle `A(x) := (B_{r₂} - B_{r₁})(0, x)`, `x ∈ ℤ²`, of the two canonical Busemann cocycles
`B_{r₁}`, `B_{r₂}` of `C` at `r₁`, `r₂`. -/
noncomputable def level (C : Canon) (r₁ r₂ : Slope) (ω : Config) (x : Vertex) : ℝ :=
  C.B r₂ ω 0 x - C.B r₁ ω 0 x

/-! ### The crossing space and its measure (lines 155–159) -/

/-- A crossing state (cell form): an environment `ω`, a level `s`, a dual cell `q` and an edge
`i : Fin 4` of it (from `corner q i` to `corner q (i + 1)`). In the written notation `e⃗ = (x⁻, x⁺)` with
`x⁻ = corner q i` and `x⁺ = corner q (i + 1)`; the clauses `s ∉ A(ℤ²)` and `A(x⁻) > s > A(x⁺)` of `Σ_cross` are the
predicate `IsCrossing`, not fields (see the module docstring). -/
structure State where
  /-- The environment `ω`. -/
  ω : Config
  /-- The level `s`. -/
  s : ℝ
  /-- The lower-left index of the dual cell. -/
  q : Vertex
  /-- The edge of the cell. -/
  i : Fin 4

namespace State

/-- The coordinates of a state. -/
def coord (ξ : State) : Config × ℝ × Vertex × Fin 4 :=
  (ξ.ω, ξ.s, ξ.q, ξ.i)

instance : MeasurableSpace State :=
  MeasurableSpace.comap coord inferInstance

theorem coord_measurable : Measurable (coord : State → Config × ℝ × Vertex × Fin 4) :=
  comap_measurable _

end State

section Crossing

variable (A : Config → Vertex → ℝ)

/-- The clauses of `Σ_cross` on the level: the level `s` is not a value of `A(ℤ²)` (`s ∉ A(ℤ²)`)
and the edge `i` of the cell `q` is crossed from above, `A(x⁻) > s > A(x⁺)` for `x⁻ = corner q i`,
`x⁺ = corner q (i + 1)` (`Contour.IsOutgoing`). -/
def IsCrossing (ξ : State) : Prop :=
  ξ.s ∉ Set.range (A ξ.ω) ∧ IsOutgoing (A ξ.ω) ξ.s ξ.q ξ.i

/-- **The crossing space `Σ_cross`** (cell form): the states at the reference cell `q = 0`
with `s ∉ A(ℤ²)` and `A(x⁻) > s > A(x⁺)`. The almost-sure event `ω ∈ Ω_*` is not part of the definition. -/
def crossSet : Set State :=
  {ξ | ξ.q = 0 ∧ IsCrossing A ξ}

/-- **The measure `M`** (cell form): `dM = P(dω) 1{A(x⁺) < s < A(x⁻)} ds` on `Σ_cross`, as the sum
over the four edge types `i` of the product measure `P ⊗ ds` restricted to the crossings of the reference edge `i`,
pushed to the states `(ω, s, 0, i)`. -/
noncomputable def crossMeasure (P : Measure Config) : Measure State :=
  ∑ i : Fin 4, ((P.prod volume).restrict {p : Config × ℝ | IsCrossing A ⟨p.1, p.2, 0, i⟩}).map
    (fun p : Config × ℝ => (⟨p.1, p.2, 0, i⟩ : State))

/-! ### The step `S` and the orbit data (line 159) -/

/-- The next crossing of the level curve in the fixed environment and the written direction (cell
form): the corner-flux predecessor `Contour.predData` of the cell and edge, in the environment `ξ.ω`. -/
noncomputable def crossNext (ξ : State) : State :=
  ⟨ξ.ω, ξ.s, (predData (A ξ.ω) ξ.s (ξ.q, ξ.i)).1, (predData (A ξ.ω) ξ.s (ξ.q, ξ.i)).2⟩

/-- The previous crossing of the level curve in the fixed environment (the inverse of `crossNext` on crossings): the
corner-flux successor `Contour.succData`. -/
noncomputable def crossPrev (ξ : State) : State :=
  ⟨ξ.ω, ξ.s, (succData (A ξ.ω) ξ.s (ξ.q, ξ.i)).1, (succData (A ξ.ω) ξ.s (ξ.q, ξ.i)).2⟩

/-- The marked shift: the cell `q` of `ζ` is moved back to the reference cell,
`(ω, s, q, i) ↦ (θ_q ω, s - A(q), 0, i)`, where `(θ_z ω)_e = ω_{e+z}` (`latticeShift`). -/
noncomputable def moveBack (ζ : State) : State :=
  ⟨latticeShift ζ.q ζ.ω, ζ.s - A ζ.ω ζ.q, 0, ζ.i⟩

/-- **The curve-following map `S`** (cell form): step to the next crossed lattice edge and shift by
`z₁`, `S(ω, s, e⃗) = (θ_{z₁} ω, s - A(z₁), e⃗₁)`. It is this formula for every state; that it is a Borel
bijection of `Σ_cross` preserving `M` is proved separately in `PartF`. -/
noncomputable def crossStep (ξ : State) : State :=
  moveBack A (crossNext A ξ)

/-- The inverse `S⁻¹` of the curve-following map (cell form): shift the previous crossing back
to the reference cell. -/
noncomputable def crossBack (ξ : State) : State :=
  moveBack A (crossPrev A ξ)

/-- The `n`-th crossing (`n ∈ ℤ`) of the level curve `Γ` through `ξ`, in the fixed environment `ξ.ω`:
the crossed edges `ẽ_n(χ)` along the `S`-orbit of `χ`. The written `S`-orbit is this sequence moved to the reference
cell by `θ_{z_n}`, which agrees with it almost surely by `A^{θ_z ω}(x) = A^ω(x + z) - A^ω(z)`, proved separately. -/
noncomputable def crossAt (ξ : State) : ℤ → State
  | Int.ofNat n => (crossNext A)^[n] ξ
  | Int.negSucc n => (crossPrev A)^[n + 1] ξ

/-- `z_n(χ)`: the offset of the cell of the `n`-th crossing from that of `χ`
(`z_0 = 0`; in cell form `ẽ_n = z_n + e⃗_n` is replaced by the edge of the cell `ξ.q + z_n`). -/
noncomputable def zPos (ξ : State) (n : ℤ) : Vertex :=
  (crossAt A ξ n).q - ξ.q

/-- `x̃_n^-(χ)`: the higher endpoint `corner q i` (`A > s`) of the `n`-th crossed edge `ẽ_n(χ)`. -/
noncomputable def xMinus (ξ : State) (n : ℤ) : Vertex :=
  corner (crossAt A ξ n).q (crossAt A ξ n).i

/-- `x̃_n^+(χ)`: the lower endpoint `corner q (i + 1)` (`A < s`) of the `n`-th crossed edge `ẽ_n(χ)`. -/
noncomputable def xPlus (ξ : State) (n : ℤ) : Vertex :=
  corner (crossAt A ξ n).q ((crossAt A ξ n).i + 1)

/-- The crossed `1`-simplex `ẽ_n(χ) = [x̃_n^-(χ), x̃_n^+(χ)] ⊆ ℝ²`: the closed lattice edge of the
`n`-th crossing. -/
noncomputable def crossedEdge (ξ : State) (n : ℤ) : Set Plane :=
  segment ℝ (toPlane (xMinus A ξ n)) (toPlane (xPlus A ξ n))

/-- The midpoint of the crossed edge `ẽ_n(χ)`. -/
noncomputable def crossMid (ξ : State) (n : ℤ) : Plane :=
  midpoint ℝ (toPlane (xMinus A ξ n)) (toPlane (xPlus A ξ n))

/-- `d_mid(χ)`: the displacement between the midpoints of `ẽ_0` and `ẽ_1`. -/
noncomputable def midDisp (ξ : State) : Plane :=
  crossMid A ξ 1 - crossMid A ξ 0

/-! ### The velocity and the event `Σ_cross^+` (line 165) -/

/-- `v` is the velocity of the crossing sequence of `ξ`: `x̃_n^±(χ)/n → v` as `n → ±∞`, for both
endpoints (they differ by a unit step). The velocity `v(χ) := lim x̃_n^±(χ)/n` is this relation; its existence
`M`-a.e. is proved separately. -/
def HasVelocity (ξ : State) (v : Plane) : Prop :=
  (Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xMinus A ξ n)) atTop (𝓝 v) ∧
      Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xMinus A ξ (-(n : ℤ)))) atTop (𝓝 (-v))) ∧
    (Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xPlus A ξ n)) atTop (𝓝 v) ∧
      Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xPlus A ξ (-(n : ℤ)))) atTop (𝓝 (-v)))

/-- `Σ_cross^+ = {v · u_p > 0}`: the states of `Σ_cross` whose crossing sequence has a velocity `v`
with `v · u > 0` (`u = u_p`). -/
def plusSet (u : Plane) : Set State :=
  {ξ | ξ ∈ crossSet A ∧ ∃ v : Plane, HasVelocity A ξ v ∧ 0 < inner ℝ v u}

/-- `P_+ = M(· | Σ_cross^+)`: the conditional measure (`ProbabilityTheory.cond`, normalized by
`M(Σ_cross^+)`; its positivity and the finiteness of `M(Σ_cross)` are proved separately, and `cond` is
the zero measure when `M(Σ_cross^+) ∈ {0, ∞}`). -/
noncomputable def plusMeasure (P : Measure Config) (u : Plane) : Measure State :=
  ProbabilityTheory.cond (crossMeasure A P) (plusSet A u)

/-- `U_M = {χ ∈ Σ_cross^+ : T(x̃_0^-, x̃_0^+) ≤ M}`, `M ∈ ℕ`. -/
def boundedSet (u : Plane) (M : ℕ) : Set State :=
  {ξ | ξ ∈ plusSet A u ∧ (passageTime ξ.ω (xMinus A ξ 0) (xPlus A ξ 0) : ℝ) ≤ M}

end Crossing

/-! ### The objects of the one-corner theorem for the two canonical slopes -/

section Corner

variable (C : Canon) (r₁ r₂ : Slope)

/-- The drift observable `f(χ) = (B_{r₂} - B_a)(x̃_0^-, x̃_{-1}^-)`, for the level function
`A = level C r₁ r₂`. -/
noncomputable def drift (a : Slope) (ξ : State) : ℝ :=
  C.B r₂ ξ.ω (xMinus (level C r₁ r₂) ξ 0) (xMinus (level C r₁ r₂) ξ (-1)) -
    C.B a ξ.ω (xMinus (level C r₁ r₂) ξ 0) (xMinus (level C r₁ r₂) ξ (-1))

/-- The ray `g_n^- = G_{r₂}(x̃_n^-(χ))` from the higher endpoint of the `n`-th crossed edge. -/
noncomputable def leftRay (ξ : State) (n : ℤ) : Ray :=
  C.G r₂ ξ.ω (xMinus (level C r₁ r₂) ξ n)

/-- The ray `g_n^+ = G_{r₁}(x̃_n^+(χ))` from the lower endpoint of the `n`-th crossed edge. -/
noncomputable def rightRay (ξ : State) (n : ℤ) : Ray :=
  C.G r₁ ξ.ω (xPlus (level C r₁ r₂) ξ n)

/-- The curve `Λ_n = (G_{r₁}(x̃_n^+))⁻¹ ∪ ẽ_n ∪ G_{r₂}(x̃_n^-)` (`Λ_{-N}` at `n = -N`), oriented from
`end(G_{r₁})` through `ẽ_n` to `end(G_{r₂})`, as a two-sided lattice path (cell form, the form of `PartE.pocketLine`):
`k ↦ g_n^-(k)` for `k ≥ 0` (`g_n^-(0) = x̃_n^-`) and `k ↦ g_n^+(-k-1)` for `k < 0` (`g_n^+(0) = x̃_n^+` at `k = -1`). -/
noncomputable def pocketLine (ξ : State) (n : ℤ) : ℤ → Vertex :=
  fun k => if 0 ≤ k then leftRay C r₁ r₂ ξ n k.toNat else rightRay C r₁ r₂ ξ n (-k - 1).toNat

/-- The lattice vertices of the right pocket `W_n`: the vertices to the right of `Λ_n`
(`Planar.IsRightOf`: a walk avoiding `Λ_n` joins the vertex to a right neighbour of the line). -/
def pocketVertices (ξ : State) (n : ℤ) : Set Vertex :=
  {z | Planar.IsRightOf (pocketLine C r₁ r₂ ξ n) z}

/-- The lattice vertices of the left domain `U_n`: the vertices to the left of `Λ_n`. -/
def outerVertices (ξ : State) (n : ℤ) : Set Vertex :=
  {z | Planar.IsLeftOf (pocketLine C r₁ r₂ ξ n) z}

/-- The lattice vertices of the closure `W̄_n` of the pocket (`x̃_0^- ∈ W̄_{-N} ∩ ℤ²`): the vertices of
`W_n` and of the curve `Λ_n`. -/
def pocketClosure (ξ : State) (n : ℤ) : Set Vertex :=
  pocketVertices C r₁ r₂ ξ n ∪ Set.range (pocketLine C r₁ r₂ ξ n)

/-- The polygonal curve `⋃_k [g_k, g_{k+1}] ⊆ ℝ²` of a ray `g` (e.g. `G_a(x̃_0^-)` as a subset of the plane). -/
noncomputable def rayCurve (g : Ray) : Set Plane :=
  ⋃ k : ℕ, segment ℝ (toPlane (g k)) (toPlane (g (k + 1)))

/-- The condition `ẽ_{-N} ∩ (ẽ_0 ∪ G_a(x̃_0^-)) = ∅`: the crossed edge at `-N` misses the crossed
edge at `0` and the curve of `G_a(x̃_0^-)`. `N_*(χ) < ∞` is a threshold with this condition at every
`N ≥ N_*(χ)` (an existential statement in the proofs that use it). -/
def CrossedEdgeClear (a : Slope) (ξ : State) (N : ℕ) : Prop :=
  Disjoint (crossedEdge (level C r₁ r₂) ξ (-(N : ℤ)))
    (crossedEdge (level C r₁ r₂) ξ 0 ∪ rayCurve (C.G a ξ.ω (xMinus (level C r₁ r₂) ξ 0)))

/-- The set `V(G_a(x̃_0^-)) ∩ (V(G_{r₂}(x̃_{-N}^-)) ∪ V(G_{r₁}(x̃_{-N}^+)))` that contains the
vertex `w_N`. -/
def meetVertices (a : Slope) (ξ : State) (N : ℕ) : Set Vertex :=
  Set.range (C.G a ξ.ω (xMinus (level C r₁ r₂) ξ 0)) ∩
    (Set.range (leftRay C r₁ r₂ ξ (-(N : ℤ))) ∪ Set.range (rightRay C r₁ r₂ ξ (-(N : ℤ))))

end Corner

/-! ### Directions (lines 151, 185, 190) -/

/-- `u = u_p = p / |p|` for a corner `p ∈ ∂B` (`IsCorner`: `μ(p) = 1` and `I_p` has more than one
point, so `p ≠ 0`). -/
def IsCornerDir (μ : PlaneNorm) (p u : Plane) : Prop :=
  IsCorner μ p ∧ u = ‖p‖⁻¹ • p

/-- `u = u_ρ`: the contact set `S_ρ` of the slope `ρ` is the singleton `{u}`. -/
def IsSmoothDir (μ : PlaneNorm) (ρ : Slope) (u : Plane) : Prop :=
  contactArc μ ρ = {u}

/-! ### Basic API -/

section API

variable (A : Config → Vertex → ℝ)

theorem mem_crossSet {ξ : State} : ξ ∈ crossSet A ↔ ξ.q = 0 ∧ IsCrossing A ξ :=
  Iff.rfl

theorem crossAt_zero (ξ : State) : crossAt A ξ 0 = ξ :=
  rfl

theorem crossAt_one (ξ : State) : crossAt A ξ 1 = crossNext A ξ :=
  rfl

theorem crossAt_neg_one (ξ : State) : crossAt A ξ (-1) = crossPrev A ξ :=
  rfl

theorem crossStep_apply (ξ : State) : crossStep A ξ = moveBack A (crossNext A ξ) :=
  rfl

theorem crossBack_apply (ξ : State) : crossBack A ξ = moveBack A (crossPrev A ξ) :=
  rfl

theorem moveBack_q (ζ : State) : (moveBack A ζ).q = 0 :=
  rfl

theorem crossStep_q (ξ : State) : (crossStep A ξ).q = 0 :=
  rfl

theorem crossBack_q (ξ : State) : (crossBack A ξ).q = 0 :=
  rfl

theorem xMinus_zero (ξ : State) : xMinus A ξ 0 = corner ξ.q ξ.i :=
  rfl

theorem xPlus_zero (ξ : State) : xPlus A ξ 0 = corner ξ.q (ξ.i + 1) :=
  rfl

theorem zPos_zero (ξ : State) : zPos A ξ 0 = 0 := by
  simp [zPos, crossAt_zero]

theorem plusSet_subset_crossSet (u : Plane) : plusSet A u ⊆ crossSet A :=
  fun _ h => h.1

theorem boundedSet_subset_plusSet (u : Plane) (M : ℕ) : boundedSet A u M ⊆ plusSet A u :=
  fun _ h => h.1

theorem boundedSet_mono (u : Plane) {M M' : ℕ} (h : M ≤ M') : boundedSet A u M ⊆ boundedSet A u M' :=
  fun _ hξ => ⟨hξ.1, hξ.2.trans (by exact_mod_cast h)⟩

variable (C : Canon) (r₁ r₂ : Slope)

theorem pocketLine_nonneg (ξ : State) (n : ℤ) {k : ℤ} (hk : 0 ≤ k) :
    pocketLine C r₁ r₂ ξ n k = leftRay C r₁ r₂ ξ n k.toNat := by
  simp [pocketLine, hk]

theorem pocketLine_neg (ξ : State) (n : ℤ) {k : ℤ} (hk : k < 0) :
    pocketLine C r₁ r₂ ξ n k = rightRay C r₁ r₂ ξ n (-k - 1).toNat := by
  simp [pocketLine, not_le.2 hk]

theorem pocketVertices_subset_pocketClosure (ξ : State) (n : ℤ) :
    pocketVertices C r₁ r₂ ξ n ⊆ pocketClosure C r₁ r₂ ξ n :=
  subset_union_left

end API

end OneCorner

end AhlbergHoffman.A2.PartF
