# The Lean statements

This file gives the exact Lean statements of the results described in the [README](../README.md),
with the definitions they use. Every theorem block below is a verbatim copy of its source file, up
to the `:=` that begins the proof; [`scripts/check-metadata.py`](../scripts/check-metadata.py)
checks this. All names are in the namespace `AhlbergHoffman`. Theorem numbers are those of the PDF
of arXiv:1609.02447v2 (2.1, 2.2, 2.4, 2.5, 2.6; 2.3 is a definition there).

The statement files are in [AhlbergHoffman/Statements/Main](../AhlbergHoffman/Statements/Main) (A1),
[AhlbergHoffman/Strict/Statements](../AhlbergHoffman/Strict/Statements) (strict convexity),
[AhlbergHoffman/Bigeo/Surface/Main](../AhlbergHoffman/Bigeo/Surface/Main) (no bigeodesics under A1),
and [AhlbergHoffman/A2/Surface/Main](../AhlbergHoffman/A2/Surface/Main) and
[AhlbergHoffman/A2/Extension/Surface](../AhlbergHoffman/A2/Extension/Surface) (A2), one theorem per
file.

**Contents.** [Reading the statements](#reading-the-statements) ·
[The assumptions](#the-assumptions) · [Under A1](#under-a1) · [Strict convexity](#strict-convexity) ·
[Under A2](#under-a2) · [How the statements were fixed](#how-the-statements-were-fixed) ·
[Mathlib-only restatements](#mathlib-only-restatements) ·
[The papers and the Lean theorems](#the-papers-and-the-lean-theorems) ·
[Sources of the Lean proofs](#sources-of-the-lean-proofs)

## Reading the statements

- **The lattice and the weights.** `grid` is the nearest-neighbour graph of $\mathbb Z^2$ (pairs
  `ℤ × ℤ`), `Edge` its edges, and a configuration is `Config = Edge → ℝ≥0`, with the product
  $\sigma$-algebra. `P : Measure Config` is the law of the weights. `walkCost ω p` is the sum of
  the weights of the edges of a walk, with multiplicity, `passageTime ω u v` is $T(u,v)$, the
  infimum over the walks from `u` to `v`, and `IsGeodesic ω p` says that the walk `p` attains it.
- **Geodesics through the origin.** $0\in\mathrm{Geo}(u,v)$ is written as "some geodesic walk from
  `u` to `v` visits `0`"; under A1 and A2 geodesics are almost surely unique
  (`ae_pos_and_existsUnique_geodesic` and its A2 form), so the two agree.
- **Rays and bigeodesics.** `rays ω x` is the set of maps `g : ℕ → ℤ × ℤ` with `g 0 = x`,
  consecutive points adjacent, and every finite segment a geodesic (`IsRay`); `IsBigeodesic ω g`
  says the same of `g : ℤ → ℤ × ℤ`. Neither requires the path to be simple; on the full event of
  positive weights every geodesic is simple. The bigeodesic theorems add `Function.Injective g`.
- **Directions.** `dir g` is the set of accumulation points of $g_k/\vert g_k\vert$ on the unit
  circle as $k\to\infty$, and `biDir g` the same as $\vert k\vert\to\infty$, for a bi-infinite path.
- **The limit shape.** `Plane` is $\mathbb R^2$ with the Euclidean norm, `toPlane z` a lattice
  point as a point of the plane, and `PlaneNorm` the norms on $\mathbb R^2$. `IsShapeNorm P μ`
  says that almost surely $\vert T(0,z)-\mu(z)\vert/\vert z\vert\to0$ as $\vert z\vert\to\infty$.
  The theorems take such a `μ` as a hypothesis; under each assumption one exists and it is unique
  (`exists_isShapeNorm`, `exists_isShapeNorm_of_atom_lt_half`, `isShapeNorm_unique`,
  `A2.exists_isShapeNorm_of_assumptionA2`), so the hypothesis names the limit shape.
- **Functionals.** A functional is `ρ : Plane →L[ℝ] ℝ`. `IsSupporting μ ρ` says that $\lbrace\rho=1\rbrace$
  is a supporting line of the unit ball of `μ` at a boundary point, `IsTangent μ ρ` that it is the
  unique supporting line there, and `contactArc μ ρ` is the set of unit vectors $x$ with
  $\mu(x)=\rho(x)$.
- **Busemann functions.** `IsBusemann ω g B` says that
  $B(x,y)=\lim_k[T(x,g_k)-T(y,g_k)]$ for all $x,y$, and `BusemannLinearTo ω g ρ` that such a `B`
  exists and $\vert B(0,y)-\rho(y)\vert/\vert y\vert\to0$ as $\vert y\vert\to\infty$.
  `realized μ ω` (A1) is the set of supporting functionals to which some ray from the origin is
  linear.
- **A2 objects.** `IsCoalescingFamily P G`: `G` is a measurable map from configurations to a ray
  `G ω x` from each vertex `x`, almost surely translation covariant, with all its rays coalescing.
  `IsCanonicalFamily P G r` adds that almost surely `G ω 0` is Busemann-linear to `r`, and
  `slopeSet P` is the set of such `r`. `SlopeCCW r₁ r₂ r₃` and `EndsCCW g₁ g₂ g₃` are the strict
  counterclockwise cyclic orders of functionals (by their normals) and of the ends of rays (by
  their last visits to the boxes $[-n,n]^2$), and `IsGap D a b` says that `a` and `b` are
  consecutive points of $D$ in that order. `timeConstant P z` is
  $\inf_{n\ge1}\mathbb E[T(0,nz)]/n$.
- **Almost-sure statements.** `∀ᵐ ω ∂P, …` asserts a property outside a null set. Where a source
  names a translation-invariant Borel event, the Lean statement asserts the property almost surely.

## The assumptions

**A1** ([AssumptionA1.lean](../AhlbergHoffman/Statements/AssumptionA1.lean)): the weights are
independent with a common law `F` on $[0,\infty)$ without atoms, and the minimum of the weights of
the four edges at the origin has a finite second moment. `IsIIDWeights P F`
([IsIIDWeights.lean](../AhlbergHoffman/Statements/IsIIDWeights.lean)) says that the coordinates
`ω e` are independent under `P`, each with law `F`.

```lean
def AssumptionA1 (P : Measure Config) : Prop :=
  ∃ F : Measure ℝ≥0, IsProbabilityMeasure F ∧ IsIIDWeights P F ∧ (∀ x : ℝ≥0, F {x} = 0) ∧
    ∫⁻ ω, ((min (min (ω (hEdge 0)) (ω (vEdge 0))) (min (ω (hEdge (-1, 0))) (ω (vEdge (0, -1))))
      : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P < ∞
```

```lean
def IsIIDWeights (P : Measure Config) (F : Measure ℝ≥0) : Prop :=
  iIndepFun (fun (e : Edge) (ω : Config) => ω e) P ∧ ∀ e : Edge, HasLaw (fun ω : Config => ω e) F P
```

**A2** ([AssumptionA2.lean](../AhlbergHoffman/A2/Statements/AssumptionA2.lean)): one field per clause
of the assumption displayed by Ahlberg and Hoffman, with ergodicity for the full group of
translations of $\mathbb Z^2$. The references `AH-tex NNN` in the docstrings are line numbers of the
TeX source of arXiv:1609.02447v2.

```lean
structure AssumptionA2 (P : Measure Config) : Prop where
  /-- Translation invariance and ergodicity for the full group `ℤ²` (AH-tex 375, 382). -/
  ergodic : IsTranslationErgodic P
  /-- (i) `P` has all the symmetries of `ℤ²` (AH-tex 384). -/
  symmetric : IsLatticeSymmetric P
  /-- (ii) `E[ω_e^{2+ε}] < ∞` for some `ε > 0` (AH-tex 385). -/
  moment : HasMomentTwoPlus P
  /-- (iii) the asymptotic shape is bounded (AH-tex 386). -/
  shapeBounded : IsShapeBounded P
  /-- (iv) distinct paths do not tie (AH-tex 387–390). -/
  noTies : HasNoTies P
  /-- (v) upward finite energy (AH-tex 391–394). -/
  upwardFiniteEnergy : HasUpwardFiniteEnergy P
  /-- (vi) geodesics in `[-n, n]²` have at most `L n` edges, with probability `1 - o(1)`
  (AH-tex 395–398). -/
  linearGeodesicLength : HasLinearGeodesicLength P
  /-- (vii) uniform downward finite energy and heavy edges along geodesics (AH-tex 399–411). -/
  downwardFiniteEnergy : HasDownwardFiniteEnergy P
```

| Field | Definition | Meaning |
|---|---|---|
| `ergodic` | [`IsTranslationErgodic`](../AhlbergHoffman/A2/Statements/TranslationErgodic.lean) | `P` is invariant under every lattice shift, and every measurable set invariant under all of them has probability 0 or 1 |
| `symmetric` | [`IsLatticeSymmetric`](../AhlbergHoffman/A2/Statements/LatticeSymmetric.lean) | (i) `P` is invariant under the quarter turn and the reflection of $\mathbb Z^2$ |
| `moment` | [`HasMomentTwoPlus`](../AhlbergHoffman/A2/Statements/MomentTwoPlus.lean) | (ii) for some $\varepsilon\gt0$, every weight has a finite moment of order $2+\varepsilon$ |
| `shapeBounded` | [`IsShapeBounded`](../AhlbergHoffman/A2/Statements/ShapeBounded.lean) | (iii) `timeConstant P z` is at least $c\vert z\vert$ for some $c\gt0$: the limit shape is bounded |
| `noTies` | [`HasNoTies`](../AhlbergHoffman/A2/Statements/NoTies.lean) | (iv) two simple paths with different edge sets have the same cost with probability 0 |
| `upwardFiniteEnergy` | [`HasUpwardFiniteEnergy`](../AhlbergHoffman/A2/Statements/UpwardFiniteEnergy.lean) | (v) if $P(\omega_e\gt t)\gt0$ with $t\gt0$, then almost surely $P(\omega_e\gt t\mid\omega_f,f\ne e)\gt0$ |
| `linearGeodesicLength` | [`HasLinearGeodesicLength`](../AhlbergHoffman/A2/Statements/GeodesicLength.lean) | (vi) for some $L$, with probability $1-o(1)$, every geodesic simple path between two points of $[-n,n]^2$ has at most $Ln$ edges |
| `downwardFiniteEnergy` | [`HasDownwardFiniteEnergy`](../AhlbergHoffman/A2/Statements/DownwardFiniteEnergy.lean) | (vii) for some $t,\delta,\gamma\gt0$: almost surely $P(\omega_e\lt t-\delta\mid\omega_f,f\ne e)\gt\delta$, and with probability $1-o(1)$ every geodesic simple path from the boundary of $[-n,n]^2$ to that of $[-2n,2n]^2$ has more than $\gamma$ times its length edges of weight greater than $t$ |

Clause (iv) is assumed only for simple paths, while the printed clause is for all finite paths: the
Lean hypothesis is weaker, so the A2 theorems are formally stronger. The conditional probabilities
are Mathlib's `condExp` with respect to `otherEdges e`, the $\sigma$-algebra of the weights of the
other edges. Not every A1 law satisfies A2 (A2 asks, for instance, for a moment of order
$2+\varepsilon$).

**The hypotheses of strict convexity** are stated directly: `IsIIDWeights P F`, a finite $p$-th
moment of `F` for some `1 < p`, and `F {weightEssInf F} < 1 / 2`, where
[`weightEssInf F`](../AhlbergHoffman/Strict/Statements/WeightEssInf.lean) is
$\sup\lbrace a: F[0,a)=0\rbrace$; the case without atoms replaces the last hypothesis by
`NullSingletonClass F`.

## Under A1

### The five theorems of Ahlberg and Hoffman

**Theorem 2.1 (midpoint problem).** If $\vert u_k\vert,\vert v_k\vert\to\infty$, the probability
that a geodesic from $u_k$ to $v_k$ passes through the origin tends to $0$.
`midpoint_problem`, in [MidpointProblem.lean](../AhlbergHoffman/Statements/Main/MidpointProblem.lean):

```lean
theorem midpoint_problem (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (u v : ℕ → ℤ × ℤ) (hu : Tendsto u atTop cofinite) (hv : Tendsto v atTop cofinite) :
    Tendsto (fun k => P {ω | ∃ p : grid.Walk (u k) (v k), IsGeodesic ω p ∧ (0 : ℤ × ℤ) ∈ p.support})
      atTop (𝓝 0)
```

**Theorem 2.2 (directions).** For every unit vector $u$, almost surely there are no two disjoint
rays with direction $u$ and no bigeodesic with direction $u$. Ahlberg and Hoffman assume that the
limit shape is differentiable in the direction $u$; under A1 it is differentiable everywhere, and
the theorem holds for every $u$. `no_disjoint_rays_no_bigeodesic`, in
[NoDisjointRaysNoBigeodesic.lean](../AhlbergHoffman/Statements/Main/NoDisjointRaysNoBigeodesic.lean):

```lean
theorem no_disjoint_rays_no_bigeodesic (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA1 P) (u : Plane) (hu : ‖u‖ = 1) :
    ∀ᵐ ω ∂P,
      (¬ ∃ (x y : ℤ × ℤ) (g h : ℕ → ℤ × ℤ), g ∈ rays ω x ∧ h ∈ rays ω y ∧
          Disjoint (range g) (range h) ∧ u ∈ dir g ∧ u ∈ dir h) ∧
      (¬ ∃ g : ℤ → ℤ × ℤ, IsBigeodesic ω g ∧ u ∈ biDir g)
```

**Theorem 2.4 (cardinality).** Almost surely every vertex has continuum many rays. Ahlberg and
Hoffman state that the number of rays from the origin is almost surely constant. `card_rays`, in
[CardRays.lean](../AhlbergHoffman/Statements/Main/CardRays.lean):

```lean
theorem card_rays (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Cardinal.mk (rays ω x) = Cardinal.continuum
```

**Theorem 2.5 (all rays linear).** Almost surely every ray from the origin has a Busemann function
asymptotically linear to a supporting functional $\rho$ of the limit shape, and the directions of
the ray lie in the contact arc of $\rho$. `all_rays_linear`, in
[AllRaysLinear.lean](../AhlbergHoffman/Statements/Main/AllRaysLinear.lean):

```lean
theorem all_rays_linear (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ g ∈ rays ω 0, ∃ ρ, IsSupporting μ ρ ∧ BusemannLinearTo ω g ρ ∧
      dir g ⊆ contactArc μ ρ
```

**Theorem 2.6 (supporting functionals).** Almost surely every supporting functional is realized
by a ray from the origin, and for each supporting functional, almost surely at most one ray from
the origin is linear to it. `realized_eq` and `unique_at_support`, in
[RealizedEq.lean](../AhlbergHoffman/Statements/Main/RealizedEq.lean) and
[UniqueAtSupport.lean](../AhlbergHoffman/Statements/Main/UniqueAtSupport.lean):

```lean
theorem realized_eq (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, realized μ ω = {ρ | IsSupporting μ ρ}
```

```lean
theorem unique_at_support (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (ρ : Plane →L[ℝ] ℝ) (hρ : IsSupporting μ ρ) :
    ∀ᵐ ω ∂P, ∀ g ∈ rays ω 0, ∀ h ∈ rays ω 0,
      BusemannLinearTo ω g ρ → BusemannLinearTo ω h ρ → g = h
```

#### Theorems 2.2, 2.4 and 2.6 in the wording of Ahlberg and Hoffman, the shape theorem, and unique geodesics

`ah_2_2`, `ah_2_4` and `ah_2_6` state Theorems 2.2, 2.4 and 2.6 as printed: 2.2 with the
differentiability hypothesis and in "probability zero" form, 2.4 as a deterministic cardinal at the
origin, and 2.6 with a deterministic closed set $\mathcal C$ of supporting functionals containing
the tangent ones. They follow from the sharper forms above.

```lean
theorem ah_2_2 (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (u : Plane) (hu : ‖u‖ = 1)
    (hdiff : DifferentiableAt ℝ μ.1 u) :
    P {ω | ∃ (x y : ℤ × ℤ) (g h : ℕ → ℤ × ℤ), g ∈ rays ω x ∧ h ∈ rays ω y ∧
          Disjoint (range g) (range h) ∧ u ∈ dir g ∧ u ∈ dir h} = 0 ∧
    P {ω | ∃ g : ℤ → ℤ × ℤ, IsBigeodesic ω g ∧ u ∈ biDir g} = 0
```

```lean
theorem ah_2_4 (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P) :
    ∃ κ : Cardinal, ∀ᵐ ω ∂P, Cardinal.mk (rays ω 0) = κ
```

```lean
theorem ah_2_6 (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∃ C : Set (Plane →L[ℝ] ℝ), C ⊆ {ρ | IsSupporting μ ρ} ∧ IsClosed C ∧
      {ρ | IsTangent μ ρ} ⊆ C ∧ (∀ᵐ ω ∂P, realized μ ω = C) ∧
      ∀ ρ ∈ C, P {ω | ∃ g ∈ rays ω 0, ∃ h ∈ rays ω 0, g ≠ h ∧
        BusemannLinearTo ω g ρ ∧ BusemannLinearTo ω h ρ} = 0
```

The shape theorem under A1: a norm $\mu$ with $T(0,z)=\mu(z)+o(\vert z\vert)$ almost surely exists
and is unique (`exists_isShapeNorm`, `isShapeNorm_unique`). Under A1, almost surely every weight is
positive and every two vertices are joined by a unique geodesic
(`ae_pos_and_existsUnique_geodesic`).

```lean
theorem exists_isShapeNorm (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P) :
    ∃ μ : PlaneNorm, IsShapeNorm P μ
```

```lean
theorem isShapeNorm_unique (P : Measure Config) [IsProbabilityMeasure P] {μ ν : PlaneNorm}
    (hμ : IsShapeNorm P μ) (hν : IsShapeNorm P ν) : μ = ν
```

```lean
theorem ae_pos_and_existsUnique_geodesic (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA1 P) :
    ∀ᵐ ω ∂P, (∀ e, 0 < ω e) ∧ ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p
```


### Differentiability of the limit shape

The norm of the limit shape is differentiable at every nonzero vector. (For a norm this is
equivalent to a unique supporting line at every boundary point of the limit shape; the Lean states
the differentiability.) A1 includes that the law of the weights has no atoms: this is the theorem
for laws without atoms. `differentiableAt_shapeNorm`, in
[DifferentiableAtShapeNorm.lean](../AhlbergHoffman/Statements/Main/DifferentiableAtShapeNorm.lean):

```lean
theorem differentiableAt_shapeNorm (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA1 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (x : Plane) (hx : x ≠ 0) :
    DifferentiableAt ℝ μ.1 x
```

Laws with atoms: let the weights be independent with law $F$ on $[0,\infty)$, with
$F(\lbrace a_0\rbrace)\lt1/2$ at the essential infimum $a_0$ of $F$ (atoms elsewhere are allowed) and a
finite second moment of the minimum of the four weights at the origin. Then a norm `μ` with
`IsShapeNorm P μ` exists (the shape theorem for these laws; by `isShapeNorm_unique` it is unique).
`exists_isShapeNorm_of_atom_lt_half`, in
[ExistsIsShapeNormOfAtomLtHalf.lean](../AhlbergHoffman/Statements/Main/ExistsIsShapeNormOfAtomLtHalf.lean):

```lean
theorem exists_isShapeNorm_of_atom_lt_half (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hAtom : F {Strict.weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hMoment : ∫⁻ ω, ((min (min (ω (hEdge 0)) (ω (vEdge 0)))
      (min (ω (hEdge (-1, 0))) (ω (vEdge (0, -1)))) : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P < ∞) :
    ∃ μ : PlaneNorm, IsShapeNorm P μ
```

This norm is differentiable at every nonzero vector, and its unit sphere is a regular $C^1$ curve:
the range of a $C^1$, $2\pi$-periodic map with nowhere vanishing derivative, injective on one
period. The two theorems below state this for every norm `μ` with `IsShapeNorm P μ`, which the
theorem above provides. `differentiableAt_shapeNorm_of_atom_lt_half`, in
[DifferentiableAtShapeNormOfAtomLtHalf.lean](../AhlbergHoffman/Statements/Main/DifferentiableAtShapeNormOfAtomLtHalf.lean),
and `shapeNorm_sphere_regularC1Curve_of_atom_lt_half`, in
[ShapeNormSphereC1OfAtomLtHalf.lean](../AhlbergHoffman/Statements/Main/ShapeNormSphereC1OfAtomLtHalf.lean):

```lean
theorem differentiableAt_shapeNorm_of_atom_lt_half (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hAtom : F {Strict.weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hMoment : ∫⁻ ω, ((min (min (ω (hEdge 0)) (ω (vEdge 0)))
      (min (ω (hEdge (-1, 0))) (ω (vEdge (0, -1)))) : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P < ∞)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (x : Plane) (hx : x ≠ 0) :
    DifferentiableAt ℝ μ.1 x
```

```lean
theorem shapeNorm_sphere_regularC1Curve_of_atom_lt_half (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hAtom : F {Strict.weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hMoment : ∫⁻ ω, ((min (min (ω (hEdge 0)) (ω (vEdge 0)))
      (min (ω (hEdge (-1, 0))) (ω (vEdge (0, -1)))) : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P < ∞)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∃ γ : ℝ → Plane, ContDiff ℝ 1 γ ∧ Function.Periodic γ (2 * Real.pi) ∧
      (∀ t, deriv γ t ≠ 0) ∧ Set.InjOn γ (Set.Ico 0 (2 * Real.pi)) ∧
      Set.range γ = {x : Plane | μ.1 x = 1}
```

### No bigeodesics

Almost surely there is no bigeodesic: the event that a self-avoiding bigeodesic exists is
measurable, for the product $\sigma$-algebra, and has probability $0$. `Bigeo.no_bigeodesic`, in
[NoBigeodesic.lean](../AhlbergHoffman/Bigeo/Surface/Main/NoBigeodesic.lean):

```lean
theorem no_bigeodesic (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P) :
    MeasurableSet {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g} ∧
      P {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g} = 0
```

## Strict convexity

Let the weights be independent with law $F$ on $[0,\infty)$, with $\int t^p\,dF\lt\infty$ for some
$p\gt1$ and $F(\lbrace a_0\rbrace)\lt1/2$, where $a_0$ is the essential infimum of $F$. Then a norm
of the limit shape exists, and its unit ball is strictly convex. Atoms elsewhere and zero weights
are allowed. `Strict.strictConvex_shapeNorm`, in
[StrictConvexShapeNorm.lean](../AhlbergHoffman/Strict/Statements/Main/StrictConvexShapeNorm.lean),
and its case of laws without atoms, `Strict.strictConvex_shapeNorm_of_noAtoms`, in
[StrictConvexShapeNormOfNoAtoms.lean](../AhlbergHoffman/Strict/Statements/Main/StrictConvexShapeNormOfNoAtoms.lean):

```lean
theorem strictConvex_shapeNorm
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    StrictConvex ℝ {x : Plane | μ.1 x ≤ 1}
```

```lean
theorem strictConvex_shapeNorm_of_noAtoms
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hNoAtoms : NullSingletonClass F)
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    StrictConvex ℝ {x : Plane | μ.1 x ≤ 1}
```

#### The existence of the shape norm, and the other fixed theorems of the proof

```lean
theorem exists_isShapeNorm
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞)) :
    ∃ μ : PlaneNorm, IsShapeNorm P μ
```

Further theorems on strict convexity have statements fixed in advance
([`frozen-anchors-strict.json`](../frozen-anchors-strict.json)): the contraction property of the road
infimum on a flat face (`Strict.contraction_property`), its lower and upper bounds
(`Strict.le_roadInfimum`, `Strict.roadInfimum_nonneg_le`), the reduction of strict convexity to the
contraction (`Strict.strictConvex_of_contraction`), A1 for atomless laws with such a moment
(`Strict.assumptionA1_of_noAtoms_moment`), and the percolation inputs: Harris's bound
$p_c\ge1/2$ for bond percolation on $\mathbb Z^2$ (`Strict.half_le_bondCriticalProb`), the
exponential decay of the cluster radius below $p_c$ (`Strict.measure_clusterRadius_ge_le`), and
three bounds on long paths with few closed edges, few heavy edges or a small cost
(`Strict.measure_longPaths_fewClosed_le`, `Strict.measure_longPaths_fewHigh_le`,
`Strict.measure_longPaths_cheap_le`). Their statements are in
[AhlbergHoffman/Strict/Statements](../AhlbergHoffman/Strict/Statements).

## Under A2

### The five theorems of Ahlberg and Hoffman

$D$ is `slopeSet P`, the set of slopes $r$ of the canonical families: measurable,
translation-covariant families of coalescing rays, one from each vertex, whose Busemann function
is asymptotically linear to $r$ (`IsCanonicalFamily`).

**Theorem 2.1 (midpoint decay).** The probability that a geodesic from $u$ to $v$ passes through the
origin tends to $0$ as $\min(\Vert u\Vert_\infty,\Vert v\Vert_\infty)\to\infty$, along sequences and
uniformly over the pairs with $\min(\Vert u\Vert_\infty,\Vert v\Vert_\infty)\ge R$ as $R\to\infty$.
`A2.midpoint_decay`, in [MidpointDecay.lean](../AhlbergHoffman/A2/Surface/Main/MidpointDecay.lean):

```lean
theorem midpoint_decay (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    (∀ u v : ℕ → ℤ × ℤ,
      Tendsto (fun k => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|)) atTop atTop →
      Tendsto (fun k => P {ω | ∃ p : grid.Walk (u k) (v k), IsGeodesic ω p ∧
        (0 : ℤ × ℤ) ∈ p.support}) atTop (𝓝 0)) ∧
    Tendsto (fun R : ℕ => ⨆ (u : ℤ × ℤ) (v : ℤ × ℤ)
        (_ : (R : ℤ) ≤ min (max |u.1| |u.2|) (max |v.1| |v.2|)),
        P {ω | ∃ p : grid.Walk u v, IsGeodesic ω p ∧ (0 : ℤ × ℤ) ∈ p.support}) atTop (𝓝 0)
```

**Theorem 2.2 (directions).** For a unit vector $u$ at which the limit shape has a unique
supporting functional $r_u$: $r_u\in D$, almost surely every ray with direction $u$ coalesces with
the canonical family of $r_u$, and there are no two disjoint rays and no bigeodesic with direction
$u$. `A2.fixed_direction_coalescence`, in
[FixedDirection.lean](../AhlbergHoffman/A2/Surface/Main/FixedDirection.lean):

```lean
theorem fixed_direction_coalescence (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (u : Plane) (hu : ‖u‖ = 1)
    (ru : Plane →L[ℝ] ℝ)
    (hru : {r : Plane →L[ℝ] ℝ | IsSupporting μ r ∧ r ((μ.1 u)⁻¹ • u) = 1} = {ru}) :
    ru ∈ slopeSet P ∧
      (∀ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ, IsCanonicalFamily P G ru →
        ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, u ∈ dir g → Coalesce g (G ω x)) ∧
      ∀ᵐ ω ∂P, (¬ ∃ (x y : ℤ × ℤ) (g h : ℕ → ℤ × ℤ), g ∈ rays ω x ∧ h ∈ rays ω y ∧
          Disjoint (range g) (range h) ∧ u ∈ dir g ∧ u ∈ dir h) ∧
        ¬ ∃ g : ℤ → ℤ × ℤ, IsBigeodesic ω g ∧ u ∈ biDir g
```

**Theorem 2.4 (cardinality).** Every vertex has the same deterministic number $\kappa$ of rays,
$\kappa\in\lbrace4m:m\ge1\rbrace\cup\lbrace\aleph_0,2^{\aleph_0}\rbrace$; $\kappa=2^{\aleph_0}$ if
$D$ is uncountable, and $\kappa=\vert D\vert$ if $D$ is countable and the end intervals of the
gaps of $D$ are empty, which they almost surely are. `A2.exists_card_rays_eq` and
`A2.gap_end_intervals_empty`, in
[CardRaysConstant.lean](../AhlbergHoffman/A2/Extension/Surface/CardRaysConstant.lean) and
[GapEndIntervalsEmpty.lean](../AhlbergHoffman/A2/Extension/Surface/GapEndIntervalsEmpty.lean):

```lean
theorem exists_card_rays_eq (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    ∃ κ : Cardinal,
      ((∃ m : ℕ, 1 ≤ m ∧ κ = ((4 * m : ℕ) : Cardinal)) ∨ κ = Cardinal.aleph0 ∨
          κ = Cardinal.continuum) ∧
        (∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Cardinal.mk (rays ω x) = κ) ∧
        (¬ (slopeSet P).Countable → κ = Cardinal.continuum) ∧
        ((slopeSet P).Countable →
          ∀ G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ,
            (∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
              IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b) →
            ((∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
                ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (G a ω x) g (G b ω x)) →
              κ = Cardinal.mk (slopeSet P)) ∧
            (¬ (∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
                ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (G a ω x) g (G b ω x)) →
              κ = Cardinal.aleph0 ∨ κ = Cardinal.continuum))
```

```lean
theorem gap_end_intervals_empty (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b) :
    ∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (G a ω x) g (G b ω x)
```

**Theorem 2.5 (all rays linear).** On one event, every ray from every vertex is Busemann-linear to
a unique slope $\rho\in D$, a supporting functional whose contact arc contains the directions of
the ray, uniformly over all roots and rays. `A2.all_rays_busemann_linear`, in
[AllRaysBusemannLinear.lean](../AhlbergHoffman/A2/Extension/Surface/AllRaysBusemannLinear.lean):

```lean
theorem all_rays_busemann_linear (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P,
      (∀ y : ℤ × ℤ, ∀ g ∈ rays ω y, ∃! ρ : Plane →L[ℝ] ℝ, ρ ∈ slopeSet P ∧ IsSupporting μ ρ ∧
        BusemannLinearTo ω g ρ ∧ dir g ⊆ contactArc μ ρ) ∧
      ∀ x : ℤ × ℤ, ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, ∀ y : ℤ × ℤ, ∀ g ∈ rays ω y,
        ∃ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g B ∧ ∀ ρ : Plane →L[ℝ] ℝ,
          BusemannLinearTo ω g ρ → ∀ z : ℤ × ℤ, N ≤ ‖toPlane z‖ →
            |B x (x + z) - ρ (toPlane z)| ≤ ε * ‖toPlane z‖
```

**Theorem 2.6 (realized slopes).** Almost surely the realized slopes at every vertex are exactly
$D$, and no ray in an end interval of a gap of $D$ is Busemann-linear. `A2.realized_slopes_eq_slopeSet`,
in [RealizedSlopesEqSlopeSet.lean](../AhlbergHoffman/A2/Extension/Surface/RealizedSlopesEqSlopeSet.lean):

```lean
theorem realized_slopes_eq_slopeSet (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    (∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, {r | ∃ g ∈ rays ω x, BusemannLinearTo ω g r} = slopeSet P) ∧
      ∀ G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ,
        (∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
          IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b) →
        ∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
          ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (G a ω x) g (G b ω x) →
            ∀ r : Plane →L[ℝ] ℝ, ¬ BusemannLinearTo ω g r
```

$D$ is a compact set of supporting functionals, symmetric under the quarter turn and the reflection
(`A2.slopeSet_subset_isCompact_symmetric`); it contains every tangent functional and the extreme
supporting functionals at every boundary point (`A2.slopeSet_supports_and_gaps`); and for each
slope in $D$ the canonical ray is almost surely the only ray linear to it, at every vertex
(`A2.realized_slopes`, last clause).

#### The structure of D, the realized slopes, and the corollaries of midpoint decay

```lean
theorem slopeSet_subset_isCompact_symmetric (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    slopeSet P ⊆ {r | IsSupporting μ r} ∧ IsCompact (slopeSet P) ∧
      ∀ r ∈ slopeSet P, (∃ r' ∈ slopeSet P, ∀ x : Plane, r' x = r (planeRot x)) ∧
        ∃ r' ∈ slopeSet P, ∀ x : Plane, r' x = r (planeRefl x)
```

```lean
theorem slopeSet_supports_and_gaps (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    (∀ ρ : Plane →L[ℝ] ℝ, IsTangent μ ρ → ρ ∈ slopeSet P) ∧
    (∀ p : Plane, μ.1 p = 1 →
      {s : Plane →L[ℝ] ℝ | IsSupporting μ s ∧ s p = 1}.extremePoints ℝ ⊆ slopeSet P) ∧
    ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b → ∃ p : Plane, μ.1 p = 1 ∧
      {s : Plane →L[ℝ] ℝ | IsSupporting μ s ∧ s p = 1}.Nontrivial ∧
      ∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW a r b →
        r ∈ {s : Plane →L[ℝ] ℝ | IsSupporting μ s ∧ s p = 1} \
          {s : Plane →L[ℝ] ℝ | IsSupporting μ s ∧ s p = 1}.extremePoints ℝ
```

```lean
theorem realized_slopes (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∃ C : Set (Plane →L[ℝ] ℝ), slopeSet P ⊆ C ∧ C ⊆ {r | IsSupporting μ r} ∧ IsCompact C ∧
      (∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, {r | ∃ g ∈ rays ω x, BusemannLinearTo ω g r} = C) ∧
      (∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
        (∀ G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ,
          IsCanonicalFamily P (G a) a → IsCanonicalFamily P (G b) b →
          ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (G a ω x) g (G b ω x) →
            ∀ r : Plane →L[ℝ] ℝ, ¬ BusemannLinearTo ω g r) ∨
        ∃ rJ : Plane →L[ℝ] ℝ, IsSupporting μ rJ ∧ SlopeCCW a rJ b ∧
          ∀ G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ,
            IsCanonicalFamily P (G a) a → IsCanonicalFamily P (G b) b →
            ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (G a ω x) g (G b ω x) →
              BusemannLinearTo ω g rJ) ∧
      (∀ r ∈ C, r ∉ slopeSet P → ∃ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b ∧
        SlopeCCW a r b ∧ (∀ r' ∈ C, SlopeCCW a r' b → r' = r) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ r' ∈ C, ‖r' - r‖ < ε → r' = r) ∧
      ∀ (r : Plane →L[ℝ] ℝ) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ), IsCanonicalFamily P G r →
        ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, BusemannLinearTo ω (G ω x) r ∧
          ∀ g ∈ rays ω x, BusemannLinearTo ω g r → g = G ω x
```

The other A2 theorems whose statements were fixed in advance: the bijection between coalescing families and slopes
(`A2.coalescingFamily_slope_bijection`), the cyclic order of canonical families
(`A2.canonicalFamily_cyclic_order`), monotone limits of slopes and families
(`A2.canonicalFamily_monotone_limit`), the structure of the end intervals of a gap
(`A2.gap_direction_profile`), uniqueness at countably many fixed slopes
(`A2.fixed_slope_uniqueness`), and the two cases of the ray count
(`A2.card_rays_of_not_countable`, `A2.card_rays_of_countable`). Midpoint decay has four
corollaries: the number of points of a geodesic from $0$ to $v$ on the segment $[0,v]$, or on the
line through $0$ and $v$ within a window $[-M\vert v\vert,M\vert v\vert]^2$, is $o(\vert v\vert)$
in expectation; so is the number on the whole line when the weights are bounded below; and that
number is $o(\vert v\vert)$ in probability.

```lean
theorem geodesic_chord_intersection (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    Tendsto (fun v : ℤ × ℤ => (∫⁻ ω, (({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧
        z ∈ p.support) ∧ toPlane z ∈ segment ℝ 0 (toPlane v)}.encard : ℕ∞) : ℝ≥0∞) ∂P) /
        ENNReal.ofReal ‖toPlane v‖) cofinite (𝓝 0)
```

```lean
theorem geodesic_line_window_intersection (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (M : ℝ) :
    Tendsto (fun v : ℤ × ℤ => (∫⁻ ω, (({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧
        z ∈ p.support) ∧ (∃ t : ℝ, toPlane z = t • toPlane v) ∧
        |(z.1 : ℝ)| ≤ M * ‖toPlane v‖ ∧ |(z.2 : ℝ)| ≤ M * ‖toPlane v‖}.encard : ℕ∞) : ℝ≥0∞) ∂P) /
        ENNReal.ofReal ‖toPlane v‖) cofinite (𝓝 0)
```

```lean
theorem geodesic_line_intersection_of_lowerBound (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (a₀ : ℝ) (ha₀ : 0 < a₀) (hlow : ∀ e : Edge, P {ω | a₀ ≤ (ω e : ℝ)} = 1) :
    Tendsto (fun v : ℤ × ℤ => (∫⁻ ω, (({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧
        z ∈ p.support) ∧ ∃ t : ℝ, toPlane z = t • toPlane v}.encard : ℕ∞) : ℝ≥0∞) ∂P) /
        ENNReal.ofReal ‖toPlane v‖) cofinite (𝓝 0)
```

```lean
theorem geodesic_line_intersection_tendsto_probability (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun v : ℤ × ℤ => P {ω | ENNReal.ofReal (ε * ‖toPlane v‖) <
        (({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧ z ∈ p.support) ∧
          ∃ t : ℝ, toPlane z = t • toPlane v}.encard : ℕ∞) : ℝ≥0∞)}) cofinite (𝓝 0)
```


### No bigeodesics

Almost surely there is no bigeodesic: the same event as under A1 is measurable and has probability
$0$. `A2.no_bigeodesic_a2`, in
[NoBigeodesicA2.lean](../AhlbergHoffman/A2/Extension/Surface/NoBigeodesicA2.lean):

```lean
theorem no_bigeodesic_a2 (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    MeasurableSet {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g} ∧
      P {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g} = 0
```

## How the statements were fixed

The statements of 50 theorems were written before their proofs: 15 under A1, 13 on strict
convexity and the percolation estimates it uses, the absence of bigeodesics under A1, and 21 under
A2. Each was audited against the paper of Ahlberg and Hoffman and against the manuscript it
formalizes by AI agents that did not write it, and approved by Scott Armstrong. The first 13 A1
statements and the 13 strict-convexity statements were approved by him before their proofs were
written (12 and 13 November 2026), and so were the two further A1 statements on laws with an atom of
mass less than $1/2$ at the essential infimum, `differentiableAt_shapeNorm_of_atom_lt_half` and
`shapeNorm_sphere_regularC1Curve_of_atom_lt_half` (27 November 2026). For the A1 bigeodesic
statement and 20 of the A2 statements,
work began under a temporary approval by the AI agent coordinating the work, given after an
independent AI audit, which Scott Armstrong later confirmed; he approved the statement of
`A2.no_bigeodesic_a2` on 21 November 2026, after its proof was complete. The hash files record
each approval. One further A2 statement, `A2.retained_busemann_linear` (the retained-ray part of
Theorem 11.1 of the coalescing-geodesics paper), was retired on 28 November 2026; it is proved in release v1.0. The three frozen definitions only it used, `A2.IsRetained`, `A2.IsLabel` and `A2.IsLabelSkeleton`, were
retired with it; they are available in release v1.0. The statement of one further A1 theorem,
`exists_isShapeNorm_of_atom_lt_half` (the shape theorem for laws with an atom of mass less than
$1/2$ at the essential infimum), was fixed after its proof was written.

The statements are *frozen*: the files
[`frozen-anchors.json`](../frozen-anchors.json) (A1),
[`frozen-anchors-strict.json`](../frozen-anchors-strict.json) (strict convexity),
[`frozen-anchors-bigeo.json`](../frozen-anchors-bigeo.json) (no bigeodesics under A1) and
[`frozen-anchors-a2.json`](../frozen-anchors-a2.json) (A2) record the SHA-256 of every byte of each
statement file outside the proof, of every definition the statement uses and of the files these
depend on, and, for the strict-convexity, bigeodesic and A2 statements and the three A1 statements for
laws with an atom, of the manuscript or paper in [`sources/`](../sources) that the statement
formalizes, with the lines it formalizes. Each of the
51 theorems is *sealed*: the proof in its statement file is one line, which applies a theorem
proved elsewhere in the library, and an AI agent checked each such proof before it was accepted.
[`scripts/check_frozen_anchors.py`](../scripts/check_frozen_anchors.py) checks the hashes and the
one-line proofs without a build:

```sh
python3 scripts/check_frozen_anchors.py --root . --manifest frozen-anchors.json   # checks all four files
```

The pinned sources are in [`sources/`](../sources); [`sources/SOURCES.md`](../sources/SOURCES.md)
lists them with their SHA-256 hashes and the labels (such as AH-tex for the TeX source of Ahlberg and
Hoffman) by which the docstrings of the statement files cite them. The hash files record, for each
statement, the hash and the lines of its source.

## Mathlib-only restatements

So that the main theorems can be checked without reading the library, each is restated using only
Mathlib in a file `AhlbergHoffmanAudit/<Name>/Challenge.lean`, which defines every notion the
theorem uses and leaves its proof as an intentional `sorry`. The Solution,
`AhlbergHoffmanAudit/<Name>/Solution.lean`, states the same theorems over the same definitions
(copied in `SolutionDefs.lean`) and proves each of them from the library. Lean's
[comparator](https://github.com/leanprover/comparator), configured by
`AhlbergHoffmanAudit/<Name>/comparator.json`, checks that the two files state the same theorems,
that the Solution uses only the standard axioms, and replays the Solution through Lean's kernel and
the independent kernel checkers NanoDa and con-ron bundled with the toolchain.

| Challenge | Theorems | Restates |
|---|---|---|
| [Midpoint](../AhlbergHoffmanAudit/Midpoint) (165 lines) | `midpoint_problem`, and 5 supporting theorems | A1, Theorem 2.1 |
| [Directions](../AhlbergHoffmanAudit/Directions) (221 lines) | `ah_2_2`, `no_disjoint_rays_no_bigeodesic`, and 5 supporting theorems | A1, Theorem 2.2 (both forms) |
| [Cardinality](../AhlbergHoffmanAudit/Cardinality) (187 lines) | `ah_2_4`, `card_rays`, and 5 supporting theorems | A1, Theorem 2.4 (both forms) |
| [AllGeodesics](../AhlbergHoffmanAudit/AllGeodesics) (218 lines) | `all_rays_linear`, and 5 supporting theorems | A1, Theorem 2.5 |
| [Realized](../AhlbergHoffmanAudit/Realized) (242 lines) | `ah_2_6`, `realized_eq`, `unique_at_support`, and 5 supporting theorems | A1, Theorem 2.6 (both forms) |
| [Differentiability](../AhlbergHoffmanAudit/Differentiability) (160 lines) | `differentiableAt_shapeNorm`, and 5 supporting theorems | A1, differentiability of the limit shape |
| [Bigeodesics](../AhlbergHoffmanAudit/Bigeodesics) (155 lines) | `no_bigeodesic` | A1, no bigeodesics |
| [StrictConvexity](../AhlbergHoffmanAudit/StrictConvexity) (185 lines) | `strictConvex_shapeNorm`, `strictConvex_shapeNorm_of_noAtoms`, and 6 supporting theorems | Strict convexity of the limit shape |
| [MidpointA2](../AhlbergHoffmanAudit/MidpointA2) (351 lines) | `midpoint_decay`, `geodesic_chord_intersection`, `geodesic_line_window_intersection`, `geodesic_line_intersection_of_lowerBound`, `geodesic_line_intersection_tendsto_probability`, and 4 supporting theorems | A2, Theorem 2.1 and its four corollaries |
| [DirectionsA2](../AhlbergHoffmanAudit/DirectionsA2) (393 lines) | `fixed_direction_coalescence`, and 4 supporting theorems | A2, Theorem 2.2 |
| [CardinalityA2](../AhlbergHoffmanAudit/CardinalityA2) (439 lines) | `exists_card_rays_eq`, `gap_end_intervals_empty`, and 4 supporting theorems | A2, Theorem 2.4 and the empty end intervals |
| [AllGeodesicsA2](../AhlbergHoffmanAudit/AllGeodesicsA2) (382 lines) | `all_rays_busemann_linear`, and 4 supporting theorems | A2, Theorem 2.5 |
| [RealizedA2](../AhlbergHoffmanAudit/RealizedA2) (549 lines) | `realized_slopes_eq_slopeSet`, `realized_slopes`, `fixed_slope_uniqueness`, `slopeSet_subset_isCompact_symmetric`, `slopeSet_supports_and_gaps`, `coalescingFamily_slope_bijection`, and 4 supporting theorems | A2, Theorem 2.6 and the structure of D |
| [BigeodesicsA2](../AhlbergHoffmanAudit/BigeodesicsA2) (268 lines) | `no_bigeodesic_a2` | A2, no bigeodesics |

**The A1 challenges** (namespace `AhlbergHoffmanA1`) make the weights explicit: their law is
`weightLaw F = Measure.infinitePi (fun _ => F)`, the product of a law `F` on `ℝ≥0` satisfying
`AssumptionA1 F` (no atoms, and a finite second moment of the minimum of four independent copies),
and the shape norm is the explicit limit `shapeNorm F x = lim E T(0, ⌊n x⌋) / n`. Each also states
five supporting theorems, which identify these objects: `weightLaw_iid` and `eq_weightLaw` (the product
law is the law with independent weights of law `F`, and the only one),
`tendsto_integral_passageTime_div` (the limit defining `shapeNorm` exists), `shapeNorm_isNorm` and
`shape_theorem` (the shape theorem under A1). **StrictConvexity** (namespace
`AhlbergHoffmanStrict`) replaces A1 by the hypotheses of strict convexity, with the same five
supporting theorems and a sixth, `weightEssInf_spec` (the essential infimum is the least point of the
support of `F`). **Bigeodesics** (namespace `AhlbergHoffmanBigeo`) states the theorem for every law
`P` satisfying A1; its statement uses neither `weightLaw` nor `shapeNorm`, so it has no supporting theorems,
and two `example`s check from Mathlib alone that the product law of such an `F` satisfies A1 and
that A1 can be met. **The A2 challenges** (namespace `AhlbergHoffmanA2`) take any law `P`
satisfying `AssumptionA2 P`, its eight clauses written out, and the shape norm
`shapeNorm P x = lim μ(⌊n x⌋) / n` of the time constant `μ(z) = inf_n E T(0, n z) / n`, with four
supporting theorems: `tendsto_timeConstant_floorPt_div` (the limit exists), `shapeNorm_toPlane` (it extends
the time constant), `shapeNorm_isNorm` and `shape_theorem`; **BigeodesicsA2** has no supporting theorems.
The A2 challenges do not show that A2 can be met, and neither does the library: no law satisfying
A2 is constructed in Lean.

To run the comparators as the Palomar registry does (requires `bubblewrap`; on Ubuntu 24.04 also
`sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0`), after the build:

```sh
scripts/verify-comparators.sh             # all fourteen
scripts/verify-comparators.sh Midpoint    # one of them
```

The theorems of the challenges are not in [scripts/Axioms.lean](../scripts/Axioms.lean): the
challenges of one assumption share a namespace, so their solutions cannot be imported together.
The comparator checks their axioms.

**Coverage.** 29 of the 51 theorems whose statements are fixed are restated in the
challenges. The other 22 are further theorems (the A2 ray counts, the gap profiles, and the
strict-convexity statements other than the two main ones), the three A1 statements for laws with an
atom, the shape theorem and the uniqueness of
geodesics under A1 (the existence and uniqueness of the shape norm are restated in another form by
the supporting theorems; the almost-sure uniqueness of geodesics, `ae_pos_and_existsUnique_geodesic`,
is not restated), and the cyclic order and
monotone limits of the A2 canonical families (Theorem 1.3(iii)–(iv) of the coalescing-geodesics paper).

## The papers and the Lean theorems

The table is taken from the Lean appendix of each of the four papers of release v1.0
([`papers/`](https://github.com/nitromannitol/FPP-Geodesics/tree/v1.0/papers)) and from its correspondence table, which AI agents compiled by reading the
Lean statements of release v1.0; the rows on Theorem 1.1(v) of the first paper and on the
differentiability paper are updated for this release. It is a recorded judgment, not a machine
check. The paper of this release, which the Lean proofs follow, is compared with the Lean
theorems in [papers/simplified/CORRESPONDENCE.md](../papers/simplified/CORRESPONDENCE.md).
**Direct**: the Lean theorem states the result, up to the encodings of
[Reading the statements](#reading-the-statements). **Composition**: the result follows
from the listed theorems by elementary steps. **Partial**: the Lean states a restricted or weaker
form, named in the row.

| Paper | Statement | Lean theorems (namespace `AhlbergHoffman`) | Relation |
|---|---|---|---|
| Coalescing geodesics | Thm 1.1(i), midpoint decay under A1 | `midpoint_problem` | Direct |
| | Thm 1.1(ii), no disjoint rays and no bigeodesic in a fixed direction | `no_disjoint_rays_no_bigeodesic`; the form of Ahlberg and Hoffman, `ah_2_2` | Direct |
| | Thm 1.1(iii), continuum many rays at every vertex | `card_rays`; the form of Ahlberg and Hoffman, `ah_2_4` | Direct |
| | Thm 1.1(iv), every ray at every vertex linear to a supporting functional | `R418.Allrays.allrays` with `R418.Deductions.smooth`; at the root 0, `all_rays_linear` | Composition |
| | Thm 1.1(v), the realized functionals at every vertex are the supporting functionals; at most one ray linear to each | `R418.Allrays.allrays` with `R418.Deductions.eq_of_busemannLinearTo`; at the root 0, `realized_eq` and `ah_2_6`; uniqueness, `unique_at_support`, and at every vertex `Ordinary.ae_prescribed_coalescing_family` | Composition |
| | Differentiability and shape theorem under A1, quoted | `differentiableAt_shapeNorm`; `exists_isShapeNorm`, `isShapeNorm_unique` | Direct |
| | Thm 1.2(i), midpoint decay under A2 | `A2.midpoint_decay` | Direct |
| | Thm 1.2(ii), a fixed direction with a unique supporting functional | `A2.fixed_direction_coalescence` | Direct |
| | Thm 1.2(iii), the deterministic number of rays | `A2.exists_card_rays_eq` with `A2.gap_end_intervals_empty` | Composition |
| | Thm 1.2(iv), every ray at every vertex linear to a unique slope in $D$ | `A2.all_rays_busemann_linear` | Direct |
| | Thm 1.2(v), the realized slopes are $D$ | `A2.realized_slopes_eq_slopeSet`, `A2.slopeSet_subset_isCompact_symmetric`, `A2.slopeSet_supports_and_gaps`, `A2.realized_slopes` | Composition |
| | Thm 1.3(i)–(iv), the structure of $D$ and of the canonical families | `A2.slopeSet_subset_isCompact_symmetric`, `A2.coalescingFamily_slope_bijection`, `A2.slopeSet_supports_and_gaps`, `A2.canonicalFamily_cyclic_order`, `A2.canonicalFamily_monotone_limit` | Direct |
| | Thm 1.3(v), the corner end intervals are empty | `A2.gap_end_intervals_empty` | Direct |
| | Cor 1.4, geodesics and lines | `A2.geodesic_chord_intersection`, `A2.geodesic_line_window_intersection`, `A2.geodesic_line_intersection_of_lowerBound`, `A2.geodesic_line_intersection_tendsto_probability` | Direct; (b) is two theorems |
| Absence of bigeodesics | Thm 1.1, no bigeodesic under A1 | `Bigeo.no_bigeodesic` | Direct |
| | Thm 1.2, no bigeodesic under A2 | `A2.no_bigeodesic_a2` | Direct |
| Differentiability | Theorem A, the limit shape is differentiable | `differentiableAt_shapeNorm`, with `exists_isShapeNorm` and `isShapeNorm_unique`; with atoms, `differentiableAt_shapeNorm_of_atom_lt_half`, and the regular $C^1$ boundary, `shapeNorm_sphere_regularC1Curve_of_atom_lt_half`, with `exists_isShapeNorm_of_atom_lt_half` and `isShapeNorm_unique` | Composition; the unique supporting line at every boundary point is not stated separately |
| Strict convexity | Theorem A, the limit shape is strictly convex | `Strict.exists_isShapeNorm`, `Strict.strictConvex_shapeNorm` | Composition |
| | Cor 8.2, classes of laws covered | `Strict.strictConvex_shapeNorm`, `Strict.strictConvex_shapeNorm_of_noAtoms` | Partial: the hypotheses of each class are not checked in Lean |
| | Thm 8.1, the contraction theorem | `Strict.contraction_property` | Partial: stated for a larger class of roads than Definition 7.1 (the road conditions are asked only almost surely), so the Lean form does not imply the paper's |

In the first paper, the appendix also gives Lean theorems for Theorem 11.1 (its gap-direction part,
`A2.gap_direction_profile`; its retained-ray part, `A2.retained_busemann_linear`, is retired from this
development and proved in release v1.0), Theorem 13.1 (`A2.fixed_slope_uniqueness`) and Theorem 13.2
(`A2.realized_slopes`), and for parts of Lemmas 3.1 and 9.1. The appendices of the other papers
give the Lean declarations of their intermediate results, most of them Partial.

## Sources of the Lean proofs

The Lean proofs of the main theorems follow the paper
[papers/simplified/Combined/paper.pdf](../papers/simplified/Combined/paper.pdf), and their comments
cite it by part and number: Part I under
A1, for differentiability (also for laws with atoms) and for no bigeodesics under A1
([AhlbergHoffman/Ordinary](../AhlbergHoffman/Ordinary)); Parts II and III under A2
([AhlbergHoffman/A2/Prescribed](../AhlbergHoffman/A2/Prescribed)); Parts II and IV for no
bigeodesics under A2 ([AhlbergHoffman/A2/EndBoundary](../AhlbergHoffman/A2/EndBoundary)); and Part V
for strict convexity ([AhlbergHoffman/Strict/Improvement](../AhlbergHoffman/Strict/Improvement)).
Nine theorems whose statements were fixed in advance are proved as in release v1.0: the shape
theorem and the uniqueness of the shape norm under A1 (`exists_isShapeNorm`, `isShapeNorm_unique`),
and `Strict.exists_isShapeNorm`, `Strict.assumptionA1_of_noAtoms_moment`,
`Strict.half_le_bondCriticalProb`, `Strict.measure_longPaths_fewClosed_le`,
`Strict.measure_longPaths_fewHigh_le`, `Strict.measure_clusterRadius_ge_le` and
`Strict.roadInfimum_nonneg_le`.

The Lean proofs of release v1.0 follow AI-written working manuscripts, kept in
[`sources/`](../sources) because the hash files cite them:

- under A1, R418, the proof of the five theorems from the differentiability of the limit shape
  ([sources/R418-proof.tex](../sources/R418-proof.tex)), and R413, the proof of differentiability
  ([sources/R413-proof.md](../sources/R413-proof.md)); `R418` and `R413` are also the namespaces
  of their formal versions, which remain in the library and supply lemmas to the proofs above;
- [strict/proof.md](../sources/strict/proof.md): strict convexity;
- [bigeo/proof.tex](../sources/bigeo/proof.tex): no bigeodesics under A1;
- [a2/combined.tex](../sources/a2/combined.tex): midpoint decay and the structure of $D$ under A2;
- [a2e/proof.tex](../sources/a2e/proof.tex): the realized slopes and the ray count under A2;
- [a2t/proof.tex](../sources/a2t/proof.tex): Theorem 2.5 under A2;
- [a2b/proof.tex](../sources/a2b/proof.tex): no bigeodesics under A2.

The hash files give, for each fixed statement, the lines of its source that it formalizes.
[ERRATA-AND-DEVIATIONS.md](ERRATA-AND-DEVIATIONS.md) lists what the formalization found against
R418 and R413, and how it interprets the printed statements of Ahlberg and Hoffman; none of these
findings changes a fixed statement. The four papers of release v1.0 ([`papers/`](https://github.com/nitromannitol/FPP-Geodesics/tree/v1.0/papers)) were written later,
from these manuscripts and the Lean.
