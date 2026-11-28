# Geodesics and the limit shape in planar first-passage percolation, formalized in Lean 4

[![Build and verify](https://github.com/nitromannitol/FPP-Geodesics/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/FPP-Geodesics/actions/workflows/build.yml)
[![Comparators](https://github.com/nitromannitol/FPP-Geodesics/actions/workflows/comparators.yml/badge.svg?branch=main)](https://github.com/nitromannitol/FPP-Geodesics/actions/workflows/comparators.yml)

This repository contains the paper
[Geodesics and the limit shape in planar first-passage percolation](papers/simplified/Combined/paper.pdf) and a Lean 4
formalization of its main theorems. The paper and the Lean were written by AI agents. Together they
prove the following results on first-passage percolation on the square lattice; the terms are
explained [below](#the-problem).

- **The theorems of Ahlberg and Hoffman.** In a paper first posted in 2016, Ahlberg and Hoffman
  stated five theorems that describe all infinite geodesics, for independent weights and for a
  class of dependent weights. All five are proved here, under both of their assumptions.
- **The limit shape has no corners and no flat edges.** In September 2026, OpenAI proved that the
  limit shape has no corners when the weights have a Gamma distribution, and no flat edges when they
  are exponential. Both are proved here for general distributions and checked in Lean (for
  distributions with atoms, the Lean proof of the first assumes that the limit shape exists).
- **There are no bigeodesics,** for independent weights and for the dependent weights of Ahlberg
  and Hoffman. OpenAI stated the first of these, with a proof that takes the theorems of Ahlberg
  and Hoffman as inputs and is not formalized in Lean.

An [earlier release](#release-v10) formalizes stronger results with longer proofs.

## The problem

Give each edge $e$ of the square lattice $\mathbb Z^2$ a random weight $\omega_e\ge0$. The
*passage time* between two vertices $x$ and $y$ is the least total weight of a lattice path from $x$
to $y$,

$$T(x,y)=\inf_{\pi:\,x\to y}\ \sum_{e\in\pi}\omega_e ,$$

and a path that attains it is a *geodesic*. Under mild conditions the passage time grows linearly
in every direction: there is a norm $\mu$ on $\mathbb R^2$, the *time constant*, such that for each
$z\in\mathbb Z^2$, almost surely,

$$\frac{T(0,nz)}{n}\longrightarrow\mu(z)\qquad\text{as }n\to\infty .$$

Equivalently, the set of points within passage time $t$ of the origin, scaled down by $t$, converges
to the unit ball of $\mu$,

$$\mathcal B=\lbrace x\in\mathbb R^2:\ \mu(x)\le1\rbrace ,$$

which is called the *limit shape*. It is a compact convex set with the symmetries of the lattice.
Two kinds of questions are studied here.

- **Is the limit shape smooth?** Its boundary is *differentiable* if it has no corners, that is, a
  single tangent line at every boundary point. The limit shape is *strictly convex* if its boundary
  contains no line segment.
- **Are there bigeodesics?** A *geodesic ray* is an infinite path $(g_0,g_1,g_2,\dots)$ every
  finite piece of which is a geodesic. A *bigeodesic* is a path that is infinite in both directions,
  $(\dots,g_{-1},g_0,g_1,\dots)$, with the same property. It is conjectured that for independent
  weights with a continuous law there is almost surely no bigeodesic.

## What is new

In September 2026 OpenAI released two preprints on these questions.
[[OpenAI-SD]](#references) proves that the limit shape is differentiable when the weights have a
Gamma law, and strictly convex when they are exponential. [[OpenAI-B]](#references) states that
there is no bigeodesic for independent weights with a continuous law and a mild moment condition;
its proof takes as inputs the structure theorems on geodesic rays of Ahlberg and Hoffman
[[AH]](https://arxiv.org/abs/1609.02447v2). OpenAI's Lean formalization of these preprints
([scope](https://github.com/openai/math/blob/main/lean/docs/212.md)) covers the differentiability
of the limit shape for Gamma weights. It does not cover the strict convexity, or the absence of
bigeodesics.

The paper proves all of these results, most of them in much greater generality, and Lean checks
the proofs:

- **The five theorems of Ahlberg and Hoffman,** under both of their assumptions, several of them in
  stronger forms ([list](#main-results)). The proofs use none of their lemmas.
- **Differentiability for general laws.** The limit shape is differentiable for every law of
  independent weights that gives probability less than $1/2$ to its smallest value and satisfies
  the moment condition $(\ast)$ below. This includes every continuous law with that moment
  condition, and no finite mean is needed. OpenAI: Gamma laws. Lean checks it for all these laws;
  for laws with atoms, the Lean theorem assumes that the time constant exists, which Lean proves
  when the law also has a finite moment of some order $p\gt1$.
- **Strict convexity for general laws.** The limit shape is strictly convex for every law of
  independent weights that gives probability less than $1/2$ to its smallest value and has a finite
  moment of some order $p\gt1$. OpenAI: exponential laws. Some condition on the smallest value is
  needed: for some laws whose smallest value has large probability, the limit shape has flat
  edges. Lean checks the theorem with exactly these hypotheses.
- **No bigeodesics for independent weights.** With the theorems of Ahlberg and Hoffman proved here
  as its inputs, the argument of OpenAI gives a complete proof, and Lean checks it.
- **No bigeodesics for dependent weights.** There is also no bigeodesic under the second assumption
  of Ahlberg and Hoffman, A2 below, which allows dependent weights. The argument of OpenAI uses
  independence and does not apply there.

The library contains no `sorry` and uses only Lean's three standard axioms. The proofs, formal and
written, were produced by AI agents ([how it was checked](#how-it-was-checked)).

## The two assumptions of Ahlberg and Hoffman

Apart from strict convexity, the results are stated under one of two assumptions on the weights,
introduced by Ahlberg and Hoffman.

- **A1 (independent weights).** The weights are independent and identically distributed, their law
  is continuous (it has no atoms), and if $t_1,t_2,t_3,t_4$ are four independent weights, then

  $$\mathbb E\bigl[\min(t_1,t_2,t_3,t_4)^2\bigr]\lt\infty . \qquad (\ast)$$

  This is the usual condition for the linear growth of the passage time. It allows weights with
  infinite mean.
- **A2 (stationary weights).** The weights may be dependent. Their joint law does not change when
  the lattice is translated, rotated by a quarter turn or reflected, and every event that is
  unchanged by all translations has probability $0$ or $1$ (ergodicity). The law also satisfies
  some technical conditions: the weights have moments of order $2+\varepsilon$; two different paths
  almost surely have different passage times; the limit shape is bounded; geodesics have length of
  the order of the distance they cross, and a positive fraction of their edges have large weight;
  and, whatever the other weights are, a single weight can be raised or lowered with positive
  probability. Under A2 the limit shape may have corners and flat edges.

Neither assumption contains the other: A1 allows infinite means, and A2 allows dependence. Both are
stated in full [below](#assumptions).

## How it was checked

- **The formal proofs.** The Lean kernel checks every formal proof. The library contains no `sorry`
  and declares no axiom, and the theorems use only Lean's three standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`).
- **The statements.** The Lean statements were written before the proofs, and AI agents compared
  them with the printed statements; this comparison is a reading, not a machine check. Scott
  Armstrong approved the Lean statements
  ([when](docs/LEAN-STATEMENTS.md#how-the-statements-were-fixed)). The main results are also
  restated using only the definitions of Mathlib, the standard library of mathematics for Lean, so
  that they can be read and checked without this library ([below](#the-comparators)).
- **The paper.** The paper gives the proofs in prose, and the Lean proofs follow it. AI referees
  checked it; no person has checked the proofs ([below](#the-paper)).

## The paper

[Geodesics and the limit shape in planar first-passage percolation](papers/simplified/Combined/paper.pdf) (117 pages;
[LaTeX source](papers/simplified/Combined/paper.tex)) proves all the results above. Its
introduction states the main theorems, Theorems A to F, and explains how the proofs go. It has five
parts:

| Part | Contents |
|---|---|
| I | Independent weights: the theorems of Ahlberg and Hoffman under A1 (Theorem A), differentiability of the limit shape (Theorem C) and no bigeodesics (Theorem E) |
| II | Stationary weights: the setting of A2 and the estimates that Parts III and IV share |
| III | The theorems of Ahlberg and Hoffman under A2 (Theorem B), in stronger forms |
| IV | No bigeodesics under A2 (Theorem F) |
| V | Strict convexity of the limit shape (Theorem D) |

Parts I and V can be read on their own. The Lean proofs follow the paper, and their comments cite
it by part and number (for example "Part III, Lemma 3.1").
[papers/simplified/README.md](papers/simplified/README.md#statements-that-are-not-formalized) lists
the statements of the paper that are formalized only in part or not at all, and
[papers/simplified/CORRESPONDENCE.md](papers/simplified/CORRESPONDENCE.md) gives the Lean theorem
for each main result.

The paper was written by AI agents, with prompts by Ahmed Bou-Rabee and Scott Armstrong. AI
referees checked it, and no person has checked the proofs; its introduction says which models did
what.

## The theorems of Ahlberg and Hoffman

Ahlberg and Hoffman [[AH]](https://arxiv.org/abs/1609.02447v2) stated five theorems that describe
all geodesic rays, under each of the assumptions A1 and A2 (their Theorems 2.1, 2.2, 2.4, 2.5 and
2.6):

- **2.1.** The probability that the geodesic between two distant points passes through the origin
  tends to $0$.
- **2.2.** In a fixed direction in which the limit shape has no corner, almost surely there are no
  two disjoint geodesic rays and no bigeodesic going in that direction.
- **2.4.** The number of geodesic rays starting from a vertex is almost surely a constant.
- **2.5.** Every geodesic ray has an asymptotic slope: seen from far along the ray, passage times to
  the ray change linearly with the starting point (the precise statement uses the Busemann function,
  defined [below](#definitions)).
- **2.6.** The slopes that occur form a deterministic set, and for each of them there is almost
  surely at most one geodesic ray with that slope from each vertex.

The paper proves all five under A1 and under A2, and Lean checks the proofs.
[docs/AH-ERRATA.md](docs/AH-ERRATA.md) compares the proofs printed by Ahlberg and Hoffman with the
proofs here.

### How the proofs go

The proofs work with the same objects as those of Ahlberg and Hoffman: Busemann functions of rays,
coalescing families of rays (one ray from every vertex, all of which eventually merge), and changes
of single weights.

- **Under A1,** a periodic staircase and Birkhoff's theorem control differences of passage times.
  With the differentiability of the limit shape, this makes every ray linear without coalescing
  families, and lowering a single weight then gives coalescence (Part I).
- **Under A2,** an identity for areas on the faces of the lattice excludes a third end at every
  corner of the limit shape and puts the coalescing families in the counterclockwise order of their
  slopes; this controls the rays between two families at a corner (Parts II and III).
- **No bigeodesics** under A1 follows the architecture of the proof of OpenAI, with the theorems
  above as its inputs (Part I); under A2, the face identity bounds the number of ends in each
  direction, and a sum of excesses along a transverse row excludes bigeodesics (Part IV).
- **Differentiability and strict convexity** follow the architecture of OpenAI's proofs for Gamma
  and exponential weights. A change of law on finitely many edges replaces the scaling of Gamma
  weights (Part I), and an integrable stationary potential replaces the stationary cocycle used by
  OpenAI (Part V).

## Main results

### Definitions

Under each assumption below there is a unique norm $\mu$ on $\mathbb R^2$, the time constant, such
that almost surely $T(0,z)=\mu(z)+o(\vert z\vert)$ as $\vert z\vert\to\infty$; its unit ball is the
limit shape. Theorem numbers are those of the PDF of arXiv:1609.02447v2 (2.3 is a definition
there).

- **Directions.** The directions of a geodesic ray $g=(g_0,g_1,\dots)$ are the limit points of the
  unit vectors $g_k/\vert g_k\vert$. The directions of a bigeodesic are those of its two halves.
- **Supporting functionals.** A linear functional $\rho$ on $\mathbb R^2$ is *supporting* if the
  line $\lbrace\rho=1\rbrace$ touches the limit shape without cutting it, that is, $\rho\le\mu$ and
  $\rho(x)=\mu(x)$ for some $x\ne0$. Its *contact arc* is the set of unit vectors $x$ with
  $\rho(x)=\mu(x)$: the directions in which the line touches the limit shape. It is *tangent* if at
  one of its contact points it is the only supporting line. At a corner of the limit shape there
  are infinitely many supporting functionals.
- **Busemann functions.** The Busemann function of a geodesic ray $g$ compares passage times to
  points far along the ray:

  $$B_g(x,y)=\lim_{k\to\infty}\bigl[T(x,g_k)-T(y,g_k)\bigr] .$$

  The ray is *linear to* a functional $\rho$, or has *slope* $\rho$, if

  $$B_g(0,y)=\rho(y)+o(\vert y\vert)\qquad\text{as }\vert y\vert\to\infty .$$

  A functional is *realized* at a vertex $x$ if some geodesic ray from $x$ is linear to it.
- **Coalescence.** Two rays *coalesce* if they eventually follow the same path. A *coalescing
  family* is a choice of one geodesic ray $G(x)$ from each vertex $x$ that depends measurably on the
  weights, moves with the weights when they are translated, and is such that almost surely all the
  rays $G(x)$ coalesce.

### Assumptions

**A1.** The weights are independent with a common law $F$ on $[0,\infty)$ without atoms, and
$\mathbb E[\min(\omega_{e_1},\dots,\omega_{e_4})^2]\lt\infty$, where $e_1,\dots,e_4$ are the four
edges at the origin.

**A2.** The law $\mathbb P$ of the weights is invariant under the translations of $\mathbb Z^2$,
every event invariant under all of them has probability $0$ or $1$, and:

- (i) $\mathbb P$ is invariant under the quarter turn and the reflection of $\mathbb Z^2$;
- (ii) for some $\varepsilon\gt0$, every weight has a finite moment of order $2+\varepsilon$;
- (iii) the limit shape is bounded: $\inf_{n\ge1}\mathbb E\,T(0,nz)/n\ge c\vert z\vert$ for some
  $c\gt0$;
- (iv) two simple paths with different edge sets have the same passage time with probability $0$;
- (v) upward finite energy: if $\mathbb P(\omega_e\gt t)\gt0$ with $t\gt0$, then almost surely
  $\mathbb P(\omega_e\gt t\mid\omega_f,f\ne e)\gt0$;
- (vi) for some $L$, with probability $1-o(1)$ as $n\to\infty$, every simple geodesic between two
  points of $[-n,n]^2$ has at most $Ln$ edges;
- (vii) downward finite energy: for some $t,\delta,\gamma\gt0$, almost surely
  $\mathbb P(\omega_e\lt t-\delta\mid\omega_f,f\ne e)\gt\delta$; and with probability $1-o(1)$, on
  every simple geodesic from the boundary of $[-n,n]^2$ to that of $[-2n,2n]^2$ more than a
  fraction $\gamma$ of the edges have weight greater than $t$.

Ahlberg and Hoffman state clause (iv) for all finite paths. The hypothesis used here is weaker, so
the A2 theorems are formally stronger. A law satisfying A1 need not satisfy A2; for instance, A2
asks for a moment of order $2+\varepsilon$.

**Strict convexity.** The weights are independent with a common law $F$ on $[0,\infty)$, with
$\int t^p\,dF(t)\lt\infty$ for some $p\gt1$ and $F(\lbrace a_0\rbrace)\lt1/2$, where
$a_0=\sup\lbrace a:F[0,a)=0\rbrace$ is the smallest value of the law (its essential infimum).
Atoms elsewhere and zero weights are allowed.

### Under A1

In the paper: Theorems A, C and E. Exact Lean statements: [docs/LEAN-STATEMENTS.md](docs/LEAN-STATEMENTS.md#under-a1).

- **Theorem 2.1 (midpoint problem).** If $\vert u_k\vert,\vert v_k\vert\to\infty$, the probability
  that a geodesic from $u_k$ to $v_k$ passes through the origin tends to $0$.
- **Theorem 2.2 (directions).** For every unit vector $u$, almost surely there are no two disjoint
  rays with direction $u$ and no bigeodesic with direction $u$. Ahlberg and Hoffman assume that the
  limit shape has no corner in the direction $u$; under A1 it has no corner at all.
- **Theorem 2.4 (number of rays).** Almost surely every vertex has continuum many rays. Ahlberg and
  Hoffman state that the number of rays from the origin is almost surely constant.
- **Theorem 2.5 (all rays linear).** Almost surely every ray from the origin is linear to a
  supporting functional $\rho$, and its directions lie in the contact arc of $\rho$.
- **Theorem 2.6 (realized functionals).** Almost surely every supporting functional is realized by
  a ray from the origin. For each supporting functional $\rho$, almost surely at most one ray from
  the origin is linear to $\rho$.
- **Differentiability.** The norm $\mu$ is differentiable at every nonzero vector. For a norm this
  is equivalent to a unique supporting line at every boundary point of the limit shape. The same
  holds, and the unit sphere of $\mu$ is a regular $C^1$ curve, for independent weights whose law
  may have atoms, satisfies $(\ast)$ and gives probability less than $1/2$ to its smallest value,
  for every norm $\mu$ with $T(0,z)=\mu(z)+o(\vert z\vert)$ almost surely.
- **No bigeodesics.** The event that a bigeodesic exists is measurable, for the product
  $\sigma$-algebra, and has probability $0$.

Theorems 2.2, 2.4 and 2.6 in the forms printed by Ahlberg and Hoffman follow from these, and they
are also stated in Lean. So are the linear growth of the passage time under A1 and the almost-sure
uniqueness of geodesics. The proof of differentiability extends the argument given for Gamma
weights in [[OpenAI-SD]](#references). The proof that there is no bigeodesic follows the
architecture of the proof in [[OpenAI-B]](#references), which takes structure theorems of Ahlberg
and Hoffman as inputs; here those inputs are the theorems above.

### Strict convexity

In the paper: Theorem D. Exact Lean statements: [docs/LEAN-STATEMENTS.md](docs/LEAN-STATEMENTS.md#strict-convexity).

Under the hypotheses of strict convexity above, the limit shape norm $\mu$ exists and its unit
ball is strictly convex. The case of laws without atoms is also stated separately. The proof
follows the architecture of OpenAI's proof for exponential weights [[OpenAI-SD]](#references).

### Under A2

In the paper: Theorems B and F. Exact Lean statements: [docs/LEAN-STATEMENTS.md](docs/LEAN-STATEMENTS.md#under-a2).

No regularity of the limit shape is assumed: it may have corners and flat edges. Let $D$ be the set
of slopes of coalescing families. For each $r\in D$ there is, up to events of probability $0$, only
one coalescing family with slope $r$; call it the family of $r$.

- **Theorem 2.1 (midpoint problem).** The probability that a geodesic from $u$ to $v$ passes through
  the origin tends to $0$ as $\min(\Vert u\Vert_\infty,\Vert v\Vert_\infty)\to\infty$, along
  sequences and uniformly over the pairs with $\min(\Vert u\Vert_\infty,\Vert v\Vert_\infty)\ge R$
  as $R\to\infty$.
- **Theorem 2.2 (directions).** Let $u$ be a unit vector at which the limit shape has a unique
  supporting functional $r_u$. Then $r_u\in D$, and almost surely every ray with direction $u$
  coalesces with the family of $r_u$. In particular, almost surely there are no two disjoint rays
  and no bigeodesic with direction $u$.
- **Theorem 2.4 (number of rays).** There is a deterministic number $\kappa$ such that almost
  surely every vertex has exactly $\kappa$ rays: $\kappa=\vert D\vert$ if $D$ is countable and
  $\kappa=2^{\aleph_0}$ (continuum many) otherwise, and $\kappa$ is either a multiple of $4$,
  countably infinite, or $2^{\aleph_0}$.
- **Theorem 2.5 (all rays linear).** Almost surely every ray from every vertex is linear to a
  unique $\rho\in D$, which is a supporting functional whose contact arc contains the directions of
  the ray. The error $o(\vert z\vert)$ is uniform over all rays from all vertices.
- **Theorem 2.6 (realized slopes).** Almost surely the functionals realized at every vertex are
  exactly the elements of $D$. The set $D$ is compact, invariant under the quarter turn and the
  reflection, and made of supporting functionals. It contains every tangent functional, and the
  two extreme supporting functionals at every corner of the limit shape. For each $r\in D$, almost
  surely the ray of the family of $r$ is, at every vertex, the only ray linear to $r$.
- **No ray between neighbouring slopes.** Two rays that coalesce have the same *end*, and the ends
  of rays are ordered counterclockwise. Let $a$ and $b$ be neighbouring points of $D$ in
  counterclockwise order. Almost surely no ray has its end strictly between the ends of the
  families of $a$ and $b$.
- **Geodesics and straight lines.** Let $\vert v\vert\to\infty$. The expected number of vertices of
  the geodesic from $0$ to $v$ on the segment $[0,v]$ is $o(\vert v\vert)$. So is the expected
  number on the line through $0$ and $v$ inside $[-M\vert v\vert,M\vert v\vert]^2$, for each $M$. On
  the whole line, the expected number is $o(\vert v\vert)$ if the weights are bounded below by a
  positive constant; in general, the number is $o(\vert v\vert)$ in probability.
- **No bigeodesics.** The event that a bigeodesic exists is measurable and has probability $0$.

The Lean also proves further facts about the coalescing families: that they correspond one to one
to the points of $D$, their counterclockwise order, and their limits along monotone sequences of
slopes.

### What is not formalized

- Under A1, Theorems 2.5 and 2.6 are stated in Lean at the origin, as Ahlberg and Hoffman state
  them. The paper states them at every vertex (Theorem A). These forms follow from further Lean
  theorems (`Ordinary.ae_busemannLinearTo_of_injective_ray`,
  `Ordinary.ae_exists_injective_ray_busemannLinearTo`, `Ordinary.ae_prescribed_coalescing_family`),
  whose statements were not fixed in advance.
- For laws with atoms, differentiability is formalized for a given norm $\mu$ of the limit shape;
  Lean proves that such a norm exists only for laws without atoms and for laws with a finite moment
  of some order $p\gt1$. The unique supporting line at every boundary point, equivalent to
  differentiability for a norm, is not stated separately in Lean.
- Strict convexity under a first moment only, for the limit of mean passage times (Part V,
  Theorem 11.1), is not formalized.
- Under A1, the paper also proves that the excess of the route through a vertex tends to infinity as
  both endpoints recede (Part I); Lean proves only the statements on excess $0$, that is, on
  geodesics through the vertex.
- Some lemmas of Parts II and III, and display (4.3) of Part III, are formalized only in part or
  not at all ([list](papers/simplified/README.md#statements-that-are-not-formalized)).
- No law satisfying A2 is constructed in Lean.
- The written proofs are not machine-checked.

## The results in Lean

The right column links to the restatement of each result using only Mathlib
([the comparators](#the-comparators)).

| Result | Lean theorems (namespace `AhlbergHoffman`) | Mathlib-only restatement |
|---|---|---|
| A1, Theorem 2.1 | `midpoint_problem` | [Midpoint](AhlbergHoffmanAudit/Midpoint) |
| A1, Theorem 2.2 | `no_disjoint_rays_no_bigeodesic`; as printed, `ah_2_2` | [Directions](AhlbergHoffmanAudit/Directions) |
| A1, Theorem 2.4 | `card_rays`; as printed, `ah_2_4` | [Cardinality](AhlbergHoffmanAudit/Cardinality) |
| A1, Theorem 2.5 | `all_rays_linear` | [AllGeodesics](AhlbergHoffmanAudit/AllGeodesics) |
| A1, Theorem 2.6 | `realized_eq`, `unique_at_support`; as printed, `ah_2_6` | [Realized](AhlbergHoffmanAudit/Realized) |
| A1, differentiability | `differentiableAt_shapeNorm` | [Differentiability](AhlbergHoffmanAudit/Differentiability) |
| Differentiability, laws with atoms | `differentiableAt_shapeNorm_of_atom_lt_half`, `shapeNorm_sphere_regularC1Curve_of_atom_lt_half` | not restated |
| A1, no bigeodesics | `Bigeo.no_bigeodesic` | [Bigeodesics](AhlbergHoffmanAudit/Bigeodesics) |
| Strict convexity | `Strict.strictConvex_shapeNorm`, `Strict.strictConvex_shapeNorm_of_noAtoms` | [StrictConvexity](AhlbergHoffmanAudit/StrictConvexity) |
| A2, Theorem 2.1 and the lines | `A2.midpoint_decay` and the four `A2.geodesic_*_intersection` | [MidpointA2](AhlbergHoffmanAudit/MidpointA2) |
| A2, Theorem 2.2 | `A2.fixed_direction_coalescence` | [DirectionsA2](AhlbergHoffmanAudit/DirectionsA2) |
| A2, Theorem 2.4 | `A2.exists_card_rays_eq`, `A2.gap_end_intervals_empty` | [CardinalityA2](AhlbergHoffmanAudit/CardinalityA2) |
| A2, Theorem 2.5 | `A2.all_rays_busemann_linear` | [AllGeodesicsA2](AhlbergHoffmanAudit/AllGeodesicsA2) |
| A2, Theorem 2.6 and $D$ | `A2.realized_slopes_eq_slopeSet`, `A2.realized_slopes`, `A2.slopeSet_subset_isCompact_symmetric`, `A2.slopeSet_supports_and_gaps`, `A2.coalescingFamily_slope_bijection`, `A2.fixed_slope_uniqueness` | [RealizedA2](AhlbergHoffmanAudit/RealizedA2) |
| A2, no bigeodesics | `A2.no_bigeodesic_a2` | [BigeodesicsA2](AhlbergHoffmanAudit/BigeodesicsA2) |

The statements of 50 theorems were fixed before their proofs were written: 15 under A1, 13 on
strict convexity and the percolation estimates it uses, the absence of bigeodesics under A1, and 21
under A2. The files `frozen-anchors*.json` record a hash of each of these statements, so that any
later change to a statement would be detected
([how](docs/LEAN-STATEMENTS.md#how-the-statements-were-fixed)).

## The comparators

A Lean theorem means what its statement says, and its statement means what its definitions say.
To trust a theorem of this library, one would have to read the definitions it uses (passage times,
rays, Busemann functions, the assumptions A1 and A2, the time constant, and so on), which are spread
over a large library. The comparator challenges make this reading short. For each row of the table
above, the folder `AhlbergHoffmanAudit/<Name>/` holds three files:

- `Challenge.lean` imports only Mathlib, defines every notion its theorems use, and states the
  theorems, with `sorry` in place of the proofs. It is between 155 and 549 lines long, and it is
  the file to read and compare with the mathematics.
- `Solution.lean` states the same theorems, over a copy of the same definitions
  (`SolutionDefs.lean`), and proves them from the library.
- `comparator.json` names the theorems to compare and the permitted axioms.

Lean's [comparator](https://github.com/leanprover/comparator) checks that each named theorem has
the same statement in the two files, down to the definitions the statement uses; that the proofs in
`Solution.lean` use only the axioms `propext`, `Classical.choice` and `Quot.sound`; and it replays
these proofs through Lean's kernel and through the two independent kernel checkers bundled with the
toolchain, NanoDa and con-ron. A reader who accepts the definitions and statements of
`Challenge.lean`, which use only Mathlib, can therefore accept the theorems without reading
anything else in this library.

Where Ahlberg and Hoffman describe an object by a property, the challenges write it as an explicit
formula and state supporting theorems that identify it. In the A1 challenges other than the one on
bigeodesics, the law of the weights is the product measure of a law $F$ on $[0,\infty)$, and the
supporting theorems say that under it the weights are independent with law $F$, and that it is the
only such law; the time constant is written as the limit
$\mu(x)=\lim_{n\to\infty}n^{-1}\mathbb E\,T(0,\lfloor nx\rfloor)$, and the supporting theorems
say that this limit exists, is a norm, and gives the linear growth of the passage time. The A2
challenges do the same for the time constant of a law satisfying A2.

What the comparator does not check:

- whether the definitions in a challenge express what the paper means. That is a reading of
  `Challenge.lean`, made by AI agents; the challenges are written so that a person can make it;
- whether the hypotheses can be met. The bigeodesics challenge under A1 checks from Mathlib alone
  that A1 can be met. The A2 challenges do not show that A2 can be met, and no law satisfying A2 is
  constructed in Lean;
- the theorems that are not restated. The fourteen challenges restate 29 of the 50 theorems whose
  statements were fixed in advance; the others are intermediate steps, the two A1 statements for
  laws with an atom at the smallest value, the existence and uniqueness
  of the time constant and the uniqueness of geodesics under A1 (the first two restated in another
  form by the supporting theorems), and two further facts about the A2 coalescing families
  ([details](docs/LEAN-STATEMENTS.md#mathlib-only-restatements)).

The "Comparators" workflow runs all fourteen challenges after each successful build of `main` (the
second badge at the top), in the way the Palomar registry of Lean formalizations checks submissions;
[Building and checking](#building-and-checking) gives the command to run them locally.

## Building and checking

Install [elan](https://github.com/leanprover/elan), then, from the repository root:

```sh
lake exe cache get && lake build AhlbergHoffman AhlbergHoffmanAudit
```

- **What it builds.** `lake exe cache get` downloads the Mathlib build cache. `lake build
  AhlbergHoffman` builds every module of the library (about 2,300 files and 300,000 lines), and
  `AhlbergHoffmanAudit` the Mathlib-only restatements and their proofs. The library
  `AhlbergHoffmanTools` (checks of the development run at build time, not a default target) is not
  needed.
- **Expected output.** One `declaration uses 'sorry'` warning for each theorem of the files
  `AhlbergHoffmanAudit/*/Challenge.lean`, whose proofs are left as `sorry` by design, and no other
  warning. The CI build fails on any other warning.
- **Versions.** The toolchain is `leanprover/lean4:v4.35.0-rc2` ([lean-toolchain](lean-toolchain)),
  with Mathlib at `065356127b1dc0016f66b7283ce0ce2c4055aa55` and
  [FPP-variance](https://github.com/nitromannitol/FPP-variance) at
  `cfe58d1d241d86bd831c2e1b3c61273200fb780b`, pinned in [lake-manifest.json](lake-manifest.json).
  FPP-variance supplies lattice first-passage percolation, the critical probability of bond
  percolation and Kesten's estimate on paths of small passage time, with proofs. Keep the committed
  `lake-manifest.json`, and do not run `lake update`.
- **Time and memory.** The Mathlib cache covers Mathlib only: the first build compiles the library,
  the restatements and the needed modules of FPP-variance from source. On an 8-core workstation the
  strict-convexity part alone (1,105 files in release v1.0) took about 1 CPU-hour, so a cold build
  of everything takes several CPU-hours; a single compile uses about 1.5 to 2 GB of memory.

The checks:

| Command | What it checks |
|---|---|
| `python3 scripts/check-lean-sources.py` | No `sorry`, `admit`, `axiom`, `opaque`, `set_option`, `native_decide`, `implemented_by`, `extern` or `unsafe`, except the intentional `sorry` of the restatements and `unsafe` in the build-time tools; file sizes; the comparator configurations; the coverage of the axiom check |
| `python3 scripts/check_frozen_anchors.py --root . --manifest frozen-anchors.json` | That the statements fixed in advance are unchanged, for each of the four `frozen-anchors*.json` (run `lake exe cache get` first, which fetches FPP-variance) |
| `lake env lean scripts/Axioms.lean` | Prints the axioms of the fixed theorems and of the other theorems named here (after the build) |
| `python3 scripts/check-axioms.py` | Prints them and checks that each theorem uses only `propext`, `Classical.choice` and `Quot.sound` |
| `python3 scripts/check-metadata.py` | `CITATION.cff`, `formalization.yaml`, the licenses, the workflows, the checksums of the papers, the links of this README and of `docs/`, and that every theorem block of [docs/LEAN-STATEMENTS.md](docs/LEAN-STATEMENTS.md) is an exact copy of its source |
| `scripts/verify-comparators.sh` | The fourteen Mathlib-only restatements, as the Palomar registry checks them (after the build; needs `bubblewrap`, and on Ubuntu 24.04 `sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0`) |

## Repository layout

| Path | Contents |
|---|---|
| [AhlbergHoffman/Statements](AhlbergHoffman/Statements) | The A1 definitions, one per file, and the 15 A1 theorems (`Main`) |
| [AhlbergHoffman/Strict](AhlbergHoffman/Strict) | Strict convexity: the statements (`Statements`) and their proofs |
| [AhlbergHoffman/Bigeo](AhlbergHoffman/Bigeo) | No bigeodesics under A1: the statement (`Surface/Main`), and lemmas on bigeodesics used by its proof and under A2; the proof is in `AhlbergHoffman/Ordinary` |
| [AhlbergHoffman/A2](AhlbergHoffman/A2) | A2: the assumption and the linear growth of the passage time (`Statements`), the definitions and theorems (`Surface`, `Extension/Surface`), and their proofs |
| [AhlbergHoffman/Ordinary](AhlbergHoffman/Ordinary) | The proofs of the A1 theorems, of differentiability (also for laws with atoms) and of no bigeodesics under A1, following Part I of the paper |
| [AhlbergHoffman/Providers](AhlbergHoffman/Providers), [AhlbergHoffman/R418](AhlbergHoffman/R418), [AhlbergHoffman/R413](AhlbergHoffman/R413) | The proofs of the shape theorem and of the uniqueness of the time constant under A1, and the formal versions of the two A1 manuscripts of release v1.0, R418 ([sources/R418-proof.tex](sources/R418-proof.tex)) and R413 ([sources/R413-proof.md](sources/R413-proof.md)), which supply lemmas to the other proofs |
| [AhlbergHoffman/Infra](AhlbergHoffman/Infra), [AhlbergHoffman/Bridge](AhlbergHoffman/Bridge) | General results proved for this library (ergodic theorems, the linear growth of the passage time, the van den Berg–Kesten inequality, planar separation, mass transport, analytic sets, weak limits, convex geometry) and the links to FPP-variance |
| [AhlbergHoffman/Release](AhlbergHoffman/Release) | The explicit product law and limit of mean passage times used by the Mathlib-only restatements |
| [AhlbergHoffmanAudit](AhlbergHoffmanAudit) | The fourteen Mathlib-only restatements and their proofs |
| [AhlbergHoffmanTools](AhlbergHoffmanTools) | Checks of the development run at build time (not a default target, not needed for the build) |
| `frozen-anchors*.json` | The hashes of the statements fixed in advance |
| [papers/simplified/Combined](papers/simplified/Combined) | The paper: its PDF, its LaTeX source and `SHA256SUMS`; the folder [papers/simplified](papers/simplified) also holds the list of statements not formalized and the correspondence with the Lean theorems |
| [sources](sources) | The AI-written manuscripts that the Lean proofs of release v1.0 follow, cited by the hash files, and an earlier version of Part I of the paper that the two statements for laws with an atom cite (`sources/independent-weights`); [sources/SOURCES.md](sources/SOURCES.md) lists them with their hashes |
| [docs/LEAN-STATEMENTS.md](docs/LEAN-STATEMENTS.md) | The exact Lean statements and definitions |
| [docs/AH-ERRATA.md](docs/AH-ERRATA.md) | The printed proofs of Ahlberg and Hoffman compared with the proofs here |
| [docs/ERRATA-AND-DEVIATIONS.md](docs/ERRATA-AND-DEVIATIONS.md) | What the formalization found in the A1 manuscripts and in earlier versions of the paper, and how it reads the printed statements |
| [scripts](scripts) | The checks above, and `build.sh`, which builds the named modules with `lake build` at low priority |

## Release v1.0

The first release of this repository, tagged
[`v1.0`](https://github.com/nitromannitol/FPP-Geodesics/tree/v1.0), formalizes four earlier papers,
also written by AI agents. Their proofs are longer than those of the paper above and follow other
routes. They are kept in release v1.0, with the Lean that follows them; each has an appendix on its
Lean formalization, and its referee reports.

| Paper | Pages | What it proves |
|---|---|---|
| [Coalescing geodesics in planar first-passage percolation under independent and stationary weights](https://github.com/nitromannitol/FPP-Geodesics/blob/v1.0/papers/CoalescingGeodesics/paper.pdf) | 88 | The five theorems of Ahlberg and Hoffman under A1 and A2 |
| [Absence of bigeodesics in planar first-passage percolation under independent and stationary weights](https://github.com/nitromannitol/FPP-Geodesics/blob/v1.0/papers/AbsenceOfBigeodesics/paper.pdf) | 86 | No bigeodesic under A1 and under A2 |
| [Differentiability of the limit shape in planar first-passage percolation](https://github.com/nitromannitol/FPP-Geodesics/blob/v1.0/papers/LimitShapeDifferentiability/paper.pdf) | 30 | Differentiability for independent weights satisfying $(\ast)$ whose smallest value has probability less than $1/2$ |
| [Strict convexity of the limit shape in planar first-passage percolation](https://github.com/nitromannitol/FPP-Geodesics/blob/v1.0/papers/LimitShapeStrictConvexity/paper.pdf) | 99 | Strict convexity for independent weights with a finite $p$-th moment, $p\gt1$, whose smallest value has probability less than $1/2$ |

The 48 theorems that both releases formalize have the same Lean statements; this release proves
them by the routes of the paper above. Release v1.0 also formalizes Theorem 11.1(i) of the
coalescing-geodesics paper (`A2.retained_busemann_linear`, with the definitions `A2.IsRetained`,
`A2.IsLabel` and `A2.IsLabelSkeleton`), which this release retires; `A2.gap_direction_profile`
formalizes the gap-direction part of that theorem in both releases.

## How this was built

The Lean was written by AI agents, Claude Opus 5.5 and Claude Sonnet 5.5 in Claude Code and GPT-6.1
Sol in Codex, under the direction of the authors. The paper was written by AI agents: GPT-6.2 Astra
wrote its parts, GPT-6.2 Sol and GPT-6.1 Sol refereed them, and Claude Opus 5.5 wrote the repairs,
Part II and the introduction (details in the paper). The papers of release v1.0 and the manuscripts
they were written from were written and checked by AI agents, among them Claude, GPT and Gemini
models. The models, tools and review process of the Lean development are disclosed in
[formalization.yaml](formalization.yaml), following the
[formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) standard.

## Authors and citation

The Lean development is by **Scott Armstrong** (CNRS and Laboratoire Jacques-Louis Lions, Sorbonne
Université; Courant Institute School of Mathematics, Computing, and Data Science, New York
University) and **Ahmed Bou-Rabee** (Department of Mathematics, University of Pennsylvania).

S. Armstrong was supported by the European Research Council (ERC) under the European Union's
Horizon Europe research and innovation programme, grant agreement No. 101200828.

To cite it, use [CITATION.cff](CITATION.cff):

```bibtex
@software{FPPGeodesics,
  author = {Armstrong, Scott and Bou-Rabee, Ahmed},
  title  = {{FPP-Geodesics}: a {Lean} 4 formalization of the geodesic theorems of {Ahlberg} and
            {Hoffman}, the regularity of the limit shape and the absence of bigeodesics in planar
            first-passage percolation},
  year   = {2026},
  url    = {https://github.com/nitromannitol/FPP-Geodesics}
}
```

## License

The Lean code, the scripts and the documentation are licensed under Apache 2.0; see
[LICENSE](LICENSE). The paper (its PDF and LaTeX source) is licensed under the Creative Commons
Attribution 4.0 International license; see [papers/LICENSE](papers/LICENSE). The manuscripts in
`sources/` are byte copies of AI-written working documents, included because the hash files cite
them.

## References

- [AH] D. Ahlberg and C. Hoffman, *Random coalescing geodesics in first-passage percolation*,
  [arXiv:1609.02447v2](https://arxiv.org/abs/1609.02447v2) (2019).
- [OpenAI-B] OpenAI, *No bigeodesics in planar first-passage percolation*, preprint, 24 September
  2026, [github.com/openai/math](https://github.com/openai/math/tree/main/preprints/No-bigeodesics-in-planar-first-passage-percolation-September-24-2026).
- [OpenAI-SD] OpenAI, *Strict convexity and differentiability of the planar exponential
  first-passage limit shape*, preprint, 24 September 2026,
  [github.com/openai/math](https://github.com/openai/math/tree/main/preprints/Strict-convexity-and-differentiability-of-the-planar-exponential-first-passage-limit-shape-September-24-2026).
- [FPP-variance] S. Armstrong and A. Bou-Rabee, *FPPVariance: a Lean 4 formalization of fluctuation
  bounds for lattice and rotationally invariant first-passage percolation*,
  [github.com/nitromannitol/FPP-variance](https://github.com/nitromannitol/FPP-variance) (2026).
