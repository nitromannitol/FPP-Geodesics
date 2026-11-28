# Geodesics and the limit shape in planar first-passage percolation, formalized in Lean 4

[![Build and verify](https://github.com/nitromannitol/FPP-Geodesics/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/FPP-Geodesics/actions/workflows/build.yml)
[![Comparators](https://github.com/nitromannitol/FPP-Geodesics/actions/workflows/comparators.yml/badge.svg?branch=main)](https://github.com/nitromannitol/FPP-Geodesics/actions/workflows/comparators.yml)

This repository proves the following results on first-passage percolation on the square lattice,
and checks the proofs in Lean 4. The terms are explained [below](#the-problem).

- **The theorems of Ahlberg and Hoffman.** In a paper first posted in 2016, Ahlberg and Hoffman
  stated five theorems that describe all infinite geodesics, for independent weights and for a
  class of dependent weights. Their printed proofs contain errors. This repository proves all five
  theorems, under both of their assumptions, using their ideas to repair the errors.
- **The limit shape has no corners and no flat edges.** In September 2026, OpenAI proved that the
  limit shape has no corners when the weights have a Gamma distribution, and no flat edges when they
  are exponential. OpenAI formalized only the first of these in Lean. This repository proves both
  for general distributions, and checks both in Lean (the first for continuous distributions).
- **There are no bigeodesics.** OpenAI also proved that there are no bigeodesics for independent
  weights, but its proof relies on the theorems of Ahlberg and Hoffman, and it is not formalized in
  Lean. With those theorems proved here, the proof is complete and checked in Lean. This repository
  also proves that there are no bigeodesics for dependent weights.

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
there is no bigeodesic for independent weights with a continuous law and a mild moment condition.
Its proof takes as inputs the structure theorems on geodesic rays of Ahlberg and Hoffman
[[AH]](https://arxiv.org/abs/1609.02447v2), and the printed proofs of those theorems have errors:
two auxiliary statements are false as printed, and one step does not follow as written
([details](#the-work-of-ahlberg-and-hoffman)). The preprint repairs one of these errors and relies
on the rest, so its proof is complete only once those structure theorems are proved.

OpenAI's Lean formalization of these preprints
([scope](https://github.com/openai/math/blob/main/lean/docs/212.md)) covers the differentiability
of the limit shape for Gamma weights. It does not cover the strict convexity, or the absence of
bigeodesics. A formalization of the absence of bigeodesics along the lines of the preprint would
also have to formalize the theorems of Ahlberg and Hoffman, since the proof takes them as inputs.

This repository proves all of these results, most of them in much greater generality, and checks
the proofs in Lean:

- **The five theorems of Ahlberg and Hoffman,** under both of their assumptions, several of them in
  stronger forms ([list](#main-results)). The proofs use none of their lemmas.
- **Differentiability for general laws.** The limit shape is differentiable for every law of
  independent weights that gives probability less than $1/2$ to its smallest value and satisfies
  the moment condition $(\ast)$ below. This includes every continuous law with that moment
  condition, and no finite mean is needed. OpenAI: Gamma laws. Lean checks the case of continuous
  laws.
- **Strict convexity for general laws.** The limit shape is strictly convex for every law of
  independent weights that gives probability less than $1/2$ to its smallest value and has a finite
  moment of some order $p\gt1$. OpenAI: exponential laws. Some condition on the smallest value is
  needed: for some laws whose smallest value has large probability, the limit shape has flat
  edges. Lean checks the theorem with exactly these hypotheses.
- **No bigeodesics, with a complete proof.** Since the theorems of Ahlberg and Hoffman are proved
  here, the absence of bigeodesics for independent weights now has a complete proof, checked in
  Lean.
- **No bigeodesics for dependent weights.** There is also no bigeodesic under the second assumption
  of Ahlberg and Hoffman, A2 below, which allows dependent weights. The argument of the preprint
  uses independence and does not apply there.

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
  them with the statements in the papers; this comparison is a reading, not a machine check. Scott
  Armstrong approved the Lean statements
  ([when](docs/LEAN-STATEMENTS.md#how-the-statements-were-fixed)). The main results are also
  restated using only the definitions of Mathlib, the standard library of mathematics for Lean, so
  that they can be read and checked without this library ([below](#the-comparators)).
- **The formalized papers.** Four papers give the proofs in prose; their main theorems are the
  theorems formalized here. Each was checked by independent AI referees, whose reports are included
  ([below](#the-papers)).
- **The shorter papers.** Four shorter papers, written afterwards and easier to read, prove the main
  results with simpler arguments. They were reviewed by AI agents. We intend to formalize these
  papers as well; this is planned but not yet complete ([below](#the-shorter-papers)).

## The papers

All the papers were written by AI agents. Each folder holds the PDF, its LaTeX source and a file of
checksums, `SHA256SUMS`.

### The formalized papers

The four papers in [`papers/`](papers/) are the papers of this release. They are drafts dated 19 to
21 November 2026, with blank author lines. The papers and the Lean proofs were written from the same
AI-written manuscripts, which are in [`sources/`](sources/). Each paper has an appendix on its Lean
formalization, which says how closely the Lean follows the paper, and
[docs/LEAN-STATEMENTS.md](docs/LEAN-STATEMENTS.md#the-papers-and-the-lean-theorems) lists the Lean
theorem for each statement. The folder `referees/` of each paper holds the referee reports, and its
`README.md` gives the history of the versions.

| Paper | Pages | What it proves | What is formalized |
|---|---|---|---|
| [Coalescing geodesics in planar first-passage percolation under independent and stationary weights](papers/CoalescingGeodesics/paper.pdf) | 88 | The five theorems of Ahlberg and Hoffman under A1 and A2; an appendix on the errors in their proofs | All main theorems; under A1, one uniqueness statement at the origin only |
| [Absence of bigeodesics in planar first-passage percolation under independent and stationary weights](papers/AbsenceOfBigeodesics/paper.pdf) | 86 | No bigeodesic under A1 and under A2 | Both main theorems |
| [Differentiability of the limit shape in planar first-passage percolation](papers/LimitShapeDifferentiability/paper.pdf) | 30 | Differentiability for independent weights satisfying $(\ast)$ whose smallest value has probability less than $1/2$ | Laws without atoms only |
| [Strict convexity of the limit shape in planar first-passage percolation](papers/LimitShapeStrictConvexity/paper.pdf) | 99 | Strict convexity for independent weights with a finite $p$-th moment, $p\gt1$, whose smallest value has probability less than $1/2$ | The main theorem, with the same hypotheses |

### The shorter papers

After the formalized papers were written, AI agents working at the request of the authors found
shorter and simpler proofs of the main results. They are the four papers in
[`papers/simplified/`](papers/simplified/), between 16 and 38 pages long and easier to read than
the formalized papers. Each was reviewed by AI agents; the review records are not included.

**We intend to complete the formalization of these papers. This is planned but not yet complete:**
the Lean in this repository follows the formalized papers, not the shorter ones. When the shorter
papers are formalized, the combined paper below will replace the formalized papers as the paper of
this release.

| Shorter paper | Pages | What it proves | Formalized paper it parallels |
|---|---|---|---|
| [Ordinary geodesics and the planar first-passage shape](papers/simplified/IndependentWeights/paper.pdf) | 21 | The five theorems under A1; differentiability, also for laws with atoms; no bigeodesic under A1 | Coalescing geodesics (Part I), Differentiability, Absence of bigeodesics (Part I) |
| [Geodesics to a prescribed direction under Assumption A2](papers/simplified/StationaryWeights/paper.pdf) | 27 | The five theorems under A2, in the stronger forms proved here | Coalescing geodesics (Part II) |
| [Strict convexity in planar first-passage percolation](papers/simplified/StrictConvexity/paper.pdf) | 38 | Strict convexity; a version for the limit of mean passage times under a first moment | Strict convexity |
| [A boundary estimate for the ends of bigeodesics under Assumption A2](papers/simplified/BigeodesicsStationaryWeights/paper.pdf) | 16 | No bigeodesic under A2 | Absence of bigeodesics (Part II) |

Two of the shorter papers also prove results that are not formalized:

- differentiability of the limit shape for independent weights whose law may have atoms, under
  $(\ast)$ and if the smallest value has probability less than $1/2$ (the formalized
  differentiability paper also proves this, in prose);
- strict convexity of the unit ball of
  $\mu(x)=\lim_{n\to\infty}n^{-1}\mathbb E\,T(0,\lfloor nx\rfloor)$ for independent weights whose
  smallest value has probability less than $1/2$, assuming only
  $\mathbb E\min(t_1,t_2,t_3,t_4)\lt\infty$ in place of a finite $p$-th moment with $p\gt1$.

### The combined paper

The four shorter papers are combined into one paper in five parts,
[Geodesics and the limit shape in planar first-passage percolation](papers/simplified/Combined/paper.pdf)
(103 pages), with one introduction that states all the main results. Part I treats independent
weights (the theorems of Ahlberg and Hoffman under A1, differentiability, and no bigeodesics). Part
II sets up the stationary weights of A2 and proves, once, the estimates that the two
stationary-weights papers each prove for themselves. Part III proves the theorems of Ahlberg and
Hoffman under A2, Part IV the absence of bigeodesics under A2, and Part V strict convexity. This is
the paper that the planned formalization will follow.
[LABELS.tsv](papers/simplified/Combined/LABELS.tsv) gives, for each label of the shorter papers, the
corresponding label and number in the combined paper.

[papers/simplified/README.md](papers/simplified/README.md#statements-that-are-not-formalized) lists
these and some further assertions, and
[papers/simplified/CORRESPONDENCE.md](papers/simplified/CORRESPONDENCE.md) compares the main
statements of the shorter papers with the Lean theorems.

## The work of Ahlberg and Hoffman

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

The five theorems are true: they are proved here under A1 and under A2, and Lean checks the proofs
(under A1, one uniqueness statement is formalized at the origin only). The errors are in the printed
proofs. An audit by AI agents, not checked by a person, found that two auxiliary statements are
false as printed: the boundary expectation in Lemma 4.6 under A1, and Proposition 7.2. One step,
an exchange of two limits in Lemma 6.7 on which the printed classification of rays depends, does not
follow as written. There are also several gaps and misprints.
[docs/AH-ERRATA.md](docs/AH-ERRATA.md) describes the main errors and how the proofs here handle
them, and ends with a list of all the errors found, down to the misprints.

### How the errors are fixed

The proofs here keep the main ideas of Ahlberg and Hoffman and repair them where they fail. For each
possible slope, they build a *coalescing family*: one geodesic ray from every vertex, all of which
eventually merge into a single ray. As in the work of Damron and Hanson, such families come from
averages of passage times to distant half-planes. A crossing argument of Ahlberg and Hoffman shows
that two families with the same slope are the same family. None of their lemmas is used as an
input: where one of their arguments is used, it is written out again, with the repair. Two new
ingredients replace the parts of their proof that do not work.

- **Under A1, the limit shape is differentiable** ([the differentiability
  paper](papers/LimitShapeDifferentiability/paper.pdf)). Then each slope corresponds to a single
  direction of the boundary, and each slope has a single family. The part of Ahlberg and Hoffman's
  proof that sorts out rays lying between two families, where the unproved exchange of limits sits,
  is not needed. A countable dense set of slopes then traps every ray between two families with
  nearby slopes, at every vertex at once.
- **Under A2, the limit shape can have corners,** and rays between two families must be dealt with
  there. The proof shows directly that no ray lies strictly between two neighbouring families at a
  corner: if one did, an averaging argument (Atkinson's recurrence theorem) would produce a
  bigeodesic that the two families make impossible. Every average uses only the ergodicity of the
  full group of translations, which is all that A2 provides.

The Lean proof of the realized slopes under A2 (Theorem 2.6) takes a different route, which uses
the flows of Section 6 of Ahlberg and Hoffman, repaired and only for rays that are isolated from
their neighbours. [docs/AH-ERRATA.md](docs/AH-ERRATA.md) gives the details.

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

Exact Lean statements: [docs/LEAN-STATEMENTS.md](docs/LEAN-STATEMENTS.md#under-a1).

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
  is equivalent to a unique supporting line at every boundary point of the limit shape.
- **No bigeodesics.** The event that a bigeodesic exists is measurable, for the product
  $\sigma$-algebra, and has probability $0$.

Theorems 2.2, 2.4 and 2.6 in the forms printed by Ahlberg and Hoffman follow from these, and they
are also stated in Lean. So are the linear growth of the passage time under A1 and the almost-sure
uniqueness of geodesics. The proof of differentiability extends the argument given for Gamma
weights in [[OpenAI-SD]](#references). The proof that there is no bigeodesic follows the
architecture of the proof in [[OpenAI-B]](#references), which takes structure theorems of Ahlberg
and Hoffman as inputs; here those inputs are the theorems above.

### Strict convexity

Exact Lean statements: [docs/LEAN-STATEMENTS.md](docs/LEAN-STATEMENTS.md#strict-convexity).

Under the hypotheses of strict convexity above, the limit shape norm $\mu$ exists and its unit
ball is strictly convex. The case of laws without atoms is also stated separately. The proof
follows the architecture of OpenAI's proof for exponential weights [[OpenAI-SD]](#references).

### Under A2

Exact Lean statements: [docs/LEAN-STATEMENTS.md](docs/LEAN-STATEMENTS.md#under-a2).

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
  them. The coalescing-geodesics paper states them at every vertex. These forms follow from further
  Lean theorems, except the uniqueness in 2.6, which is stated at the origin only.
- Differentiability is formalized for laws without atoms only. Laws with atoms, and the two
  geometric consequences stated in the differentiability paper, are covered by its prose proof only.
- For strict convexity, the classes of laws in Corollary 8.2 of the paper are not checked in Lean.
  The contraction theorem of the paper (Theorem 8.1) is formalized for a larger class of the paths
  it calls roads than its Definition 7.1, so its Lean form does not imply the paper's.
- No law satisfying A2 is constructed in Lean.
- The shorter papers are not formalized yet.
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
| A1, no bigeodesics | `Bigeo.no_bigeodesic` | [Bigeodesics](AhlbergHoffmanAudit/Bigeodesics) |
| Strict convexity | `Strict.strictConvex_shapeNorm`, `Strict.strictConvex_shapeNorm_of_noAtoms` | [StrictConvexity](AhlbergHoffmanAudit/StrictConvexity) |
| A2, Theorem 2.1 and the lines | `A2.midpoint_decay` and the four `A2.geodesic_*_intersection` | [MidpointA2](AhlbergHoffmanAudit/MidpointA2) |
| A2, Theorem 2.2 | `A2.fixed_direction_coalescence` | [DirectionsA2](AhlbergHoffmanAudit/DirectionsA2) |
| A2, Theorem 2.4 | `A2.exists_card_rays_eq`, `A2.gap_end_intervals_empty` | [CardinalityA2](AhlbergHoffmanAudit/CardinalityA2) |
| A2, Theorem 2.5 | `A2.all_rays_busemann_linear` | [AllGeodesicsA2](AhlbergHoffmanAudit/AllGeodesicsA2) |
| A2, Theorem 2.6 and $D$ | `A2.realized_slopes_eq_slopeSet`, `A2.realized_slopes`, `A2.slopeSet_subset_isCompact_symmetric`, `A2.slopeSet_supports_and_gaps`, `A2.coalescingFamily_slope_bijection`, `A2.fixed_slope_uniqueness` | [RealizedA2](AhlbergHoffmanAudit/RealizedA2) |
| A2, no bigeodesics | `A2.no_bigeodesic_a2` | [BigeodesicsA2](AhlbergHoffmanAudit/BigeodesicsA2) |

The statements of 49 theorems were fixed before their proofs were written: 13 under A1, 13 on
strict convexity and the percolation estimates it uses, the absence of bigeodesics under A1, and 22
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
  theorems, with `sorry` in place of the proofs. It is between 156 and 553 lines long, and it is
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
- the theorems that are not restated. The fourteen challenges restate 29 of the 49 theorems whose
  statements were fixed in advance; the others are intermediate steps, the existence and uniqueness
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
  AhlbergHoffman` builds every module of the library (about 3,580 files and 550,000 lines), and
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
  strict-convexity part alone (1,105 files) took about 1 CPU-hour, so a cold build of everything
  takes several CPU-hours; a single compile uses about 1.5 to 2 GB of memory.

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
| [AhlbergHoffman/Statements](AhlbergHoffman/Statements) | The A1 definitions, one per file, and the 13 A1 theorems (`Main`) |
| [AhlbergHoffman/Strict](AhlbergHoffman/Strict) | Strict convexity: the statements (`Statements`) and their proofs |
| [AhlbergHoffman/Bigeo](AhlbergHoffman/Bigeo) | No bigeodesics under A1: the statement (`Surface/Main`) and its proof |
| [AhlbergHoffman/A2](AhlbergHoffman/A2) | A2: the assumption and the linear growth of the passage time (`Statements`), the definitions and theorems (`Surface`, `Extension/Surface`), and their proofs |
| [AhlbergHoffman/Providers](AhlbergHoffman/Providers), [AhlbergHoffman/R418](AhlbergHoffman/R418), [AhlbergHoffman/R413](AhlbergHoffman/R413) | The proofs of the A1 theorems: one module per main theorem, and the formal versions of the two A1 manuscripts, R418 ([sources/R418-proof.tex](sources/R418-proof.tex)) and R413 ([sources/R413-proof.md](sources/R413-proof.md)) |
| [AhlbergHoffman/Infra](AhlbergHoffman/Infra), [AhlbergHoffman/Bridge](AhlbergHoffman/Bridge) | General results proved for this library (ergodic theorems, the linear growth of the passage time, the van den Berg–Kesten inequality, planar separation, mass transport, analytic sets, weak limits, convex geometry) and the links to FPP-variance |
| [AhlbergHoffman/Release](AhlbergHoffman/Release) | The explicit product law and limit of mean passage times used by the Mathlib-only restatements |
| [AhlbergHoffmanAudit](AhlbergHoffmanAudit) | The fourteen Mathlib-only restatements and their proofs |
| [AhlbergHoffmanTools](AhlbergHoffmanTools) | Checks of the development run at build time (not a default target, not needed for the build) |
| `frozen-anchors*.json` | The hashes of the statements fixed in advance |
| [papers](papers) | The four formalized papers, each with its PDF, its LaTeX source, `SHA256SUMS` and its referee reports (`referees/`) |
| [papers/simplified](papers/simplified) | The four shorter papers, not yet formalized |
| [sources](sources) | The AI-written manuscripts that the Lean proofs follow, cited by the hash files |
| [docs/LEAN-STATEMENTS.md](docs/LEAN-STATEMENTS.md) | The exact Lean statements and definitions |
| [docs/AH-ERRATA.md](docs/AH-ERRATA.md) | The errors found in the proofs of Ahlberg and Hoffman, and how the proofs here handle each |
| [docs/ERRATA-AND-DEVIATIONS.md](docs/ERRATA-AND-DEVIATIONS.md) | What the formalization found in the A1 manuscripts, and how it reads the printed statements |
| [scripts](scripts) | The checks above, and `build.sh`, which builds the named modules with `lake build` at low priority |

## How this was built

The Lean was written by AI agents, Claude Opus 5.5 and Claude Sonnet 5.5 in Claude Code and GPT-6.1
Sol in Codex, under the direction of the authors. The manuscripts that the Lean follows and the
four formalized papers were written and checked by AI agents, among them Claude, GPT and Gemini
models; the papers were written from the manuscripts and the Lean. Their referees were GPT-6.1 Sol
and, for the second referees of the bigeodesics and strict-convexity papers, GPT-6.2 Sol, in Codex.
The shorter papers were written by GPT-6.2 Astra and reviewed by GPT-6.2 Sol. The models, tools
and review process of the Lean development are disclosed in [formalization.yaml](formalization.yaml), following the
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
[LICENSE](LICENSE). The papers in [`papers/`](papers/) (the PDFs, their LaTeX sources and the
referee reports), including the shorter papers, are licensed under the Creative Commons
Attribution 4.0 International license; see [papers/LICENSE](papers/LICENSE). The manuscripts in `sources/` are
byte copies of AI-written working documents, included because the hash files cite them.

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
