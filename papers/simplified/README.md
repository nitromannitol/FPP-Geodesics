# The simplified papers

These four papers give shorter and simpler proofs of the main results of the four formalized papers
in [`papers/`](../). They were found after the formalized papers were written. Their arguments differ
from those of the formalized papers and of the Lean formalization, which do not follow them, and
two of them also prove statements that are not formalized (see below). The papers were written
by AI agents (GPT-6.2 Astra) and reviewed by AI agents (GPT-6.2 Sol), whose review records are not included; no person has
checked the proofs. Before their formalization, a second AI referee (GPT-6.1 Sol) read each paper; the repairs
it asked for were written by AI agents (Claude Opus 5.5) and checked by an independent AI referee. With them, the
stationary-weights paper also proves the stronger forms of the formalized papers under A2. The plan is to update
the Lean formalization so that it follows these proofs; this is under way and not yet complete.

The folder [`Combined/`](Combined/) holds the four papers combined into one paper in five parts,
[Geodesics and the limit shape in planar first-passage percolation](Combined/paper.pdf), with one
introduction that states all the main results. Its Part II states once the preliminaries that the
two stationary-weights papers each prove, and Parts III and IV cite them.
[`Combined/LABELS.tsv`](Combined/LABELS.tsv) gives, for each label of the four papers, the
corresponding label and number in the combined paper.

A1 and A2 are the two assumptions of Ahlberg and Hoffman,
[arXiv:1609.02447](https://arxiv.org/abs/1609.02447); they are stated in the
[README of this repository](../../README.md#assumptions). Each folder below contains `paper.tex`,
`paper.pdf` and `SHA256SUMS`.

| Paper | Pages | What it proves | Formalized paper it parallels |
|---|---|---|---|
| [Ordinary geodesics and the planar first-passage shape](IndependentWeights/paper.pdf) ([source](IndependentWeights/paper.tex)) | 21 | The five theorems of Ahlberg and Hoffman (2.1, 2.2, 2.4, 2.5, 2.6) under A1; differentiability of the limit shape, also for laws with atoms; no bigeodesic under A1 | [Coalescing geodesics](../CoalescingGeodesics/paper.pdf) (Part I); [Differentiability of the limit shape](../LimitShapeDifferentiability/paper.pdf); [Absence of bigeodesics](../AbsenceOfBigeodesics/paper.pdf) (Part I) |
| [Geodesics to a prescribed direction under Assumption A2](StationaryWeights/paper.pdf) ([source](StationaryWeights/paper.tex)) | 27 | The same five theorems under A2, in the stronger forms of the formalized papers | [Coalescing geodesics](../CoalescingGeodesics/paper.pdf) (Part II) |
| [Strict convexity in planar first-passage percolation](StrictConvexity/paper.pdf) ([source](StrictConvexity/paper.tex)) | 38 | Strict convexity of the limit shape for i.i.d. weights with a finite moment of order $p\gt1$ and mass less than $1/2$ at the essential infimum; a version of it for the deterministic limit under a first moment | [Strict convexity of the limit shape](../LimitShapeStrictConvexity/paper.pdf) |
| [A boundary estimate for the ends of bigeodesics under Assumption A2](BigeodesicsStationaryWeights/paper.pdf) ([source](BigeodesicsStationaryWeights/paper.tex)) | 16 | Almost surely there is no bigeodesic under A2 | [Absence of bigeodesics](../AbsenceOfBigeodesics/paper.pdf) (Part II) |

## Statements that are not formalized

- **Differentiability for laws with atoms.** In the statement headed *Differentiability* in
  Section 1 of [Independent weights](IndependentWeights/paper.pdf) (its proof is completed at the
  end of Section 6), the weights are finite, nonnegative and i.i.d. with law $\nu$, the minimum $Y$
  of four independent weights satisfies $\mathbb E\,Y^2\lt\infty$, and the mass of $\nu$ at its
  essential infimum $a_0$ is less than $1/2$. Then the time constant $\mu$ is differentiable at
  every nonzero vector, so that the boundary of the limit shape is a regular $C^1$ curve. Atoms of
  $\nu$ away from $a_0$ are allowed. The Lean formalization covers only the atomless case A1. The
  formalized differentiability paper also proves the statement with atoms, in prose.
- **Strict convexity for the deterministic limit under a first moment.** Theorem 11.1 of
  [Strict convexity](StrictConvexity/paper.pdf) assumes finite, nonnegative, i.i.d. weights whose
  law has mass less than $1/2$ at its essential infimum, and $\mathbb E\,Y\lt\infty$ for the
  minimum $Y$ of four independent weights. It proves that
  $\mu(x)=\lim_{k\to\infty}k^{-1}\,\mathbb E\,T(0,\lfloor kx\rfloor)$ exists for every $x$,
  defines a norm, and that $\mu((1-t)x+ty)\lt1$ for all distinct $x,y$ in its closed unit ball and
  all $0\lt t\lt1$. The main theorem of that paper, Theorem 1.1, instead assumes a finite moment of
  order $p\gt1$ together with the same bound on the mass at the essential infimum. Under the
  further assumption $\mathbb E\,Y^2\lt\infty$, the paper identifies the ball of Theorem 11.1 with
  the almost sure asymptotic shape (in the remark after the proof of Theorem 11.1).

- **Further assertions.** Two of the papers also state further results, which are not formalized:
  - in [Ordinary geodesics and the planar first-passage shape](IndependentWeights/paper.pdf)
    (*Additional assertions*, Section 1): for the laws with atoms covered by its differentiability
    statement, the conclusions of Theorems 2.4 and 2.5 and the simultaneous realization in Theorem
    2.6, for simple minimizing rays; and, under A1, almost surely for every vertex $x$, the excess
    $T(b,x)+T(x,z)-T(b,z)$ tends to $+\infty$ as $\min(\vert b-x\vert,\vert z-x\vert)\to\infty$;
  - in [Geodesics to a prescribed direction under Assumption A2](StationaryWeights/paper.pdf)
    (Section 6.4, midpoint decay at fixed additive excess): under A2, for each prescribed compact
    set $U$ of directions as in its Theorem 6.1, almost surely for every vertex $w$, the excess
    $T(x,w)+T(w,z)-T(x,z)$ tends to $\infty$ as $\vert x-w\vert,\vert z-w\vert\to\infty$ with the
    direction of $z-w$ tending to $U$.

The statements of the papers are compared with the Lean challenges in
[CORRESPONDENCE.md](CORRESPONDENCE.md).
