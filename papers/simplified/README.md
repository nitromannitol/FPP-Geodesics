# The paper

The folder [`Combined/`](Combined/) holds the paper
[Geodesics and the limit shape in planar first-passage percolation](Combined/paper.pdf)
([LaTeX source](Combined/paper.tex); `SHA256SUMS` gives the checksums). The Lean proofs of this
release follow it, and their comments cite it by part and number. Its introduction states the main
theorems, Theorems A to F, and it has five parts:

- **Part I.** Independent weights: the theorems of Ahlberg and Hoffman under A1 (Theorem A),
  differentiability of the limit shape (Theorem C) and no bigeodesics (Theorem E).
- **Part II.** Stationary weights: the setting of A2 and the estimates that Parts III and IV share.
- **Part III.** The theorems of Ahlberg and Hoffman under A2 (Theorem B), in stronger forms.
- **Part IV.** No bigeodesics under A2 (Theorem F).
- **Part V.** Strict convexity of the limit shape (Theorem D).

A1 and A2 are the two assumptions of Ahlberg and Hoffman,
[arXiv:1609.02447](https://arxiv.org/abs/1609.02447); they are stated in the
[README of this repository](../../README.md#assumptions). The paper was written by AI agents and
checked by AI referees; no person has checked the proofs. Its introduction says which models did
what.

## Statements that are not formalized

The Lean proves the main theorems of the paper. The statements below are formalized only in part,
or not at all.

- **Differentiability for laws with atoms.** Theorem C (stated in Section 1 of Part I, and proved
  at the end of Section 6 there) assumes that the weights are i.i.d. with law $\nu$, that the
  minimum $Y$ of four independent weights satisfies $\mathbb E\,Y^2\lt\infty$, and that the mass of
  $\nu$ at its essential infimum $a_0$ is less than $1/2$. It proves that the time constant $\mu$ is
  differentiable at every nonzero vector, so that the boundary of the limit shape is a regular
  $C^1$ curve. Atoms of $\nu$ away from $a_0$ are allowed. The Lean theorems
  `differentiableAt_shapeNorm_of_atom_lt_half` and
  `shapeNorm_sphere_regularC1Curve_of_atom_lt_half` prove both conclusions for every norm $\mu$
  with $T(0,z)=\mu(z)+o(\vert z\vert)$ almost surely, which they take as a hypothesis. Lean proves
  that such a norm exists for laws without atoms (A1) and for laws with a finite moment of some
  order $p\gt1$ (`Strict.exists_isShapeNorm`), but not under $\mathbb E\,Y^2\lt\infty$ alone.
- **Strict convexity under a first moment.** Part V, Theorem 11.1, assumes i.i.d. weights whose law
  has mass less than $1/2$ at its essential infimum, and $\mathbb E\,Y\lt\infty$ for the minimum $Y$
  of four independent weights. It proves that
  $\mu(x)=\lim_{k\to\infty}k^{-1}\,\mathbb E\,T(0,\lfloor kx\rfloor)$ exists for every $x$, defines
  a norm, and that $\mu((1-t)x+ty)\lt1$ for all distinct $x,y$ in its closed unit ball and all
  $0\lt t\lt1$. Theorem D (Part V, Theorem 1.1) instead assumes a finite moment of order $p\gt1$
  together with the same bound on the mass at the essential infimum. Theorem 11.1 is not
  formalized.
- **Further assertions.**
  - Part I, Section 1 (*Additional assertions*): for the laws with atoms covered by Theorem C, the
    conclusions of Theorems 2.4 and 2.5 and the simultaneous realization in Theorem 2.6, for simple
    minimizing rays. Given a norm $\mu$ as above, Lean proves the conclusions of 2.5 and of the
    realization in 2.6 for simple rays from every vertex
    (`Ordinary.ae_busemannLinearTo_of_injective_ray`,
    `Ordinary.ae_exists_injective_ray_busemannLinearTo`); 2.4 for these laws is not formalized.
  - Part I, Sections 1 and 9 (also stated in the introduction): under A1, almost surely for every
    vertex $x$, the excess $T(b,x)+T(x,z)-T(b,z)$ tends to $+\infty$ as
    $\min(\vert b-x\vert,\vert z-x\vert)\to\infty$. Lean proves only statements on excess $0$, that
    is, on geodesics through $x$.
  - Part III, Section 4.4: under A2, for each prescribed compact set $U$ of directions, almost
    surely for every vertex $w$, the excess $T(x,w)+T(w,z)-T(x,z)$ tends to $\infty$ as
    $\vert x-w\vert,\vert z-w\vert\to\infty$ with the direction of $z-w$ tending to $U$ (Part III,
    (4.2)). Lean proves this for $U$ a single direction (`A2.Prescribed.excess_diverges`). Its
    consequence (4.3), for every fixed excess $M$ and with the existence of a far starting vertex
    inside the probability, is formalized only for $M=0$ and for each pair of endpoints
    (`A2.midpoint_decay`); statement S1 of Part III cites (4.3).
  - Part II, Proposition 5.1 (zero area for a countable family of groups of ends): Lean proves the
    form for one collection under a condition on strips, and the two instances used in Part IV.
  - Part II, Lemma 5.2 (a face with three strict colours): Lean proves its cases (a) and (b) and
    the case of a cone used in Part IV, not the general hypothesis.
  - Part III, Lemma 5.1(iii), last sentence: Lean proves that every ray from $x$ with direction $u$
    coalesces with $G(x)$ (`A2.fixed_direction_coalescence`), not that it equals $G(x)$.
  - Part III, Lemma 5.2(ii) (the end of every ray lies between those of two families exactly when
    its slope lies between theirs): not formalized as a statement; its uses in Lemma 5.2(iii) and
    Corollary 5.5 are covered by `A2.gap_end_intervals_empty`.
  - Part III, Lemma 5.3: the assertion that the slope of every ray is its unique label is not
    formalized; its other assertions are (`A2.gap_end_intervals_empty`,
    `A2.all_rays_busemann_linear`, `A2.realized_slopes_eq_slopeSet`).
  - Part V, Proposition 3.4, last sentence: the sequence $f$ and the constant $C_s$ are uniform in
    the initial direction neighborhoods. Lean proves a bound for each road geometry
    (`Strict.Improvement.initialization`), which is all that the proof of the contraction
    proposition uses.

The main theorems of the paper are compared with the Lean challenges in
[CORRESPONDENCE.md](CORRESPONDENCE.md).
