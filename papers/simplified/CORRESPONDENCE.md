# Correspondence with the Lean statements

The theorem numbers below follow the PDF of
[arXiv:1609.02447v2](https://arxiv.org/abs/1609.02447v2) (Ahlberg and Hoffman, Section 2). The Lean
challenges are in [`AhlbergHoffmanAudit/`](../../AhlbergHoffmanAudit/) of this repository. For each
result, compare the exact hypotheses and quantifiers of the paper with those of the indicated
challenge. The papers use the original assumptions where stated. The Lean challenges also contain
supporting results and some stronger statements. The Lean statements are listed in
[docs/LEAN-STATEMENTS.md](../../docs/LEAN-STATEMENTS.md).
The combined paper in [`Combined/`](Combined/) numbers the results of the four papers
differently; [`Combined/LABELS.tsv`](Combined/LABELS.tsv) gives, for every label of the four papers,
its label and number in the combined paper.

| Result in the papers | Paper | Challenge | Relevant declarations |
|---|---|---|---|
| 2.1 under A1 | [Independent weights](IndependentWeights/paper.pdf) | [`Midpoint`](../../AhlbergHoffmanAudit/Midpoint) | `midpoint_problem` |
| 2.2 under A1 | [Independent weights](IndependentWeights/paper.pdf) | [`Directions`](../../AhlbergHoffmanAudit/Directions) | `ah_2_2`, `no_disjoint_rays_no_bigeodesic` |
| 2.4 under A1 | [Independent weights](IndependentWeights/paper.pdf) | [`Cardinality`](../../AhlbergHoffmanAudit/Cardinality) | `ah_2_4`, `card_rays` |
| 2.5 under A1 | [Independent weights](IndependentWeights/paper.pdf) | [`AllGeodesics`](../../AhlbergHoffmanAudit/AllGeodesics) | `all_rays_linear` |
| 2.6 under A1 | [Independent weights](IndependentWeights/paper.pdf) | [`Realized`](../../AhlbergHoffmanAudit/Realized) | `ah_2_6`, `realized_eq`, `unique_at_support` |
| Differentiability under A1 | [Independent weights](IndependentWeights/paper.pdf) | [`Differentiability`](../../AhlbergHoffmanAudit/Differentiability) | `differentiableAt_shapeNorm` |
| Absence of bigeodesics under A1 | [Independent weights](IndependentWeights/paper.pdf) | [`Bigeodesics`](../../AhlbergHoffmanAudit/Bigeodesics) | `no_bigeodesic` |
| 2.1 under A2 | [Stationary weights](StationaryWeights/paper.pdf) | [`MidpointA2`](../../AhlbergHoffmanAudit/MidpointA2) | `midpoint_decay` |
| 2.2 under A2 | [Stationary weights](StationaryWeights/paper.pdf) | [`DirectionsA2`](../../AhlbergHoffmanAudit/DirectionsA2) | `fixed_direction_coalescence` |
| 2.4 under A2 | [Stationary weights](StationaryWeights/paper.pdf) | [`CardinalityA2`](../../AhlbergHoffmanAudit/CardinalityA2) | `exists_card_rays_eq` |
| 2.5 under A2 | [Stationary weights](StationaryWeights/paper.pdf) | [`AllGeodesicsA2`](../../AhlbergHoffmanAudit/AllGeodesicsA2) | `all_rays_busemann_linear` |
| 2.6 under A2 | [Stationary weights](StationaryWeights/paper.pdf) | [`RealizedA2`](../../AhlbergHoffmanAudit/RealizedA2) | `realized_slopes_eq_slopeSet`, `fixed_slope_uniqueness` |
| Absence of bigeodesics under A2 | [Bigeodesics under stationary weights](BigeodesicsStationaryWeights/paper.pdf) | [`BigeodesicsA2`](../../AhlbergHoffmanAudit/BigeodesicsA2) | `no_bigeodesic_a2` |
| Strict convexity for i.i.d. weights | [Strict convexity](StrictConvexity/paper.pdf) | [`StrictConvexity`](../../AhlbergHoffmanAudit/StrictConvexity) | `strictConvex_shapeNorm` |

- **Differentiability.** The differentiability statement of the paper allows any finite nonnegative
  i.i.d. weights whose atom at the essential infimum has mass below $1/2$ and for which the minimum
  of four independent copies has a finite second moment. The conclusion is differentiability of the
  time constant away from zero. The Lean theorem `differentiableAt_shapeNorm` covers the atomless
  case A1. The statement with atoms is not formalized; the formalized differentiability paper
  proves it in prose.
- **Strict convexity.** The comparison with `strictConvex_shapeNorm` is for weights with a finite
  moment of order greater than one and mass below $1/2$ at the essential infimum (Theorem 1.1 of
  the paper). The separate theorem of the paper, Theorem 11.1, assumes finite nonnegative i.i.d.
  weights, the same bound at the essential infimum, and a finite first moment of the minimum of four
  independent weights. It proves that $\mu(x)=\lim_{n\to\infty}n^{-1}\,\mathbb E\,T(0,\lfloor nx\rfloor)$
  is a norm whose unit ball is strictly convex. Identifying this ball with the almost sure
  asymptotic shape uses, in addition, a finite second moment of the minimum. This first-moment
  theorem is not formalized.
- **Bigeodesics under A2.** The Lean theorem `no_bigeodesic_a2` already excludes the existence of
  any bigeodesic on a single event of probability one. This includes bigeodesics whose slopes
  depend on the weights.
- **Clause (iv) of A2.** The challenge `BigeodesicsA2` states that there are no ties between simple
  paths with different edge sets. The clause printed in Ahlberg and Hoffman quantifies over finite
  paths. The paper on stationary weights uses the printed clause, and the paper on bigeodesics under
  A2 uses the simple-path form. A proof that uses the printed wording has to be checked, at each
  use, against the simple-path hypothesis. The proof of positivity uses single-edge paths. Loop
  erasure in positive weights gives simple minimizers for the uniqueness argument.
- **Events of probability one under A2.** The event on which all rays at all roots are described
  is stated separately from the event for uniqueness at a prescribed slope or direction. For a
  countable family of prescribed slopes, the intersection of their events can be used. The
  challenge `MidpointA2` also states the midpoint line and chord estimates as separate theorems;
  the stationary-weights paper proves them in Corollary 6.2.
