# Correspondence with the Lean statements

The theorem numbers 2.1 to 2.6 follow the PDF of
[arXiv:1609.02447v2](https://arxiv.org/abs/1609.02447v2) (Ahlberg and Hoffman, Section 2); the
letters A to F are the main theorems of the [paper](Combined/paper.pdf). The Lean challenges are in
[`AhlbergHoffmanAudit/`](../../AhlbergHoffmanAudit/) of this repository. For each result, compare
the exact hypotheses and quantifiers of the paper with those of the indicated challenge. The Lean
challenges also contain supporting results and some stronger statements. The Lean statements are
listed in [docs/LEAN-STATEMENTS.md](../../docs/LEAN-STATEMENTS.md).

| Result | In the paper | Challenge | Relevant declarations |
|---|---|---|---|
| 2.1 under A1 | Theorem A(i) | [`Midpoint`](../../AhlbergHoffmanAudit/Midpoint) | `midpoint_problem` |
| 2.2 under A1 | Theorem A(ii) | [`Directions`](../../AhlbergHoffmanAudit/Directions) | `ah_2_2`, `no_disjoint_rays_no_bigeodesic` |
| 2.4 under A1 | Theorem A(iii) | [`Cardinality`](../../AhlbergHoffmanAudit/Cardinality) | `ah_2_4`, `card_rays` |
| 2.5 under A1 | Theorem A(iv) | [`AllGeodesics`](../../AhlbergHoffmanAudit/AllGeodesics) | `all_rays_linear` |
| 2.6 under A1 | Theorem A(v) | [`Realized`](../../AhlbergHoffmanAudit/Realized) | `ah_2_6`, `realized_eq`, `unique_at_support` |
| Differentiability under A1 | Theorem C | [`Differentiability`](../../AhlbergHoffmanAudit/Differentiability) | `differentiableAt_shapeNorm` |
| Differentiability for laws with atoms | Theorem C | none | `differentiableAt_shapeNorm_of_atom_lt_half`, `shapeNorm_sphere_regularC1Curve_of_atom_lt_half` |
| Absence of bigeodesics under A1 | Theorem E | [`Bigeodesics`](../../AhlbergHoffmanAudit/Bigeodesics) | `no_bigeodesic` |
| 2.1 under A2 | Theorem B(i) | [`MidpointA2`](../../AhlbergHoffmanAudit/MidpointA2) | `midpoint_decay` |
| 2.2 under A2 | Theorem B(ii) | [`DirectionsA2`](../../AhlbergHoffmanAudit/DirectionsA2) | `fixed_direction_coalescence` |
| 2.4 under A2 | Theorem B(iii) | [`CardinalityA2`](../../AhlbergHoffmanAudit/CardinalityA2) | `exists_card_rays_eq` |
| 2.5 under A2 | Theorem B(iv) | [`AllGeodesicsA2`](../../AhlbergHoffmanAudit/AllGeodesicsA2) | `all_rays_busemann_linear` |
| 2.6 under A2 | Theorem B(v) | [`RealizedA2`](../../AhlbergHoffmanAudit/RealizedA2) | `realized_slopes_eq_slopeSet`, `fixed_slope_uniqueness` |
| Absence of bigeodesics under A2 | Theorem F | [`BigeodesicsA2`](../../AhlbergHoffmanAudit/BigeodesicsA2) | `no_bigeodesic_a2` |
| Strict convexity for i.i.d. weights | Theorem D | [`StrictConvexity`](../../AhlbergHoffmanAudit/StrictConvexity) | `strictConvex_shapeNorm` |

- **Differentiability.** Theorem C allows any i.i.d. weights whose atom at the essential infimum
  has mass below $1/2$ and for which the minimum of four independent copies has a finite second
  moment. The conclusion is differentiability of the time constant away from zero, and that the
  boundary of the limit shape is a regular $C^1$ curve. The Lean theorem
  `differentiableAt_shapeNorm` covers the atomless case A1, with the time constant constructed
  (`exists_isShapeNorm`). The theorems `differentiableAt_shapeNorm_of_atom_lt_half` and
  `shapeNorm_sphere_regularC1Curve_of_atom_lt_half` prove both conclusions with atoms, for every
  norm $\mu$ with $T(0,z)=\mu(z)+o(\vert z\vert)$ almost surely, which they take as a hypothesis.
  Lean proves that such a norm exists for laws without atoms and for laws with a finite moment of
  some order $p\gt1$ (`Strict.exists_isShapeNorm`), not under the second moment of the minimum
  alone. These two theorems are not restated in a challenge.
- **Strict convexity.** The comparison with `strictConvex_shapeNorm` is for weights with a finite
  moment of order greater than one and mass below $1/2$ at the essential infimum (Theorem D, which
  is Part V, Theorem 1.1). Part V, Theorem 11.1, assumes i.i.d. weights, the same bound at the
  essential infimum, and a finite first moment of the minimum of four independent weights. It
  proves that $\mu(x)=\lim_{n\to\infty}n^{-1}\,\mathbb E\,T(0,\lfloor nx\rfloor)$ is a norm whose
  unit ball is strictly convex. This first-moment theorem is not formalized.
- **Bigeodesics under A2.** The Lean theorem `no_bigeodesic_a2` excludes the existence of any
  bigeodesic on a single event of probability one. This includes bigeodesics whose slopes depend on
  the weights.
- **Clause (iv) of A2.** The challenges state that there are no ties between simple paths with
  different edge sets, and so does the paper (Part II, Section 1.2). The clause printed by Ahlberg
  and Hoffman quantifies over finite paths; it implies the simple-path form, so the theorems under
  A2 hold under their assumption.
- **Events of probability one under A2.** The event on which all rays at all roots are described
  is stated separately from the event for uniqueness at a prescribed slope or direction. For a
  countable family of prescribed slopes, the intersection of their events can be used. The
  challenge `MidpointA2` also states the midpoint line and chord estimates as separate theorems;
  the paper proves them in Part III, Corollary 4.2.
