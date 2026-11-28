# Errata and deviations

This record lists where the Lean development differs from the printed sources. It has two parts.

- **Part A: findings against the proof sources.** Places where one of the two pinned proofs (R418, R413), or occasionally the Ahlberg–Hoffman (AH) paper, is ambiguous, incomplete, uses an unneeded assumption, or is simply not the route taken in Lean. A finding is called an *erratum* only if a printed assertion is false. None of the ten findings meets that bar. Each is a wording problem, an unstated step, or a different route, and each was handled inside a proof. **No finding changes any frozen statement, and none affects a stated theorem.**
- **Part B: deviations of the formal statements from the printed ones.** These are readings and conventions, not errors.

The findings were made by AI agents; no person has checked them.

Pinned sources. The SHA-256 of each pinned source is recorded as the `source.revision` field of its anchors in [`../frozen-anchors.json`](../frozen-anchors.json); the copies of the two proofs in [`../sources`](../sources) have these hashes.

- **AH**: arXiv:1609.02447v2, TeX file `coalesing_geodesics_2019-07-16.tex` (not included in this repository; line numbers below are for this file); theorem numbers follow the PDF (2.1, 2.2, 2.4, 2.5, 2.6).
- **R418**: the written proof of the five conclusions under A1 (written by AI agents), [`../sources/R418-proof.tex`](../sources/R418-proof.tex) (1303 lines). Locations are line numbers of that file, plus its LaTeX labels.
- **R413**: the written proof that the limit shape is C^1 under A1 (written by AI agents), [`../sources/R413-proof.md`](../sources/R413-proof.md) (663 lines). Locations are line numbers of that file.

R418 and R413 are also the names of the Lean namespaces `AhlbergHoffman.R418` and `AhlbergHoffman.R413`.

Counting convention: one entry per finding; a grouped entry may cover several occurrences.

| Source | Errata | Findings (proof-level) | Deviations |
|---|---|---|---|
| R418 | 0 | 7 (F1–F5, F9, F10) | see Part B |
| R413 | 0 | 2 (F7, F8) | see Part B |
| R418 / dependency graph | 0 | 1 (F6) | |
| AH | 0 | 0 | see Part B (13 entries in all) |

The counts are for this record only: Part A has no finding against the printed statements of AH. The audit of the proofs of AH, which found two auxiliary statements false as printed and one step that does not follow as written, is described in [AH-ERRATA.md](AH-ERRATA.md).

The frozen theorems are stated in [LEAN-STATEMENTS.md](LEAN-STATEMENTS.md); they use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

---

## Part A. Findings against the pinned proof sources

Each entry: location, printed text, what is wrong or missing, how Lean handles it, status. Quotations were re-checked against the pinned files.

### F1. R418, ll. 109–112 and 425–426: "separates the two sides"

**Printed.** "A simple lattice polygon separates the two sides of each of its edges." and, for a line made of two rays, "Its two components give the two rooted sectors."

**Issue.** For a polygon whose vertices are lattice points, the set of lattice vertices strictly inside need not be one nonempty connected piece: the unit square has empty inside, and two 2×2 blocks joined by a corridor of width one have a disconnected inside in the lattice sense. Only the two winding classes (parity of crossings of a generic ray) are well defined.

**In Lean.** The planar API is phrased with winding classes, not with "inside" and "outside" vertex sets (`AhlbergHoffman/Infra/Planar/`, files `Lattice.lean`, `Cocycle.lean`, `Winding.lean`). The argument of R418 goes through unchanged.

**Status.** Proof-level wording. No statement affected.

### F2. R418, ll. 423–440 (Lemma `trap`): position of the root

**Printed (implicit).** The picture in Lemma `trap` suggests that the root lies in the back sector of the barrier line.

**Issue.** The stem and the root can lie on the forward side of the barriers (for example far out, between the barrier tails). The proof only uses the side of the target, so it survives.

**In Lean.** The side of the target is used; no assumption on the root's side is made (`AhlbergHoffman/R418/Trap/`).

**Status.** Proof-level; no repair needed.

### F3. R418, ll. 438–439 and 1026–1027: connectedness of an exterior

**Printed.** "the exterior of the cone and disk is connected" (l. 438–439); "the complement of the ball and forward cone is connected" (ll. 1026–1027).

**Issue.** On lattice vertices this can fail near corners of the cone.

**In Lean.** Replaced by an explicit staircase walk from the point to a far exterior vertex, combined with the cone lemma; this uses the angular margin ε already present in Lemma `squeeze`.

**Status.** Proof-level; local repair.

### F4. R418, ll. 711–716 (Lemma `shield`): "the last base visit before that first top visit"

**Printed.** "Its portion from the last base visit before that first top visit to the first top visit stays in U, avoids the outer rays, and takes no base or top edge."

**Issue.** Ambiguous. The first visit to L_N can precede the entry of G(z) into the region W, and then the described portion need not lie in U.

**In Lean.** Let y be the first vertex of G(z) on G(x_*); p the last base visit before y; q the first visit to L_N after p. Then the portion from p to q lies in U and q lies on the top interval, which is what the contradiction with the barrier estimates needs.

**Status.** Proof-level; local repair.

### F5. R418, ll. 781–783 and 799–800 (Lemma `equal`): integer normal, lattice staircase

**Printed.** "Use an integer normal vector and an integer transverse vector a for this half-plane; rational approximation permits this choice." and "This argument is unchanged by replacing the straight line by a lattice staircase."

**Issue.** Not an error: unnecessary generality. Lemma `geometry` already places S_ρ in a coordinate half-plane, so a strip-crossing lemma suffices.

**In Lean.** The coordinate half-plane and strip-crossing argument are used (`AhlbergHoffman/R418/Equal/`).

**Status.** Simplification.

### F6. R418, ll. 341–342 (Proposition `exist`, last paragraph): calibration and a Busemann identity

**Printed.** "Calibration now gives (fixedslope) and directs every graph ray in S_ρ."

**Issue.** A dependency graph of the source, built during the development and not included in this repository, modelled this step through an unstated identity B_g = b for every graph ray and marked it as a source gap. That is an over-modelling by the graph; the printed text does not claim it.

**In Lean.** Not needed. Directedness follows from calibration along the ray, (fixedslope) and the moving-root shape estimate (`isDirectedIn_of_calibrated`, `AhlbergHoffman/R418/Exist/`).

**Status.** Note; not a source error.

### F7. R413, l. 491, (7.3): dependence of a constant on J

**Printed.** "|x| ≤ (A+4)L, |r| ≤ (R+C₂)s  (7.3)", with C₂ treated as a fixed constant.

**Issue.** In the formal version the transverse constant R' = R + 23(30 c_q J + 12) + 1 depends on J. This is harmless because J is fixed before the crossing lemma is applied; the source states the order of limits at l. 532 ("Now let J → ∞. This order of limits fixes every coarse-pair constant before the crossing lemma is used.").

**In Lean.** The constants are tracked explicitly in the order given at l. 532.

**Status.** Note; not an error.

### F8. R413, ll. 171 and 208: conservative constants and an unneeded step

**Printed.** l. 208: "At least m/8 different sites are forced bad." after "one has nonzero winding" (the finite-range percolation estimate); l. 171 (Lemma 4): "let g(z) be a nearest vertex of 𝒞, choosing ties by a fixed order of offsets."

**Issue.** The bound m/8 is conservative: m/4 follows by boundary counting, and the winding step ("Their winding numbers about zero sum to one, so one has nonzero winding") is not needed. At l. 171 the almost surely nearest vertex of the cluster 𝒞 can be replaced by a bounded horizontal run.

**In Lean.** The sharper count and the run are used (`AhlbergHoffman/R413/`).

**Status.** Notes; the source is conservative, not wrong.

### F9. R418, ll. 780–783, 1010–1016, 1097–1123, 1141–1156: alternative routes

**Printed.** Lemma `equal` (comparison via integer normal and frequency argument); Lemma `squeeze` (finite rational net, l. 1010–1016); Theorem `allrays` (order cut via comparison with G_q(0), prefix sandwich (`prefixsandwich`), monotone prefix stabilization, ll. 1097–1156).

**Issue.** No error. The formal route differs:

- `allrays`: an arbitrary ray is placed between reference rays via an accumulation direction and its support. For ρ ∈ ℚ the proof uses a side argument with G_{−ρ}(0); a pure end-order argument does not suffice there. Existence of the realizing ray uses compactness and closedness of the sector in the prefix topology.
- `squeeze`: explicit constants through a vertical shift, in place of the finite net.
- `equal`: needs only s → +∞ along rays in a frame, and uses measure preservation plus dominated convergence instead of a frequency argument.

**Status.** Notes (alternative routes).

### F10. R418 §8, ll. 1180, 1192, 1202–1209, 1172–1174, 1216–1217: small gaps

**Printed.**

- l. 1180: "a ray has only one asymptotic linear functional".
- l. 1192: "It is therefore directed in S_{ρ_u}" (with ll. 1190–1191: "has some supporting slope σ with σ(u) = μ(u)").
- ll. 1202–1209: "take a local limit h = (0, h₁, h₂, …) of the portions from zero toward u_k … Hence infinitely many vertices are ancestors of zero".

**Issue.** Three proof-level gaps, all closed in Lean.

1. The local-limit argument does not say that the h_j are distinct, which is needed to get infinitely many ancestors of zero. Replaced by a per-generation pigeonhole using injectivity of rays under positive weights.
2. Uniqueness of a ray's asymptotic functional is used without proof. It is proved from Lemma `rayb` and the disjointness of contact sectors under smoothness.
3. "An escaping path all of whose accumulation directions lie in a closed set is directed in it" is proved (`isDirectedIn_of_dir_subset`).

Also not needed in Lean: uniqueness of the support at u (ll. 1216–1217) and the `allrays` event in the fixed-functional clause (ll. 1172–1174).

**Status.** Proof-level, repaired; no statement affected.

---

## Part B. Deviations of the formal statements from the printed ones

All frozen statements live under [`../AhlbergHoffman/Statements/`](../AhlbergHoffman/Statements/) (definitions in the top folder, theorems in `Main/`). These are choices of reading, not errors in the sources.

| # | Printed | Frozen declaration | File |
|---|---|---|---|
| B1 | R418's sharper statements versus AH's wording | `no_disjoint_rays_no_bigeodesic`, `card_rays`, `all_rays_linear`, `realized_eq`, `unique_at_support`, `midpoint_problem` (roots); `ah_2_2`, `ah_2_4`, `ah_2_6` (AH wording) | `Main/*.lean` |
| B2 | `Dir(g)` | `dir`, `biDir` | `Dir.lean`, `BiDir.lean` |
| B3 | midpoint event | `midpoint_problem` | `Main/MidpointProblem.lean` |
| B4 | "P(E) = 1" | `∀ᵐ ω ∂P` in `ae_pos_and_existsUnique_geodesic`, `ah_2_4`, `all_rays_linear`, … | `Main/*.lean` |
| B5 | "P(E) = 0" | `ah_2_2`, `ah_2_6` | `Main/Ah22.lean`, `Main/Ah26.lean` |
| B6 | "direction of differentiability" | `ah_2_2` (hypothesis `hdiff`) | `Main/Ah22.lean` |
| B7 | the shape norm μ | `IsShapeNorm` + `exists_isShapeNorm`, `isShapeNorm_unique` | `IsShapeNorm.lean`, `Main/` |
| B8 | Busemann function B_g | `IsBusemann`, `BusemannLinearTo` | `IsBusemann.lean`, `BusemannLinearTo.lean` |
| B9 | carriers ℤ² and ℝ² | `Plane`, `PlaneNorm`, `grid`, `Edge`, `Config` | `Plane.lean`, `PlaneNorm.lean`, `Grid.lean`, `Edge.lean`, `Config.lean` |
| B10 | R418 conclusion (5) | `realized_eq`, `unique_at_support` | `Main/RealizedEq.lean`, `Main/UniqueAtSupport.lean` |
| B11 | joint statements | `ah_2_2`, `no_disjoint_rays_no_bigeodesic` | `Main/Ah22.lean`, `Main/NoDisjointRaysNoBigeodesic.lean` |
| B12 | assumption A1 | `AssumptionA1`, `IsIIDWeights` | `AssumptionA1.lean`, `IsIIDWeights.lean` |
| B13 | form of the proof bodies | all 13 frozen theorems | `Main/*.lean` |

### B1. R418's sharper roots and AH's wording

The roots of the development are R418's conclusions (1)–(5). They are sharper than the printed theorems in three ways: (2) holds in every fixed direction `u` with no differentiability hypothesis (`no_disjoint_rays_no_bigeodesic`), where AH 2.2 assumes a direction of differentiability; (3) gives continuum many rays at **every** root `x` almost surely (`card_rays`), where AH 2.4 says only that the cardinality of the set of rays from 0 is almost surely constant; (4) and (5) are stated at the origin with the Busemann and contact-arc clauses of R418. AH's exact wordings are also frozen and proved: `ah_2_2` (Theorem 2.2, (a) and (b) together, hypothesis `DifferentiableAt ℝ μ u`), `ah_2_4` (Theorem 2.4: `∃ κ, ∀ᵐ ω, Cardinal.mk (rays ω 0) = κ`), `ah_2_6` (Theorem 2.6). Theorem 2.1 is `midpoint_problem` and Theorem 2.5 is `all_rays_linear`, which is stated exactly as AH wrote it. Files: `Main/`.

### B2. `Dir(g)` as accumulation along the path

AH: "the set of limit points of the set {v/|v| : v ∈ g}". Lean reads this as accumulation along the path: `dir g = {u | ‖u‖ = 1 ∧ MapClusterPt u atTop (fun k => unitDir (g k))}` (`Dir.lean`). For a bi-infinite path, `biDir g` uses the cofinite filter on ℤ (`BiDir.lean`). The set of limit points of the vertex set and the set of accumulation points along the path can differ in general, so the choice matters for the statements; accumulation along the path is the one that matches the intended meaning (the arc of directions along which the path escapes).

### B3. The midpoint event

AH: `0 ∈ Geo(u_k, v_k)`, where `Geo` is the unique geodesic when it exists. Lean: the event "some geodesic walk from `u k` to `v k` visits `0`", i.e. `∃ p : grid.Walk (u k) (v k), IsGeodesic ω p ∧ 0 ∈ p.support`. This event contains AH's event, and the two agree on the almost sure event on which all weights are positive and geodesics are unique (`ae_pos_and_existsUnique_geodesic`). The sequences are assumed `Tendsto u atTop cofinite`, i.e. |u_k| → ∞ (`Main/MidpointProblem.lean`).

### B4. "P(E) = 1" as `∀ᵐ`

AH completes the σ-algebra with respect to P. Lean writes the statement as `∀ᵐ ω ∂P, E ω`, i.e. the complement of `E` has outer measure zero. This is the same statement when `E` is measurable for the completion, and it avoids asking whether `E` is measurable for the product σ-algebra.

### B5. "P(E) = 0" via outer measure

Statements about probability 0 are written `P {ω | E ω} = 0` with `P` the measure on `Config`, so that Lean's `Measure` is the outer measure on non-measurable sets (`Main/Ah22.lean`, `Main/Ah26.lean`). Equivalent to `∀ᵐ ω ∂P, ¬ E ω`. The roots `no_disjoint_rays_no_bigeodesic` and `unique_at_support` use `∀ᵐ` directly.

### B6. Direction of differentiability

AH assumes `u ∈ S¹` is a direction of differentiability of ∂B. Lean: `‖u‖ = 1` and `DifferentiableAt ℝ μ.1 u` for the norm μ with `IsShapeNorm P μ`. The root `no_disjoint_rays_no_bigeodesic` removes the hypothesis; `differentiableAt_shapeNorm` proves it at every nonzero point under A1.

### B7. The shape norm as a predicate with companions

AH: "it is well known that B can be expressed as {μ ≤ 1} for some norm μ". Lean does not fix μ by a definition. `IsShapeNorm P μ` says that almost surely T(0, z) = μ(z) + o(|z|) (`IsShapeNorm.lean`), and the companion theorems `exists_isShapeNorm` and `isShapeNorm_unique` give existence and uniqueness. All theorems that use μ take `hμ : IsShapeNorm P μ`. `PlaneNorm` is a seminorm on ℝ² that vanishes only at 0.

### B8. Busemann functions as predicates

AH defines B_g(x, y) as a limit whose existence it attributes to Hoffman (2005). Lean takes `IsBusemann ω g B` (the limit exists for all x, y and equals B x y) and `BusemannLinearTo ω g ρ` (`∃ B, IsBusemann ω g B ∧ |B 0 y − ρ(y)|/|y| → 0`), so no junk value is hidden. Existence is a theorem used inside the proofs (R418 Lemma `rayb`), not a hypothesis. AH's `limsup … = 0` is stated as a limit along `cofinite`.

### B9. Carriers

Vertices are `ℤ × ℤ`; the plane is `Plane = EuclideanSpace ℝ (Fin 2)` with the Euclidean norm; `toPlane` embeds vertices and `unitDir z = z/|z|`. Edges are the edge set of the nearest-neighbour graph `grid`; configurations are `Config = Edge → ℝ≥0`; paths are walks in `grid`, and rays are `ℕ → ℤ × ℤ` with `IsRay`. Passage time is an infimum over walks in `ℝ≥0`; `IsGeodesic` selects minimizing walks. Ordinary Lean conventions (for example total functions) are not relied on in any statement: the only divisions are by `‖toPlane z‖` (in `IsShapeNorm`, `BusemannLinearTo` and `unitDir`); the first two are limits along `cofinite`, where it is positive, and `unitDir`/`dir g` use the value 0 only at z = 0, which a ray visits at most once.

### B10. The split of R418 (5)

R418 states conclusion (5) as one theorem. It is frozen as two independent declarations, `realized_eq` (almost surely the realized set equals the set of supporting functionals) and `unique_at_support` (for each fixed supporting functional, almost surely at most one ray at 0 has Busemann function linear to it). They share no constant or witness. AH Theorem 2.6 (`ah_2_6`) combines them in AH's own form with a closed set `C`.

### B11. Joint declarations

AH Theorem 2.2 (a) and (b), and R418 (2), are each one declaration with a conjunction, not two.

### B12. Assumption A1 as formalized

`AssumptionA1 P`: there is a probability law `F` on ℝ≥0 with the coordinates of `ω` independent with law `F` (`IsIIDWeights`), `F {x} = 0` for all x (continuity), and the minimum of the weights of the four edges at the origin has finite second moment, computed in `ℝ≥0∞`. Weights are finite and nonnegative.

### B13. Form of the proof bodies of the frozen theorems

The frozen theorems and their one-line proofs are described in [LEAN-STATEMENTS.md](LEAN-STATEMENTS.md#how-the-statements-were-fixed). Each frozen theorem binds its hypotheses before the colon, so its body is `by exact <provider> <the anchor's own binders>`, written over at most three lines. This is the only change to the anchor files after freezing; the statement text is untouched. The checker `scripts/check_frozen_anchors.py` accepts this form, and still rejects any `sorry` or `admit` elsewhere.

---

## How the formal route differs from the sources

The development follows R418 for the five conclusions and R413 for the C^1 limit shape; AH supplies definitions and statements only. Differences of route are in findings F1–F10. In addition, every textbook input (Birkhoff, Kingman, BK inequality, the shape theorem, planar separation, mass transport, universal measurability of analytic sets) is proved in the development from Mathlib, not quoted.

## Out of scope

This record covers the A1 development. Assumption A2, and the other developments that follow the manuscripts pinned in [`../sources`](../sources), are not covered here.
