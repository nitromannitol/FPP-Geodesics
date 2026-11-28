# Errata and deviations

This record lists where the Lean development differs from the printed sources. It has three parts.

- **Part A: findings against the proof sources.** Places where one of the two pinned proofs (R418, R413), or occasionally the Ahlberg–Hoffman (AH) paper, is ambiguous, incomplete, uses an unneeded assumption, or is simply not the route taken in Lean. A finding is called an *erratum* only if a printed assertion is false. None of the ten findings meets that bar. Each is a wording problem, an unstated step, or a different route, and each was handled inside a proof. **No finding changes any frozen statement, and none affects a stated theorem.**
- **Part B: deviations of the formal statements from the printed ones.** These are readings and conventions, not errors.
- **Part C: findings against earlier versions of the paper.** Places where a statement or a proof step of the four separate papers from which the [paper](../papers/simplified/Combined/paper.pdf) of this release was assembled, and which the Lean proofs follow, was false as printed, unusable as printed, or needed an unstated step. One entry (G9) is an erratum; the printed theorems survive, and **no finding changes any frozen statement.**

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
| Earlier versions, Part I (independent weights) | 0 | 1 (G1) | |
| Earlier versions, Parts II–III (stationary weights) | 0 | 6 (G2–G7) | |
| Earlier versions, Part IV (bigeodesics) | 0 | 1 (G8) | |
| Earlier versions, Part V (strict convexity) | 1 (G9) | 1 (G10) | |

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

The frozen theorems and their one-line proofs are described in [LEAN-STATEMENTS.md](LEAN-STATEMENTS.md#how-the-statements-were-fixed). Each frozen theorem binds its hypotheses before the colon, so its body is `by exact <provider> <the anchor's own binders>`, written over at most three lines. The statement text is untouched. Author-approved changes later updated the imports of the proofs, and author-approved edits of the comments in the statement files (eleven docstrings of the A1 statement files, and in this release the comments of all 50 statement files) re-pinned their prefix hashes only. The checker `scripts/check_frozen_anchors.py` accepts this form, and still rejects any `sorry` or `admit` elsewhere.

---

## Part C. Findings against earlier versions of the paper

This part lists places where a statement or a proof step of the four separate papers from which the paper was assembled (Part I: independent weights; Parts II and III: stationary weights; Part IV: bigeodesics under stationary weights; Part V: strict convexity) was false as printed, was unusable as printed (a missing event or hypothesis, an ambiguous term), or needed an unstated step or a repair, while the printed theorem survives. Printed numbers are those of the paper; "old lines" (L72 and so on) are line numbers of those separate papers as they stood when the Lean statements were checked against them, at commit 8e78bb2f of this repository's history. Quotations are verbatim LaTeX from those separate papers. A finding is called an *erratum* only if a printed assertion is false as printed; the others are *findings*. Each entry also says whether the revised papers still contain the problem.

**No finding changes a frozen statement.** Several frozen statements are stronger than what the printed papers state or derive (entries G3 to G6); the Lean proofs supply the missing arguments.

Counting convention: one entry per finding. There is one erratum (G9) and nine findings (G1 to G8 and G10). All ten entries are repaired in the paper of this release.

The findings were made by AI agents; no person has checked them.

---

### G1. Independent weights, Part I, Section 2 and (1.2) (old lines L72-L73): "the" shape norm is not shown to be determined by (1.2)

**Printed.** "The shape theorem gives a deterministic lattice-symmetric norm, constants $0 < \alpha\leq\beta$, and, simultaneously at every fixed root," followed by the display "\alpha|v|\leq\mu(v)\leq\beta|v|,\qquad T(x,x+z)=\mu(z)+o(|z|).\tag{1.2}".

**Issue.** The paper's $\mu$ is the time constant, the norm given by the shape theorem. The paper does not say that this is the only norm satisfying the asymptotic in (1.2); it does not need to, but the formal statements take an arbitrary norm $\mu$ with $T(0,z)=\mu(z)+o(|z|)$ almost surely, and matching them with the paper needs this uniqueness. It is elementary and needs neither independence nor symmetry: on the intersection of the two full events both norms equal $\lim_n T(0,nq)/n$ at every nonzero lattice vector $q$, hence they agree on lattice points, on $\mathbb Q^2$ by homogeneity and on $\mathbb R^2$ by continuity. Likewise the lattice symmetry, which the paper takes from the shape theorem, must be checked for the given norm; it follows because the i.i.d. law is invariant under the lattice symmetries. Nothing printed is affected.

**In Lean.** The frozen theorem `AhlbergHoffman.isShapeNorm_unique` (hypotheses: a probability measure and two norms satisfying `IsShapeNorm`, with no assumption A1 and no symmetry) is proved by `AhlbergHoffman.Shape.isShapeNorm_unique`, with exactly the argument above. All theorems about the time constant take an arbitrary `μ` with `hμ : IsShapeNorm P μ`. Where a property of the canonical norm is used, it is proved for the given norm: `AhlbergHoffman.Ordinary.shapeNorm_swap_and_reflect` shows invariance under the coordinate swap and the reflection of the first coordinate for i.i.d. weights. No frozen statement is affected.

**Status.** Finding (an unstated fact needed to match the formal statements with the paper, not a gap in the printed argument). Repaired in the revised paper, which adds after (1.2): "The norm in (1.2) is determined by the asymptotic at one root, without using independence: if two norms satisfy it, then on the intersection of the two full events both equal $\lim_n T(0,nq)/n$ at every nonzero $q\in\mathbb Z^2$, hence they agree on $\mathbb Q^2$ by homogeneity and on $\mathbb R^2$ by continuity." The paper of this release contains the same sentence. The lattice symmetry is still taken from the shape theorem without comment (it is immediate).

---

### G2. Stationary weights and bigeodesics, Part II, Lemma 2.3 (old lines L225-L229 of the stationary-weights paper and L188-L193 of the bigeodesics paper): the lemma needs its event, and the tight walk must be simple

**Printed.** Bigeodesics paper (old L189): "Suppose an end $g$ has a representative from every vertex. At $x$ its only $B_g$-tight step is the first step of its representative. Every ray from $x$ in a different end has strictly positive cost minus $B_g$ on some finite prefix." Stationary-weights paper (old L226): "Suppose an end has coalescing representatives $H(x)$ at every root. Every dominated additive field $b$ calibrating these rays equals their common Busemann function $B_H$. Its only tight step at $x$ is the first step of $H(x)$." The proof in the bigeodesics paper says (old L192): "Additivity gives the full distance for this walk, so finite uniqueness fixes its first step at $x$." and that in the stationary-weights paper (old L229): "that edge followed by $H(y)$ to a downstream merger is minimizing. Finite uniqueness identifies its first step with the first step of $H(x)$."

**Issue.** Busemann functions of rays are defined only on the event $\Omega_{\mathrm{metric}}$ of Lemma 2.1 (old L73 of the bigeodesics paper: "For a ray $g=(v_0,v_1,\dots)$ on the positive proper metric event $\Omega_{\mathrm{metric}}$"), but the lemma does not say that it is a statement on that event. If the formula for $B_g$ is applied off that event, the statement is false: for the configuration with all weights zero, $T\equiv 0$, every horizontal ray $g$ has $B_g\equiv0$, and every nearest-neighbour step at every vertex is $B_g$-tight, so the tight step is not unique. Second, the proofs apply uniqueness of finite geodesics to the walk formed by the tight edge followed by the representative from $y$. Uniqueness of finite geodesics is a statement about simple minimizing paths, so one needs this walk to be simple; it is, because all weights are positive on $\Omega_{\mathrm{metric}}$ and a repeated vertex would add a loop of positive cost. This is not said. The result is correct on $\Omega_{\mathrm{metric}}$, which has full probability under A2.

**In Lean.** `AhlbergHoffman.A2.Faces.calibration_merger` is stated on a configuration `ω` with the hypothesis `IsMetricConfig ω`, and `AhlbergHoffman.A2.ae_isMetricConfig` shows that this holds almost surely under A2. Every use of the lemma in the proofs of the bigeodesic theorem and of the stationary-weights theorems is on that event. No frozen statement is affected.

**Status.** Finding (the event is implicit: $B_g$ is defined only on $\Omega_{\mathrm{metric}}$). Repaired in the revised paper on bigeodesics: "On $\Omega_{\mathrm{metric}}$, suppose an end $g$ has a representative from every vertex." and "All weights are positive on $\Omega_{\mathrm{metric}}$, so the walk is simple, and finite uniqueness fixes its first step at $x$." Repaired in the paper of this release: "On $\Omega_{\mathrm{metric}}$, let $H(x)$ \textup{(}$x\in\Z^2$\textup{)} be the representatives of a represented end." with the same sentence on simplicity in the proof. Still present in the revised separate paper on stationary weights, whose Lemma 2.3 and its proof keep the original wording.

---

### G3. Stationary weights, Part III, Lemma 3.1 and Section 5.3 (old lines L339, L344, L510): the sign of the correspondence between the planar and the dual circular order is never fixed

**Printed.** Old L339: "Their circular orders in the plane and on the dual boundary agree up to a common reversal. For countably many prescribed covariant families on a full event, the orientation of every reference triple is deterministic almost surely." Old L344: "A triple's orientation is a Borel last-exit test. Translating covariant coalescing families preserves it, so full-group ergodicity makes the sign constant almost surely." Old L510: "The opposite-pair test of Lemma~\ref{lem:quad} gives the same physical side. The open arc between $G_c,G_d$ away from $G_q$ is therefore empty at all roots. This is the gap conclusion for the realized set."

**Issue.** The lemma gives agreement of the two circular orders up to a common reversal and shows that the sign is deterministic, but nothing shows that the sign is positive, that is, that three ends are in counterclockwise planar order exactly when their slopes are in counterclockwise order on the dual circle. Every test used (opposite pairs of four ends) is unchanged if one of the two circular orders is reversed. In Section 5.3 this proves that the arc between $G_c$ and $G_d$ away from $G_q$ is empty, which is correct as printed, but not that this arc is the counterclockwise arc from $G_c$ to $G_d$; the other arc contains $G_q$. Statements phrased with counterclockwise orders or counterclockwise end intervals of gaps need the sign. No printed theorem (2.1, 2.2, 2.4, 2.5, 2.6) is affected. The sign is obtained from the face-area identity (Part II, (5.3)). Let $A$ be the event that the ends of three canonical families with distinct extreme slopes $r_a,r_b,r_d$ are in counterclockwise planar order $a,b,d$. On $A$, summing (5.3) over the unit faces of $[0,N]^2$ gives a nonnegative integral over the perimeter. Each potential is $r_i(x)+o(N)$ uniformly on the perimeter, so this integral equals the corresponding integral of the linear potentials up to $o(N^2)$, and the latter is $N^2\det(n_b-n_a,n_d-n_a)$, where $n_i$ represents $r_i$. Hence if $A$ has positive probability, the determinant is nonnegative, hence positive, since three distinct extreme points are not collinear; that is, $r_a,r_b,r_d$ are in counterclockwise order. Since $A$ has probability $0$ or $1$ by ergodicity, this fixes the sign.

**In Lean.** The frozen theorems `AhlbergHoffman.A2.canonicalFamily_cyclic_order` (`EndsCCW ↔ SlopeCCW`) and `AhlbergHoffman.A2.gap_end_intervals_empty` use the oriented notions. They are proved through `AhlbergHoffman.A2.Prescribed.cyclic_order_extreme` and `AhlbergHoffman.A2.Prescribed.gap_end_intervals_empty_extreme`; the sign comes from `AhlbergHoffman.A2.Prescribed.ae_endsCCW_or_ae_not_endsCCW` (constancy by ergodicity), `AhlbergHoffman.A2.Prescribed.det_nonneg_of_ae_endsCCW` (the face-area sum), `AhlbergHoffman.A2.Faces.sum_perimeter_affine_eq`, `AhlbergHoffman.A2.Faces.abs_loopIntegral_sub_polygon_le` (the $o(N^2)$ error estimate) and `AhlbergHoffman.A2.Prescribed.slopeCCW_of_det_nonneg`. The unsigned statement is `AhlbergHoffman.A2.Faces.quad_orientation`. No frozen statement is affected.

**Status.** Finding. Repaired in the revised paper, which adds Lemma 3.2 (Orientation): "Let $G_a,G_b,G_d$ be covariant coalescing families whose Busemann functions are linear to distinct extreme points $r_a,r_b,r_d$ of the dual ball. Then, almost surely, their ends are in counterclockwise planar order $a,b,d$ if and only if $r_a,r_b,r_d$ are in counterclockwise order on $\Sdual$." (combined wording), proves it by the argument above, and rewrites Section 5.3 with Lemma 5.2: "For an arbitrary version $G_c$ at each point $c$ of each gap of $\mathcal D$, almost surely the open end interval of every gap is empty at every root."

---

### G4. Stationary weights, Part III, Section 4.3 (old lines L450-L460): the limit of families is taken only along specially chosen sequences

**Printed.** Old L454: "Take a deterministic subsequence on which the forms are constant, or distinct and in monotone order along a dual arc approaching $r$." and "Lemma~\ref{lem:quad} puts each finite initial list of the $H_i$ in this order or its reversal." Old L460: "At each fixed pair their prefixes eventually agree through a common merger of the limit rays, so $B_{H_i}(x,y)=B(x,y)$ eventually."

**Issue.** The construction at a corner is carried out for the smooth approximations $u_i\to u$ chosen at old L452, with $H_i$ the corresponding smooth families and $r$ one endpoint of the corner segment. The text does not state, or prove, the limit for an arbitrary deterministic monotone sequence of slopes in the realized set with arbitrary versions of the canonical families at the sequence and at the limit. Uniqueness at each slope (Section 5.2) gives no continuity in the slope. No printed theorem is affected. The extension needs these steps: remove repeats (or treat eventual constancy separately); by Lemma 3.1 each finite list is in the planar order of the slopes or in its reversal, so the variation bound holds; the dominated additive covariant limit $B$ has deterministic mean equal to the limit slope; for each family choose a deterministic ordinary terminal whose finite prescription and pair differences on a growing box agree with it with probability at least $1-2^{-i}$ (available from the smooth construction and, for non-exposed extreme slopes, from the terminal lists at the corner endpoints); the collection lemma for a prescribed deterministic terminal sequence then gives a coalescing tight-step family for $B$; every prefix limit of the original families is $B$-calibrated, hence equals it; prefix convergence through a common merger gives eventually exact equality at each pair; finally use prescribed-slope uniqueness for the given version at the limit.

**In Lean.** The frozen theorem `AhlbergHoffman.A2.canonicalFamily_monotone_limit` quantifies over an arbitrary monotone sequence of slopes and arbitrary versions. It is proved through `AhlbergHoffman.A2.Prescribed.monotone_limit_extreme`, with `AhlbergHoffman.A2.Prescribed.ae_summable_busemann_diff_of_monotone` (the variation bound for arbitrary monotone sequences), `AhlbergHoffman.A2.Prescribed.exists_limit_busemann_field` and `AhlbergHoffman.A2.Prescribed.exists_coalescingFamily_of_monotone_slopes`. No frozen statement is affected.

**Status.** Finding (the printed argument covers only the special sequences). Repaired in the revised paper, which adds Lemma 5.4 (Monotone limits): "Let $s_n\in\mathcal D$ be monotone toward $r$ with $s_n\to r$. Then $r\in\mathcal D$. For arbitrary versions $H_n$ of slope $s_n$ and $G$ of slope $r$, almost surely $H_n(x)\to G(x)$ in prefixes at every root $x$, and for every $x,y$ we have $B_{H_n}(x,y)=B_G(x,y)$ for all large $n$." with the proof above.

---

### G5. Stationary weights, Part III, Section 4.4 (old lines L467-L491): no statement about intersections of a geodesic with its chord or its line

**Printed.** Old L491: "This proves \textbf{2.1} for both deterministic escaping sequences at arbitrary relative rates." The section proves midpoint decay at fixed additive excess, (4.3) at old L486-L490, uniformly over endpoints of norm at least $R$, and then turns to slopes.

**Issue.** Four consequences about the number of vertices of $\G(0,v)$ on the chord $[0,v]$ and on the line $\mathbb Rv$ are neither stated nor derived, although they follow from (4.3) in a page and were formalized: the expected number on the chord is $o(|v|)$; the same for the part of the line inside $K_{M|v|}$, for fixed $M$; the number on the whole line is $o(|v|)$ in probability; and, if all weights are at least some $a_0>0$, also in expectation. The derivation is as follows. For a deterministic collinear site $z$, stationarity turns the probability that $\G(0,v)$ visits $z$ into a midpoint probability for the endpoints $-z$ and $v-z$. A line meets a square of radius $M|v|$ in $O_M(|v|+1)$ lattice sites, uniformly in the slope, and at most $O(R+1)$ of them are within $R$ of an endpoint; summing the visit probabilities of the others gives a bound $O_M(|v|)\,p(R)+O(R+1)$ with $p(R)$ the uniform midpoint bound, and one lets $|v|\to\infty$ and then $R\to\infty$. For the whole line, the shape theorem and positivity confine $\G(0,v)$ to $K_{M|v|}$ with probability tending to one for a deterministic $M$, and Markov's inequality gives convergence in probability without any lower bound on the weights. Under $\omega_e\ge a_0$ the number of visited sites is at most $1+T(0,v)/a_0$; a coordinate path and the $L^p$ bound on the weights give a uniform $L^p$ bound on this number divided by $|v|$, hence uniform integrability, and convergence in probability then gives convergence in expectation. No printed statement is affected.

**In Lean.** The frozen theorems `AhlbergHoffman.A2.geodesic_chord_intersection`, `AhlbergHoffman.A2.geodesic_line_window_intersection`, `AhlbergHoffman.A2.geodesic_line_intersection_tendsto_probability` and `AhlbergHoffman.A2.geodesic_line_intersection_of_lowerBound` (the last with the hypothesis `P(ω_e ≥ a₀) = 1`) are derived from the uniform midpoint estimate `AhlbergHoffman.A2.midpoint_decay` by this argument. No frozen statement is affected.

**Status.** Finding (an omitted derivation). Repaired in the revised paper, which adds Corollary 4.2, with the items (i) "$\Ee N(v,[0,v])=o(|v|)$", (ii) "$\Ee N(v,\Lambda_v^M)=o(|v|)$ for every fixed real $M$", (iii) "$\Pp(N(v,\Lambda_v) > \epsilon|v|)\to0$ for every $\epsilon>0$" and (iv) "if in addition there is $a_0>0$ with $\Pp(\omega_e\geq a_0)=1$ for every $e\in E$, then $\Ee N(v,\Lambda_v)=o(|v|)$", where $N(v,L)$ is the number of vertices of $\G(0,v)$ in $L$, $\Lambda_v=\Z^2\cap\R v$ and $\Lambda_v^M=\{z\in\Lambda_v:\|z\|_\infty\leq M|v|\}$; the proof is the one above.

---

### G6. Stationary weights, Part III, Sections 5.1 and 5.2 (old lines L500-L505): consequences for arbitrary coalescing families are left implicit

**Printed.** Old L500: "Thus $\Cset_x=D=E_*$ at all roots on this event." Old L503: "In particular every two prescribed covariant coalescing families with this slope agree there." Old L505: "Hence every root has exactly $|D|$ rays on one event in either case."

**Issue.** The printed text identifies the set of slopes of rays with the set $E_*$ of extreme points of the dual ball and proves uniqueness among the prescribed families. Three bridges to statements about arbitrary translation-covariant coalescing families are not written, although each follows from printed ingredients. (a) Every such family is the canonical family of a slope in $E_*$, so that the set of slopes of coalescing families equals $E_*$ (and is therefore compact and invariant under the lattice symmetries): Lemma 2.2 makes the Busemann function of a family linear to a deterministic form, and the classification at old L498-L500 places the form in $E_*$. (b) The direction set of such a family is deterministic: the random direction set is compact, connected and translation invariant by covariance and coalescence, and full-group ergodicity applied to a countable determining family of compact-set tests makes it deterministic. (c) The number of rays at a root is $4m$ for some $m\ge1$, or $\aleph_0$, or $2^{\aleph_0}$: if $E_*$ is finite, the quarter turn acts freely on it, so $|E_*|=4m$. No printed statement is affected.

**In Lean.** `AhlbergHoffman.A2.Prescribed.slopeSet_eq_extremeSlopes` (the set `slopeSet P` of slopes of canonical families equals the extreme slopes), `AhlbergHoffman.A2.Prescribed.isCoalescingFamily_isCanonical`, `AhlbergHoffman.A2.Prescribed.isCoalescingFamily_dir_deterministic` and `AhlbergHoffman.A2.Prescribed.card_extremeSlopes_of_finite` supply these steps. They are used for the frozen theorems `AhlbergHoffman.A2.slopeSet_subset_isCompact_symmetric`, `AhlbergHoffman.A2.coalescingFamily_slope_bijection` and `AhlbergHoffman.A2.exists_card_rays_eq`. No frozen statement is affected.

**Status.** Finding (implicit bridges). Repaired in the revised paper, which adds Lemma 5.1: "Every covariant coalescing family $G$ is a version of the canonical family of some $r\in\mathcal D$. Two versions of slope $r$ agree at all sites almost surely. For a version of slope $r$, almost surely every ray $G(x)$ has $\Dir(G(x))\subseteq S_r$, all ancestor sets are finite, and $\Dir(G(x))=K$ at every $x$, for a deterministic nonempty compact connected $K\subseteq S_r$." (with $\mathcal D=E_*=D$ in part (i)) and Corollary 5.5: "There is a deterministic $\kappa\in\{4m:m\geq1\}\cup\{\aleph_0,2^{\aleph_0}\}$ such that almost surely every root has exactly $\kappa$ rays."

---

### G7. Stationary weights, Part III, Section 5.5 (old line L545): "every step" should be "any step" in the proof of (5.4)

**Printed.** Old L545: "If every step before the visit differs from the $j$-successor there, the last such step followed by the remaining $j$-segment gives one of the listed suffixes." It is used to conclude (old L547-L552, now (5.4)) that a walk of excess at most $\kappa$ that visits $w$ has, up to that visit, exactly the word of the segment to $w$ of $G_{j(w,z)}(s)$.

**Issue.** The negation of the conclusion is that some step before the visit differs from the $j$-successor, not that every step does. The printed sentence therefore treats only walks none of whose steps follows the family. A walk that follows the family, leaves it once and returns is not covered. The repair is to read "any": if some step differs, take the last differing step; every later step follows the family, so the remaining segment is a $j$-segment from a vertex of $A_j(w)$ and the walk ends in one of the listed paths, whose excess exceeds $\kappa$. The statement (5.4) is correct.

**In Lean.** No declaration formalizes (5.4) or the interior and exterior ancestor consequences stated after it (old L555); in the printed paper (5.4) is cited only in the paragraph that follows it (old L555) and that subsection is not cited elsewhere, and the Lean proofs of the stationary-weights theorems and of the bigeodesic theorem do not use this paragraph. No frozen statement is affected.

**Status.** Finding (wording of a proof step). Repaired in the revised paper: "If any step before the visit differs from the $j$-successor there, the last such step followed by the remaining $j$-segment gives one of the listed suffixes." The paper of this release reads "If some step before the visit differs from the $j$-successor there, the last such step followed by the remaining $j$-segment gives one of the listed suffixes."

---

### G8. Bigeodesics, Part IV, Section 4 (old line L345): no line supplies all three ends

**Printed.** Old L345: "Suppose three distinct selected ends belong to one of the groups in Section~\ref{sec:brackets}. Take as exterior end $E$ the opposite arm on the selected line supplying every one of the three."

**Issue.** A selected line is a two-sided infinite path and has two ends, so no line supplies three distinct ends, and nothing in Section 3 produces a common line. The argument needs only one line: take a selected line that supplies any one of the three ends and let $E$ be its opposite end. By the argument at old L320 (Part IV, Section 3) the accumulation directions of the opposite arm of the line supplying a given end lie outside the cone $C$, which contains the directions of the three ends, so $E$ is distinct from all three. The relabeling $a,b,c,E$ in circular order and the rest of the construction are unchanged. The result survives.

**In Lean.** `AhlbergHoffman.A2.EndBoundary.dir_oppositeArm_disjoint_cone` (the accumulation directions of the opposite arm of a selected line lie outside the cone), `AhlbergHoffman.A2.EndBoundary.exists_faceSup_pos_of_arms_in_cone` (the hypothesis is that one of the three ends is an arm of a selected line) and `AhlbergHoffman.A2.Faces.exists_ccw_labeling_with_exterior`. No frozen statement is affected.

**Status.** Finding (an ill-formed sentence). Repaired in the revised paper: "Choose a selected line supplying any one of the three ends, and let $E$ be its opposite end. The directions of the three ends lie inside the cone $C$ above, and by Section~\ref{sec:brackets} the accumulation directions of $E$ lie outside it, so $E$ is distinct from the three ends." The combined paper has the same repair.

---

### G9. Strict convexity, Part V, Section 3.2 (old line L283): the expected covering defect cannot be bounded by the number of periods selected after observing the road

**Printed.** Old L283: "Every complete period has nonnegative mean excess by \eqref{eq:fb-period-identity}. On every forward subinterval the nonnegative defect is bounded by the sum of the defects on its covering periods, also for intervals selected after observing the road. Their expected sum is at most their number times $\beta$."

**Issue.** The pathwise bound is correct. The last sentence, read for intervals selected after observing the road, is not: for a fixed list of periods the expected sum of their defects is at most the number of periods times the mean of one period by linearity, but this fails for a list selected from the sample. Example: $D(\gamma)\geq\tau(\gamma)-T(x,y)$ for a walk $\gamma$ from $x$ to $y$, since the potential increments are bounded by passage times. Take a deterministic periodic staircase road; it is admissible. If the weight law is unbounded, the defects of $N$ widely separated periods are bounded below by independent copies of $\omega_e-T_e$, where $T_e$ is the cost of a fixed three-step detour around an edge $e$ of the period, and this lower bound is unbounded. The subinterval consisting of the single period with the largest defect then has expected defect at least $\mathbb E\max_{i\leq N}(\omega_{e_i}-T_{e_i})$, which tends to infinity with $N$. Yet it has one covering period, and "their number times $\beta$" is $\beta$. The correct statement is for a deterministic set of covering periods, and then, because the pathwise bound holds simultaneously for all subintervals, the supremum over all subintervals inside that window is controlled. The later uses take the covering window deterministically, for example old L314 ("the sum of the complete-period defects in a deterministic parameter window") and old L407 ("All covering periods and anchor pairs here belong to a finite list fixed before the occurrences are selected."), so nothing downstream changes.

**In Lean.** `AhlbergHoffman.Strict.Improvement.coveringDefect_pathwise` (almost surely, for every walk, every pair of integer levels and every subinterval between them, the defect is nonnegative and at most the sum of the period defects between the levels), `AhlbergHoffman.Strict.Improvement.copyPeriodDefect_mean` (the mean defect of one period equals its mean excess) and `AhlbergHoffman.Strict.Improvement.coveringDefect_mean` (for a deterministic window of $M=i_1-i_0$ periods, the integral of the supremum of the defects of all subintervals of the window is at most $M(\beta-1)$ with $\beta=1+\beta_{\rm act}$, hence at most $M\beta$). No frozen statement is affected.

**Status.** Erratum (the sentence is false in general for sample-dependent selections; it is true for a deterministic list of periods). Repaired in the revised paper: "For a deterministic set of $M$ covering periods, the expected sum of their defects is at most $M\beta$; this bounds all selected subintervals inside that covering window simultaneously." (The paper of this release: "For a deterministic set of $M$ covering periods, the expected sum of their defects is at most $M\beta$; this bound covers all selected subintervals inside that covering window simultaneously.")

---

### G10. Strict convexity, Part V, Proposition 3.4 and Sections 3.2, 3.3, 7, 8.1, 8.3, 9.1, 9.2 (old lines L240, L289, L296, L581, L722, L825, L1145, L1180): "the initial direction neighborhoods" are never defined

**Printed.** Old L289 (Proposition 3.4): "There is a deterministic nondecreasing sequence $f(n)\geq1$ with $f(n)=o(n)$ such that for fixed rational $v,w,s$ as above there are admissible pairs with $\beta\leq C_s f(n)$ on all sufficiently large multiples of a fixed integer. The same sequence works in the initial direction neighborhoods." Old L296: "The number of patches can be chosen uniformly on the initial neighborhoods at fixed $s$." Old L581: "It is uniform in the initial direction neighborhoods." Old L825: "All square and wall bounds are now fixed throughout the initial direction neighborhoods." Old L1180: "It can be fixed throughout the initial direction neighborhoods, before $s$ and the cutoffs." The only earlier mention of neighborhoods is old L240: "restrict the neighborhoods of its endpoints once".

**Issue.** The phrase is used to assert that the sequence $f$ of Proposition 3.4, the locality radius, the square and wall bounds, the perimeter period bound and the area bound (old L240, L289, L296, L581, L722, L825, L1145, L1180) are uniform over a family of road directions, but the family is never introduced: it is not said which directions it contains, how it depends on the face and on $s$, or in which order the neighborhood, the structural constants and the final directions are chosen. The final step needs this order: old L1322 first fixes the structural constants and the scale $s$ and only then says "choose the rational directions within both final tolerances". Read literally, Proposition 3.4 asserts one sequence $f$ for all admissible rational $v,w,s$ in a neighborhood that is not specified. What the proofs use is weaker: for each fixed geometry an $o(n)$ bound on $\beta$, and constants fixed (depending on the face and on $s$) before the final directions are selected from smaller neighborhoods of the endpoints of the face. The proof of Theorem 1.1 is unaffected.

**In Lean.** The neighborhoods are made explicit as `AhlbergHoffman.Strict.Improvement.NearFaceEndpoints δ g` (the frame vectors of the geometry `g` lie within $\delta$ of the two endpoints of the face, in either order). Proposition 3.4 is `AhlbergHoffman.Strict.Improvement.initialization`, with a bound $B$ for each road geometry, $B(n)/n\to0$; Proposition 9.1 is `AhlbergHoffman.Strict.Improvement.improvement`, which accepts any such per-geometry bound. Constants that the printed text calls uniform are stated with the quantifier prefix: there is $\delta_0>0$ (depending only on the face), then the scale and the constants, then for all geometries in the $\delta_0$-neighborhood; for instance in `AhlbergHoffman.Strict.Improvement.accounting`. The frozen theorem `AhlbergHoffman.Strict.strictConvex_shapeNorm` and the other frozen statements do not mention these objects and are unaffected.

**Status.** Finding (ambiguity). Repaired in Part V of the paper of this release, which adds after the coordinate comparison: "Fix once a number $\delta_0>0$, depending only on the face, such that $v$ and $w$ are linearly independent whenever one lies within Euclidean distance $\delta_0$ of $a$ and the other within $\delta_0$ of $b$. The \textbf{initial direction neighborhoods} are the closed $\delta_0$-balls about $a$ and $b$, and from now on $v$ lies in one of them and $w$ in the other." Proposition 3.4 now ends "The sequence $f$ and the constant $C_s$ are uniform in the initial direction neighborhoods." The Lean form of Proposition 3.4, `AhlbergHoffman.Strict.Improvement.initialization`, gives a bound for each road geometry, which is weaker than this uniform statement; the Lean proof of the contraction needs only the per-geometry bound, so no frozen statement is affected.

---

## How the formal route differs from the sources

The development follows R418 for the five conclusions and R413 for the C^1 limit shape; AH supplies definitions and statements only. Differences of route are in findings F1–F10. In addition, every textbook input (Birkhoff, Kingman, BK inequality, the shape theorem, planar separation, mass transport, universal measurability of analytic sets) is proved in the development from Mathlib, not quoted.

## Out of scope

Parts A and B cover the A1 development and the manuscripts R418 and R413. Part C covers the paper of this release, which the proofs of all five developments follow. The other manuscripts pinned in [`../sources`](../sources), which the proofs of release v1.0 followed, are not covered here.
