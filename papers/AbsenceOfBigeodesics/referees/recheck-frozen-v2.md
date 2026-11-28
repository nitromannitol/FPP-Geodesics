RECHECK: ALL RESOLVED, NO NEW ERROR
1: RESOLVED
2: RESOLVED
3: RESOLVED
4: RESOLVED
5: RESOLVED
6: RESOLVED
7: RESOLVED
8: RESOLVED
9: RESOLVED
10: RESOLVED
11: RESOLVED
12a: RESOLVED
12b: RESOLVED
12c: RESOLVED
12d: RESOLVED
12e: RESOLVED
R7: RESOLVED
N1: RESOLVED

New findings: none. No further repair is required within this recheck's scope.

This verdict accepts the local repairs and their subsequent uses. It is not a fresh certification of the complete absence theorems or the cited companion proofs. Mathematical checks below are **conditional** on the unchanged paper interfaces explicitly named; computational and textual observations are **proved** by the checks described. No heuristic is used to support the verdict.

## Version and integrity

**Proved.** I checked frozen-v2, *Absence of bigeodesics in planar first-passage percolation under independent and stationary weights*, against all 20 entries of `../frozen-v2/SHA256SUMS`: all pass, including `paper.pdf`. The manifest's SHA-256 is `7492a41282aeaf56b8081e3fa7d7d90e84560465cec24a4d2ab62d37b0f8faf8`; the PDF's is `944b04c59b2d5727b775c2729da3f2b548ee527dba08a06c17cbffed0d65f34d`. Page references below are to this 86-page PDF; line references are to its frozen sources.

Compared with the frozen-v1 hashes printed in the brief, exactly these 14 files differ:

`src/00-abstract.tex`, `src/01-intro.tex`, `src/04-a1-charts.tex`, `src/05-a1-opposite.tex`, `src/06-a1-budget.tex`, `src/07-a1-perturb.tex`, `src/10-a2-corners.tex`, `src/11-a2-chart.tex`, `src/12-a2-detour.tex`, `src/13-a2-palm.tex`, `src/14-a2-final.tex`, `src/15-a2-var.tex`, `src/appA-lean.tex`, `src/bib.tex`.

Every differing file is named in the adjudication. Every other source is unchanged: `paper.tex`, `src/02-common.tex`, `src/03-a1-inputs.tex`, `src/08-a1-final.tex`, `src/09-a2-inputs.tex`. File `15-a2-var.tex` is Subsection 14.2 of the printed paper. The detailed comparison is saved in `integrity-comparison.txt`.

## Evidence for each finding

**1. Comparing extremal rays across a lowering — RESOLVED.**

Diagnosis: “The inequalities used to identify $G_{\rho+}(x_1;\omega')$ switch between end orders in two environments.”

Repair: p.65, (S2), `src/14-a2-final.tex:58`. **Conditional check:** use unchanged (S1′), (I1), (I2), (I5)–(I7), and the extremality and compatibility established in Section 11. I read the complete repaired step linearly. Applying (S1′) to the deterministic cut slope $r_\star\in Q$ identifies a common geometric tail and therefore the same cut end. Every output ray has an edge-avoiding tail that is also an input ray: its segment cost is unchanged, and $T_{\omega'}\le T_\omega$ forces input optimality. The geometric circular order, cut at that same tail, consequently gives the same comparisons in both environments.

The input ray $g$ containing the lowered edge remains an output ray, with unchanged slope because the metric and Busemann changes are bounded. Output minimality gives $\operatorname{end}(g')\preceq\operatorname{end}(g)$. If $g'$ avoids the edge, input minimality gives the reverse inequality, and input uniqueness forces $g'=g$, contradicting avoidance. Otherwise its prefix to the entry endpoint is an input geodesic. Entry at $q$ is impossible because the unique input geodesic to $q$ already traverses $p\to q$. Thus the prefixes through $q$ agree. The output suffix from $q$ is an input ray of slope $\rho$; input compatibility and minimality at $q$ give $\operatorname{end}(g)\preceq\operatorname{end}(g')$. Equality of ends and output finite-geodesic uniqueness give exact equality of the rays. The orders and both inequality directions are correct.

The final input-length bound $2Ln$ is retained. I checked its uses in Lemma 14.2 (`14-a2-final.tex:93–115`) and Proposition 14.3 (`:146–178`), including output-only charging at lines 61,97,115,172. The slope persists among at most $N_0=4L_0k_0$ output candidates, and the union of their path selections has at most $8LL_0k_0n$ edges and contains the redrawn edge. These applications need exactly the stability just proved. The repair matches the adjudication and introduces no assertion of fixed-slope uniqueness at an arbitrary random slope.

**2. Stationary displacement and triangle chords — RESOLVED.**

Diagnosis: “The affine calculation integrates the chord between actual crossing points. The stationary displacement is measured between recentered lattice edges.”

Repairs: pp.42–43, proof of Theorem 10.1, `src/10-a2-corners.tex:22–29`; pp.78–79, proof of Theorem 1.2 in Subsection 14.2, `src/15-a2-var.tex:98–113`. **Conditional check:** use the finite invariant crossing systems defined immediately before the repairs, (I1), (I6), Lemma 14.4(c),(d), Section 13 covariance, Proposition 14.3(ii), and the stated textbook integration and ergodic facts.

In Section 10, the bounded offsets satisfy

$$p_1-p_0=z_1+p_0\circ S-p_0,\qquad d_{\rm mid}=z_1+m\circ S-m.$$

The finite invariant measure makes both coboundaries have integral zero. This identifies the three displacement integrals without changing normalization. With $\operatorname{Rot}(x,y)=(-y,x)$, a chord with larger values on its left points along $-\operatorname{Rot}g$. For a boundary side with vector $h$ and inward normal $\operatorname{Rot}h$, the inward component is $(-\operatorname{Rot}g)\cdot\operatorname{Rot}h=-g\cdot h$. Thus the stated high-to-low side condition is exactly the entry condition. Slicing gives the chord integral $-\operatorname{Rot}g\,\operatorname{Area}(\Delta)$, including zero gradient almost everywhere in the level.

I checked all six side incidences: $(0,e_1)$ and $(e_1+e_2,0)$ belong to $\Delta_1$, $(e_2,0)$ and $(0,e_1+e_2)$ to $\Delta_2$, while $(0,e_2)$ uses $-e_1+\Delta_1$ and $(e_1,0)$ uses $-e_2+\Delta_2$. Translating each to its reference triangle gives every inward-oriented side once. The skew change of environment and level preserves the joint measure and the chord vector. Each triangle has area $1/2$; stationarity makes the expected sum of their gradients twice $(\mathbb EA(e_1),\mathbb EA(e_2))$. Integrability follows from domination by passage times. Linearity and Birkhoff's $L^1$ theorem identify these means with $r_2-r_1$. Finally counterclockwise order on the corner normal segment gives $r_2-r_1=|r_2-r_1|\operatorname{Rot}u_p$, so the drift is $+|r_2-r_1|u_p$.

In Subsection 14.2, bounded $z_1$ and Birkhoff give $\int v\,dM_{\rm var}=\int z_1\,dM_{\rm var}$. The positive level rescaling does not move crossing points, so the same bounded-offset identity identifies this with the chord integral. Lemma 14.4(d) supplies exactly the change used for each side: its parameter and level Jacobian factors cancel, and the level curve's orientation is preserved. The vertical component of $-\operatorname{Rot}g$ is $-g_1$. Integrating the two horizontal differences in $t$ by Lemma 14.4(c) therefore gives

$$\frac12\mathbb E\sum_\rho\left[(B_{\rho+}-B_{\rho-})(0,e_1)+(B_{\rho+}-B_{\rho-})(e_2,e_1+e_2)\right].$$

The absolute-integral bound in (14.7) justifies Fubini and splitting the expectation. Covariance and invariance of the random slope set make the two expectations equal, giving precisely the displayed positive jump expectation. Both signs and the factor are correct. The subsequent choice of positive-velocity contours uses only this positivity and the already established parallelism of $v$ and $u_\rho$. Both repairs implement the adjudicated argument completely.

**3. Invariant opposite-coalescence and no-fork events — RESOLVED.**

Diagnosis: “The section itself can depend on the origin.”

Repair: pp.27,30, Propositions 5.5 and 6.4, `src/05-a1-opposite.tex:72,76`, `src/06-a1-budget.tex:54,64`. **Conditional check:** stationarity, the preceding full-section construction and the proved fork-event covariance. Intersecting the raw coalescence set over all lattice shifts gives a Borel full invariant subset, retaining its simultaneous pathwise properties. The union of fork events over roots and charts is invariant because a shift permutes the roots. Subtracting it gives the asserted invariant no-fork event. Later uses in Section 6 and `07-a1-perturb.tex:98,136` remain valid; the perturbed laws are absolutely continuous with respect to $\mathbb P$. The editor's disagreement with the original severity does not leave a concern unresolved: the construction requested by the referee was actually applied, and the strengthened statements are proved.

**4. Finite first returns — RESOLVED.**

Diagnosis: “The claim ‘for every $x\in\Lambda$ with $\omega\in B_I(x)$’ uses $y_I(x)$, which recurrence gives almost surely.”

Repair: pp.48–49, Proposition 11.2(i), `src/11-a2-chart.tex:76–81,94–102,120`. **Conditional check:** recurrence and the stated row covariance. The minimum now specifies $y\in\Lambda$, $y_1>x_1$, with value infinity for no return. The crossing conclusion has the finite-return proviso, and $X_I$ is explicitly zero otherwise. The countable row intersection is Borel, invariant and full. The single-edge application at line 120 uses the output's $\mathbb P$ marginal to obtain finite return almost surely; the shrinking-bin application in `12-a2-detour.tex:62–68` removes the null sets for countably many prescribed bins before choosing the bins depending on the configuration. The expectation estimate and Corollary 12.2 keep their stated scope.

**5. Measurability of finite-cost suprema — RESOLVED.**

Diagnosis: “The two displayed witness projections do not alone detect a supremum equal to the upper endpoint of the bin.”

Repair: p.51, Theorem 12.1, `src/12-a2-detour.tex:26,30,40`. **Conditional check:** the preceding jointly Borel detour relation, (T3),(T4), and A2(vii)(a). The rational strict-superlevel projection is exactly $\{D_{\max}>c\}$, including unattained suprema and the values $\pm\infty$. These tests establish the required universal measurability. The raw probability is explicitly interpreted in the completion; the two original witness relations are used for selection only. Each edge redraw has marginal $\mathbb P$, so its conditional output law gives the full modification event probability one for almost every exterior. The text intersects these full events over all edges before testing eligibility. This validates the Borel modifications and subsequent charging argument. The repair matches the adjudication.

**6. One sequence of meeting vertices — RESOLVED.**

Diagnosis: “The proof obtains a meeting beyond each fixed $M$ for all sufficiently large approximant indices $n$.”

Repair: p.55, Proposition 12.3(i), `src/12-a2-detour.tex:90–100`. **Conditional check:** unique finite geodesics, the stated distinct slopes and the surrounding Jordan argument. The last meeting along $g_2$ is defined independently of $M$. The intersection is finite: two geodesic rays have a connected intersection, and an infinite intersection would force a common ordered tail and equal slopes. For each $M$ the argument puts this last meeting beyond $M$ eventually. Thus one sequence tends to infinity along $g_2$, and the Busemann limit at line 96 is justified. Part (ii) and the use in `13-a2-palm.tex:44` retain the same defect/detour bound.

**7. Palm section counts — RESOLVED.**

Diagnosis: “The sentence attributing universal measurability of Borel projections to ‘Lusin’s theorem (T4)’ cites the wrong result.”

Repair: pp.56–57, `src/13-a2-palm.tex:15,20`. **Conditional check:** Proposition 11.2(ii), Corollary 12.2 and the compact-section theorem (T4). Every relevant section is finite on $\Omega_2\cap A_{H_0}(0)$ and empty otherwise. Its intersection with a dyadic cell is still finite and compact. Arsenin–Kunugui gives Borel projections, and refinement eventually separates every finite section, proving the Borel count formula. The same argument is explicitly applied to the successor relation in the mass transport. The underlying measurability concern is resolved by the stronger Borel route. I do not endorse the original claim that the old attribution was wrong: (T4) itself includes Lusin's analytic-set measurability statement, as the adjudication observes.

**8. Comparison of weight classes — RESOLVED.**

Diagnosis: “The comparison ‘a much larger class of stationary [ergodic] laws’ is imprecise.”

Repair: pp.1,3,6–7, `src/00-abstract.tex:2`, `src/01-intro.tex:7,99–101`. **Proved local example check**, using textbook shape/subadditive facts. The retained comparative phrase is now accompanied by explicit noncontainment qualifications in the abstract and opening, and by overlap and both noncontainments in Section 1.4. It no longer asserts set inclusion. This resolves the underlying concern despite the declined deletion of the phrase.

The Pareto example is atomless, its four-way minimum has second moment $1+\int_1^\infty 2s\,s^{-4}\,ds=2$, and its edge mean is infinite. For the dependent example, conditional on the vertex marks the edge laws are independent with densities at most $3/2$. Any difference of finite path costs with different edge sets has a nonzero coefficient of some edge weight; conditioning on all the other edge variables excludes ties, also for paths with repetitions. For two edges sharing $x$, the covariance is $\operatorname{Var}(V_x)/64>0$. The factor construction is stationary, ergodic and symmetric. Weights in $[1,2]$ give a bounded shape, finite moments and the deterministic length bound $8n$ for geodesics between vertices of $K_n$.

The independent uniform branch has conditional mass $1/2$ given exterior weights. It gives upward finite energy and, with $t=1+\eta$, $\delta=\eta/4$, lower probability at least $3\eta/8>\delta$. Put $p=3\eta/2<1/64$. Conditional independence bounds the probability of at most half heavy edges on a fixed simple $m$-edge path by $2^mp^{m/2}$. There are at most $8n\cdot4\cdot3^{m-1}$ such paths starting on $\partial K_n$. Hence the bad probability is at most $Cn\sum_{m\ge n}(6\sqrt p)^m\to0$, proving (vii)(b) with $\gamma=1/2$. The same bounds verify the i.i.d. uniform overlap example. All A2 clauses asserted for the examples are supported; no additional shape regularity is assumed.

**9. Attribution and literature dependency — RESOLVED.**

Diagnosis: “These are stages across Part I”; and the old conditional-preprint wording “could be read as a description of its theorem statement.”

Repair: pp.1,3,6, `src/00-abstract.tex:2`, `src/01-intro.tex:7,94,96`. **Proved textual consistency; historical accuracy conditional on the permitted accounts.** The architecture attribution now covers Part I, with Sections 3–8 cited, and the final contradiction is expressly credited. The preprint's theorem under (A1) is distinguished from the structural inputs in its proof. The boundary repair is attributed to its Appendix A, and the specific AH proof defects are named. Retaining “unconditional” follows the adjudication and is explained through independent proofs of the companion inputs, rather than through a change to the preprint's theorem statement. These repairs resolve the referee's underlying concerns. The cited works and their subsection numbering were not independently inspected.

**10. Scope of the detour summary — RESOLVED.**

Diagnosis: the old summary “drops the definition of the family and the exclusion of infinite costs from the supremum.”

Repair: pp.5–6, `src/01-intro.tex:85`. **Conditional check:** Proposition 11.2, Theorem 12.1 and Corollary 12.2 as stated. The summary now specifies a vertex, rational bin and prescribed finite forward prefix, and explicitly takes the supremum of the finite limiting path-detour costs. “Not finite” correctly allows either $-\infty$ for an empty finite-cost set or $+\infty$. The recurrence consequence is restricted to heavy-edge slopes with the local cone bound. It makes no unrestricted-family assertion. The wording differs from the referee's suggested prose but preserves its necessary restrictions.

**11. Scope of companion formalizations — RESOLVED.**

Diagnosis: “‘Results of [CG], formalized there’ suggests coverage of all eleven inputs as stated.”

Repair: p.84, Appendix A, `src/appA-lean.tex:60,88`. **Proved textual repair; companion descriptions conditional on the permitted accounts.** Both rows now refer to the companions' formal counterparts and their scope, rather than claiming blanket formalization. The Theorem 3.1 row includes both [CG] and [Diff]; the inputs row points to [CG, Appendix B]. This addresses the omitted conclusions identified by the referee without enlarging the formalization claim.

**12a. Description of $\mathcal S^+$ — RESOLVED.**

Diagnosis: “Openness is unused and can fail in the permitted convex geometry.”

Repair: p.19, Lemma 4.2(ii), `src/04-a1-charts.tex:27`. **Conditional local check:** the same displayed set is described by its positive-second-coordinate contact property. Its injectivity proof at line 35 requires exactly that property; the later use in Lemma 4.5 at line 152 requires injectivity, not openness. No smoothness or strict convexity has been added.

**12b. Separated pairs and label maps — RESOLVED.**

Diagnosis: “keep the Busemann jump test within the class of pairs satisfying the displayed separation condition” and make the maps independent of $m$.

Repair: pp.25–26, Proposition 5.2, `src/05-a1-opposite.tex:28–32`. **Conditional local check:** the monotonicity proved at lines 24–26 is now used only for separated pairs. For a jump, skeleton values below $\rho$ are at most $q$, and those above are at least $q+1/m>q$; density therefore identifies the displayed supremum with $r(\rho)$. The selector depends only on $(x,y,q)$, with $m$ expressly a witness rather than an index. The countable Borel covering is preserved.

**12c. Reference to the exceptional-label definition — RESOLVED.**

Diagnosis: replace “condition (i)” by the first clause defining $E_J(\omega)$.

Repair: p.30, Proposition 6.4, `src/06-a1-budget.tex:60`. **Proved local citation check:** it now points to clause (i) of the Section 5 definition at `05-a1-opposite.tex:13`. The two distinct same-root rays of a fork satisfy that clause, enabling Proposition 5.5 exactly as used.

**12d. Component independence — RESOLVED.**

Diagnosis: “specify that each triple has the product of its three marginal laws and that the triples are independent across edges.”

Repair: p.31, `src/07-a1-perturb.tex:7`. **Proved specification; conditional check of its uses:** both kinds of independence are explicit. Lemma 7.1's product density computation and Lemma 7.2's conditional posterior factorization now have the required hypothesis. Lemma 7.2 uses the same construction and does not introduce a conflicting second one.

**12e. Connector and last exits — RESOLVED.**

Diagnosis: “the connector must have endpoints $q^+,q^-$ on $\partial Q_R$ and its interior in $\operatorname{int}Q_R$. Define each post-box tail using its last exit.”

Repair: p.41, `src/10-a2-corners.tex:6`. **Conditional local topological check:** both changes are made. Proper simple lattice rays have last exits; their tails then meet the square only at the stated boundary points. The connector's interior lies inside the square. The subsequent larger disk encloses all pre-tail excursions, so replacing the connector leaves the remote side classification unchanged. I checked that the later applications in Sections 10–14 use precisely this orientation criterion.

## R7 and N1

**R7 — RESOLVED, proved textual check.** Appendix A, p.82, `src/appA-lean.tex:3`, gives `https://github.com/nitromannitol/FPP-Geodesics` and the adjudicated commit `55f60950334bf5d90f25191a41d087fb75328205`. Bibliography entries [CG] and [Diff], p.85, `src/bib.tex:8–11,18–21`, give the same repository and the respective directories `papers/CoalescingGeodesics` and `papers/LimitShapeDifferentiability`. The abstract, Section 1 and Appendix A contain no unreleased or placeholder wording. Appendix A prints declaration names, not source-file paths requiring a repository-root clarification. I did not verify the repository, its contents, CI or axiom dependencies.

**N1 — RESOLVED, proved disclosure check.** Appendix A(c), pp.83–84, `src/appA-lean.tex:38`, explicitly includes Corollary 12.2 among the partially formalized statements, specifying that covariance of $(G_q,B_{G_q})_{q\in Q}$ is taken from (I6) and not stated in Lean. Its table row at line 95 remains marked “(part)”.

## Changes of meaning and verification scope

**Proved comparison within the available evidence.** The intended numbered-statement changes are present: invariant events in Propositions 5.5 and 6.4; the finite-return proviso in Proposition 11.2(i); removal of the openness description for the same set in Lemma 4.2(ii). No additional change of a mathematical statement's meaning was identified. The other repaired arguments preserve their conclusions, constants and quantifiers; the introductory scope corrections and formalization disclosures agree with the adjudication. Because the brief prohibits reading frozen-v1 sources, comparison inside changed files is against the referee's diagnoses and the adjudication's old-text/edit descriptions, not a complete v1–v2 textual diff. The unchanged-file assertions are exact hash comparisons.

**Proved build check.** I copied only the permitted TeX sources to `scratch-build/` and ran `latexmk -pdf -interaction=nonstopmode paper.tex`. It exits successfully. The final `paper.log` has **0 errors and no undefined references or citations**. The supplied and rebuilt PDFs both have **86 pages**; their `pdftotext -layout` outputs are identical. All 19 scratch source files remain byte-identical to frozen-v2.

The complete overfull-box list is one entry: **5.141 pt**, `src/12-a2-detour.tex:47`, the heavy-slope-set display of Corollary 12.2 on **p.52**. That display is outside the adjudicated repair passages. The log also has one underfull hbox, badness 1810, at the Section 12 title, line 2. No URL or commit hash is overfull.

I rendered and viewed pp.1,3–7,42–43,52,65–66,78–79,82–85 at **110 dpi** using `pdftoppm -r 110 -png -f N -l N`. This covers the repaired Section 1 passages, (S2), the drift passage in Subsection 14.2, Appendix A and the companion bibliography, as well as the Section 10 calculation and the overfull display. The repository URL and complete 40-character commit hash on p.82 each occupy one unbroken line and fit within the margins. Both companion repository URLs on p.85 are also unbroken and within the margins. Images are retained in `rendered/`; build output and the final log are in `scratch-build/`.

I read the binding brief and RULES, the permitted second-referee report and adjudication, and the frozen-v2 passages needed to check every repair, its definitions, cited paper interfaces and subsequent uses. The detailed derivations and checks are in `notes.md`. I did **not** re-referee unaffected parts of the paper, inspect cited works, verify external appendix numbering against their originals, inspect or run Lean, inspect the release repository or CI, use the network, consult other reviews or project records, or delegate work. No result of the Ahlberg–Hoffman paper was used as a proof input. The conditional scope stated at the start applies throughout the mathematical recheck.
