VERDICT: ACCEPT

Independent referee report for frozen-v1, 20 November 2026.

I accept the complete prose proof of Theorem A, with the external inputs expressly allowed in the brief. The scope is exactly the stated i.i.d. model on the undirected nearest-neighbor square lattice: a nonnegative law nu with a finite p-th moment for some p>1 and nu({ess inf nu})<1/2. The acceptance includes atoms, zero weights, and the range 1<p<=2. It does not require a density, positive weights, differentiability, or strict convexity as an additional hypothesis. No unchecked registry result or unproved result of Ahlberg–Hoffman is an input to this verdict.

This is a mathematical review of the paper's argument, not verification of its Lean development or of the claimed history of earlier AI reviews.

## Frozen object and method

The object checked is ../frozen-v1/paper.pdf, paper.tex, and every file in its src/ directory. All 21 entries in ../frozen-v1/SHA256SUMS passed `sha256sum -c SHA256SUMS` before mathematical inspection. There was no mismatch. The PDF has 95 pages. Its SHA-256 is:

`2f1f36f17d5293a43684ad68362085978b3597dd9b263763c330ac3d95010eab`

The SHA-256 of the supplied manifest is:

`2dcb1f965dfdc64ffff6d56c3a34d3b0af3c27125879130449a92c3490b89552`

The exact manifest is preserved locally as manifest.checked.txt. Source locations below refer only to that frozen version; page numbers are the printed PDF page numbers, which also equal PDF page indices starting at one.

I read every mathematical statement and proof in Sections 2–14, first prioritizing Sections 3–8, then the contraction and its interfaces, and then the abstract probability and access estimates. A second pass challenged the conditioning, phase dependence, shared endpoint data, heavy-tail estimates, physical path realizations, and parameter order. Those challenges and their resolution are recorded in notes.md. There was no delegation or internet use. No other proof manuscript, previous referee report, Lean source, or author change log was used as evidence. Project-level administrative material was not used to supply a mathematical premise.

## Numbered findings

None. No candidate mathematical objection survived the second pass. Counts: FATAL 0; INCOMPLETE 0; MINOR 0; EXPOSITION 0. There is consequently no required mathematical repair or counterexample in this report.

## Results checked and certified

Here “proved” records my acceptance of the prose deduction, using the explicitly quoted textbook inputs where applicable. Hypothetical-flat-face statements retain that hypothesis. These are not independent assertions that a flat face occurs.

| Location in frozen-v1 | Result and status |
|---|---|
| pp. 7–10; Theorems 2.1–2.3, Lemma 2.4; src/02-prelim.tex:42–112 | The shape theorem, BK, and subcritical exponential decay are authorized quoted inputs, with the needed hypotheses correctly stated. The flat-face reduction is proved. |
| pp. 11–13; Lemma 3.1 and Corollaries 3.2–3.3; src/03-percolation.tex:5–65 | Proved: uniform closed-edge density and the high-edge and cheap-path consequences. |
| pp. 13–23; Lemmas 4.1–4.8 and Propositions 4.9–4.10; src/04-metric.tex:7–343 | Proved: the local cost moments, geodesic selector and length estimates, monotone lifting, entropy concentration, asymmetric tails, nonrandom fluctuation estimate, boundary mean, and all-pairs lower bound. |
| pp. 23–24; Lemmas 5.1–5.3; src/05-lowering.tex:5–59 | Proved: the level choice, exact product likelihood, second-moment transfer, and saving on an environment-selected self-avoiding path. |
| pp. 24–27; Lemma 6.1 and Section 6.1; src/06-cocycle.tex:5–87 | Proved: an edge-measurable covariant dominated cocycle with the prescribed supporting mean, its metric-graph extension, and nonnegative additive defect. |
| pp. 27–33; Definition 7.1, Lemma 7.2, Propositions 7.4–7.5; src/07-roads.tex:35–231 | Proved under the flat-face hypothesis: the random-cut identity, nonempty road class on an arithmetic progression, the sublinear upper bound, and the uniform positive lower bound. |
| pp. 35–43; Lemmas 9.1–9.2 and 9.4–9.6; src/09-gauges.tex:39–626 | Proved: local increment comparisons, local potentials and envelopes, linear-scale gauge tails, common incoming gauges, and preservation of the estimates by deterministic offset averaging. |
| pp. 43–45; Lemma 10.1 and phase conventions; src/10-phases.tex:10–189 | Proved in their stated senses: row covariance, separated-column independence, and fixed-phase template reduction. This is not a claim of two-dimensional finite dependence for the original random wall-phase field. |
| pp. 46–53; Lemmas 11.1 and 11.3–11.9, Corollary 11.2; src/11-observations.tex:28–613 | Proved: the sparse-list, integrated-tail, candidate-selection, matching, thin-diagram, weak-second-moment, row-concentration, and dyadic estimates. Lemmas 11.6–11.7 retain the collection hypothesis (11.7), subsequently supplied by Proposition 12.5. |
| pp. 55–64; Lemmas 12.1–12.4 and Proposition 12.5; src/12-access.tex:173–814 | Proved: simultaneous conditional charges, physical forward access, selected cuts, tunnel accounting, and the finite-volume collection bound for each stipulated type and phase template. |
| pp. 66–79; Lemmas 13.1–13.3 and Propositions 13.4–13.6; src/13-links.tex:177–1176 | Proved in the stated input class: the extreme-point modulus, halo removal, uniform metric event, extraction, asymmetric capped-link estimate, and matched caps. |
| pp. 79–89; Lemma 14.1 and the proof of Theorem 8.1; src/14-improvement.tex:32–813 | Proved: primary and spare construction, successful physical transitions, finite-range replacement, actual period accounting, locality after rescaling, and contraction uniformly over the road class needed for the infimum. |
| pp. 33–34 and 88–89; Theorem 8.1, proof of Theorem A, Corollary 8.2; src/08-contraction.tex:5–41 and src/14-improvement.tex:726–813 | Proved: the contraction and iteration yield Theorem A exactly as stated and the three displayed examples. |

The following details are material to these certificates.

### Part I and the low-moment range

**Proved checks.** In Lemma 3.1 the nine independence classes, the exponent j/18 in the block count, and the loss of at most nine terminal blocks give the asserted positive edge density. In the zero-infimum case, clipping above M_0 preserves the indicators used in Corollary 3.3. The exceptional probabilities include the size of the possible starting set.

The four local detours in Lemma 4.1 are edge-disjoint. Their minimum has a finite second moment under the stated moment hypothesis, without requiring a second moment of an individual edge weight. This is used both in the boundary-mean estimate and in restricted-geodesic initialization. Lemma 4.2 selects among a finite set of self-avoiding minimizers on its full-measure event, so ties cause no difficulty.

The crucial point of Lemma 4.3 is conditioning on the *other* clipped coordinates. The selected path's edge-inclusion indicator is nonincreasing in that edge's clipped value. This proves the lifting inequality even for atomic laws and even when an event of the form {tau>=M} has probability zero. No conditional excess-distribution hypothesis is silently introduced.

For Lemma 4.5, M is of order R^(1/4), the restricted path length is O(R), and the entropy exponent is at least R^(1/4). The expected lifting error is O(R^(1-(p-1)/4)); dividing by R^chi_1 gives the stated upper-tail exponent (p-1)/8. The BK skeleton argument in Lemma 4.7 uses only the strong lower tail and disjoint edges of a self-avoiding geodesic. Its convex polygon and rounding steps give

`g(z)-mu(z) <= C(1+|z|_1)^(8/(7+p))`.

The boundary mean follows from almost-sure shape convergence plus a uniform second-moment bound obtained from the local detours. Proposition 4.9 passes from vertices to arbitrary metric-graph points by discarding nonnegative partial-edge costs. In particular it does not need a bound on the largest edge in the polynomial box.

**Proved checks.** For lowering, the one-edge density is exactly the displayed L_epsilon and its second moment is 1+epsilon^2(p_H+p_H^2/p_L). An O(n^2) region and epsilon=H/n therefore give a bounded product second moment. Selection of the path takes place before the independent lowering coins are sampled. Distinct high edges of the self-avoiding path supply the claimed saving.

The cocycle proof preserves the deterministic anchor means through telescoping averages and uniform integrability. Conditional expectation onto the environment preserves domination and covariance, with a countable shift-invariant exceptional set. The argument does not assert that the centered cocycle at an arbitrary environment-selected point has mean zero.

In Proposition 7.5, the other route and both common endpoints are determined outside the lowering region. The original first route is only a competitor in the lowered environment; it need not be the recomputed first route. No cocycle for the lowered law is needed. These distinctions make the likelihood transfer valid. Initialization gives exponent max{chi,(3-p)/2}<1 for every p>1 in the claimed range.

### Part II: selection, conditioning, and locality

**Proved checks.** The finite-window potential formula in Lemma 9.2 compares true *increments*. The detour used in comparing adjacent conditioning windows avoids their symmetric difference; the far reference increment lies outside the conditioning window. This gives the stated L1 errors without an approximation to the absolute nonlocal potential. Lemma 9.5 then obtains the absolute gauge bound from the all-pairs deficit and bounded signed road trips. Its constants and exponent are sufficient for the selected-cut union bound.

Shared wall phases are not treated as independent spatial cells. The proof fixes them for the two-dimensional product arguments, includes both projected anchors and their means in each local phase list, and uses sparse deterministic templates. For row concentration it instead uses unconditional independence of sufficiently separated entire columns and equality of the row-link means. The two arguments use the appropriate different independence statements.

In Proposition 12.5 ordinary connector supports avoid **all** observed tests, not just the selected chain. Conditional on those observations, each possible itinerary therefore retains its expected connector-cost bound. The short attachments are charged by their own test's conditional expectation; their supports meet no other test. The internal minimum and its signed center arms are realized with forward physical road attachments before cocycle domination is applied. The endpoint windows are fixed independently of the chosen chain. Thus the finite-volume collection estimate is proved, rather than assumed from a first-moment bound.

For Lemma 11.7, the area-preserving matching transports the iid field exactly. Nearby discarded large values have a fourth-power tail; the remaining separated values form one directed chain in the compressed square. There is no factor depending on F in front of its N/F contribution. The order F, then T, then the thin-width restriction is legitimate.

The edge event of Lemma 13.3 uses only the weights. With the displayed choice of L, (Nn)^chi_L=o(N). The selected-cut objective controls both access charges and absolute effective gauges, and m_* vartheta>2L+10 pays the polynomial-box union bound uniformly in the input rule. The full consecutive list uses one shared datum at each cut. The halo cost estimate therefore survives removal. The record scan is performed before whole pieces are discarded; its negative-jump bound counts repeated columns and overshoots past the terminal column. These details justify the omissions, row variation, and retained-cost estimates used in both capped-link arguments.

**Proved checks.** Section 14 preserves actual weights on every edge traveled in the corresponding completed environment. The whole primary field is independent of the spare baseline and its incoming gauge; the transition tests need not be independent of the spare field. Incoming gauges are compared through each world's common baseline, without equating different worlds' cocycles.

For T_*=64 the smaller transition clearance is (1/2-15/64)s=17s/64, which exceeds the stated band and tracking errors. All attachments are physically forward. In Lemma 14.1 an uncovered positive flag has a deterministic remote-flag or failed-test witness. Independence is applied to those deterministic possibilities before selecting cluster endpoints. This bounds the uncovered positive expectation from its first moment alone. Successful spare usage is bounded by a nearby primary flag before spare/primary independence is used.

The final parametrization allows pauses and retains occurrence labels. The first actual integer cuts can precede designated concatenation endpoints; the proof includes those primary boundary remainders as well as replacement boundaries. Their expected costs are finite at each fixed n, uniformly in the length of the interval used for period averaging. This is the required integrability, not an unclaimed bound uniform in n.

Finally, D is fixed from structural support and tracking constants before s and the cap tolerances. The finite menus, large geodesic boxes, candidate shells and thin-diagram parameters are used to prove distributions of local variables; they are not inputs to the output-road rule. The enlarged prefactor 2C_s gives a threshold uniform over near-minimizing input pairs. Passing to the infimum does not require an attained minimizer. Grouping D old slots meets the original radius-ten and tracking requirements at scale Dn.

### Theorem A and the claims surrounding it

**Proved.** Once these steps are combined, the same fixed rational geometry has a finite b(n_0), a lower bound c_0>0 along the iteration, and b(Dn)<=rho b(n) with rho<1/2 on a fixed arithmetic progression. The progression is preserved by multiplication by the integer D. The contradiction in Section 8 therefore proves strict convexity for the stated model, including all three cases of Corollary 8.2.

The description of the proof in Section 1.4 matches the mathematical argument. The distinctions in the abstract, Section 1.5 and Appendix A between a kernel-checked formal proof, an AI comparison of statements, and prose review are explicit. Appendix A also expressly states that the formal road class is larger and that its upper bound and contraction do not by themselves imply the corresponding statements for the paper's class. I did not use those formal claims to fill any prose step.

The historical discussion of the longstanding strict-convexity question, conditional results, and flat-edge examples is consistent with my knowledge of the field. I have no substantiated literature finding within the permitted paper-only review. This is not independent authentication of the newly cited OpenAI preprint or its detailed comparison with this manuscript.

## Mechanical verification and limits

A clean `latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex` build from a copy of the frozen sources inside referee-1/build/ succeeded. The final build has no undefined references or citations. Its extracted text is identical to the supplied PDF's extracted text. The log has one 2.76207-point overfull display in the lifting proof, which is a harmless typesetting diagnostic rather than a mathematical or readability defect. I inspected rendered pages 1, 26, 40, 62, 87, 90 and 92; this was a sample, not a visual inspection of all 95 pages.

**Not checked:** Lean source, kernel execution, axiom census, dependency closure of the formal main theorem, exact declaration correspondence, earlier AI review records, original copies of the cited literature, and the accuracy or completeness of the claimed 2026 literature chronology. The external results allowed in the brief were checked for their stated mathematical form and applicability, not reproved here. No computer experiment is presented as evidence for strict convexity.

The acceptance concerns this exact frozen prose proof. No manuscript or shared registry was edited, and no commit or push was made.
