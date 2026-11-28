VERDICT: ACCEPT AFTER REPAIRS

I accept the complete prose arguments for Theorems 1.1–1.3 and Corollary 1.4, relative to the external inputs expressly allowed by the brief. The two repairs below concern Appendix A. They do not require changes to a main theorem or its proof. This verdict does **not** certify the companion differentiability proof, the Lean development, or the claimed Lean-to-prose statement comparisons.

The object checked is the 86-page **Draft of 19 November 2026** in `../frozen-v1/`. Its PDF SHA-256 is `8db34a9e65ec838359103709686624f5ddf5ee12f0deaa5d7f89f36d85d08a58`; its entry TeX SHA-256 is `716f159394952e67e2f901b5c21318e4e164efbbfd3b9c6668d6815df3740a0c`. Before inspecting the proofs, I ran `sha256sum -c SHA256SUMS` in that directory: every PDF and source digest matched. All source locations below refer to this frozen version. I am a fresh-context referee, distinct from the authors; I used neither internet access nor subagents and did not inspect the prohibited editorial files or source manuscripts.

## Numbered findings

1. **INCOMPLETE — Appendix A uses a prohibited Ahlberg–Hoffman theorem to complete its first counterexample.**

   **Location:** p. 80, Appendix A.1, `../frozen-v1/src/appA-errata.tex:13`; related declaration of the input restriction at p. 3, `../frozen-v1/src/01-intro.tex:5`.

   **Exact anchor:** “Theorem~5.2 of~\cite{AH} gives a random coalescing geodesic”.

   **Proved finding.** The tail calculation and the two infinite-sign expectation bounds do not establish that a qualifying environmental coalescing family exists. The paragraph supplies that premise by invoking AH Theorem 5.2. This is an actual use as an input, rather than a quotation of a target statement. It conflicts with the brief and with the paper's own statement that only definitions, targets and the displayed A2 are taken from AH. The main proofs do not use this citation, but the counterexample must also obey the restriction.

   **Full repair.** Delete the sentence beginning “one checks that”, including the unnecessary shape comparison and the AH citation, and replace its construction as follows. For the norm of this A1 law, put

   \[
   h=\max_{p\in\mathcal B}(p_1+p_2)>0,
   \qquad \rho(x)=(x_1+x_2)/h.
   \]

   This is a supporting functional. Its compact contact sector lies strictly in `x_1+x_2>0`: on that sector, `x_1+x_2=h\mu(x)>0`. Apply the paper's own Theorem 6.3 to obtain the measurable covariant coalescing family `G_\rho`. Its rays eventually enter every parallel translate of `H={x_1+x_2\ge0}`. This uses exactly the companion differentiability premise permitted for Part I, without an AH result.

   For completeness, the existence of the restricted limit used in the counterexample can also be justified without AH Lemma 4.6 or an integrability assertion on the degree-two boundary. The restricted metric is proper because `T_H\ge T`; restricted minimizers exist and are unique by positive weights and the no-tie property. On the boundary sites `p_j=(j,-j)`, call `j` good when `G_\rho(p_j)` stays in `H`. The last boundary visit of any canonical ray starting on this boundary supplies a good site. The set of good indices is stationary under `(1,-1)` and nonempty almost surely, hence is unbounded in both directions: a finite least or greatest index would have a translation-invariant probability distribution on `\mathbb Z`, which is impossible. Good canonical rays on either side of a prescribed boundary site coalesce and form a finite arch with the boundary staircase. Planar separation forces every sufficiently late restricted path to their common canonical tail to meet the arch. Unique restricted minimizers then follow the canonical suffix through a fixed common downstream vertex. Consequently the restricted target paths stabilize and coalesce with `G_\rho`, at both `0` and `(1,-1)`. Their common-tail passage-time difference has a finite limit `B^H_{G_\rho}(0,(1,-1))`. The displayed lower and upper bounds, for escaping targets, now prove that its positive and negative parts both have infinite expectation.

   In Appendix A.5, the reference to original Proposition 4.5 already has a reproduced argument in A.2. For an entirely internal presentation of that counterexample, take the two reference families from Theorem 6.3 and its quarter-turn and cite Lemma 6.2 for finite ancestry. Thus neither counterexample needs an original-paper theorem as a premise.

   **Refutation check and scope.** I checked whether the offending citation merely described the original argument: it explicitly supplies existence for the new heavy-tail law, so that interpretation does not remove the issue. The repair above supplies the premise. This is a local dependency repair, not a counterexample to any main theorem.

2. **MINOR — The comparison bounds in the boundary counterexample are not valid for every target.**

   **Location:** pp. 79–80, Appendix A.1, `../frozen-v1/src/appA-errata.tex:9`, particularly “These bounds hold for all targets `v`”.

   **Proved finding and counterexample.** The first bound assumes that the minimizing path from `x` takes a first edge, and therefore requires `v\ne x`. On the positive-probability event that the two `H`-edges incident to `x` have weights greater than `10` and all three edges used in the displayed bypasses defining `C_x` have their light values, one has `Y_x-C_x>10-3.3>0`. At `v=x`, however,

   \[
   T_H(x,x)-T_H(z,x)=-T_H(z,x)<0.
   \]

   This contradicts the claimed lower bound at that target. All these edge events have positive probability under the specified A1 law, and the two groups of edges are disjoint. The upper bound analogously requires `v\ne z`.

   **Full repair.** Replace “These bounds hold for all targets `v`” by “Both bounds hold for every target `v\notin\{x,z\}`”. A simple escaping ray eventually avoids both vertices, so the limit and the infinite expectation conclusions are unchanged.

   **Refutation check and scope.** Taking a nontrivial path from `x` back to `x` does not fix this: the passage time is minimized by the zero-length path. This finding concerns only the overbroad intermediate sentence; it does not refute the boundary expectation counterexample.

## Results checked and certified

Here **proved** means that I checked the mathematical argument in the frozen prose, including its stated dependencies. For Part I this is conditional only on the two expressly permitted research inputs: the classical A1 shape theorem and the companion differentiability theorem. I did not treat a registry verdict, a Lean theorem name, or an author's “proved” label as evidence for a prose step.

| Frozen results | Certification |
| --- | --- |
| Lemmas 3.1–3.3; Proposition 4.1; Lemmas 4.2–4.5 | Proved under the permitted Part I inputs. In particular the metric integrability argument does not assume an edge mean; the stationary extension need not be ergodic. |
| Lemmas 5.1–5.3; Proposition 5.4; Lemmas 6.1–6.2; Theorem 6.3 | Proved. The finite increase preserves the recorded extremes; the barrier excludes the specified entering crossing; the least-ancestor transport closes coalescence. Fixed-support convergence and finite ancestry have the stated quantifiers. |
| Lemmas 7.1–7.3; Theorem 7.4; Theorem 1.1, proved in Section 8 | Proved under the permitted Part I inputs. The two exterior conditions in Lemma 7.2 are verified before comparison, and the simultaneous all-ray conclusion uses a countable support family followed by pathwise squeezing. |
| Lemmas 9.1–9.7 | Proved under A2. Directional limits are made invariant under the full group before they are declared deterministic. The ancestry argument treats the possible single doubly infinite path separately. The variation and wedge assertions are used with their stated exterior references. |
| Lemma 10.1; Proposition 10.2; Lemma 10.3; Theorem 1.3(i)–(iv) | Proved. The one-sided support construction identifies an extreme slope, rather than identifying a general mean slope at a corner. The coalescence modification is carried through the finite-target construction; it is not asserted for an arbitrary selector. |
| Theorem 11.1; Lemmas 11.2–11.3; Proposition 11.4; Lemmas 12.1–12.4; Propositions 12.5 and 12.7; Lemma 12.6; Corollary 12.8; Lemma 12.9 | Proved. The resampling count charges a fixed recomputed output selection. Lemma 12.3 concludes only for witness suffixes in a tail-closed class. Retained-ray estimates and the endpoint envelope are uniform in rays on the stated common event. |
| Theorems 13.1–13.2; Theorem 1.2(ii) | Proved. The candidate-ray quantifier is handled by measurable failure events and countably many boundary tests; no intersection over individual candidate rays is needed. |
| Proposition 14.1; Lemma 15.1; Theorems 15.2 and 15.5; Lemmas 15.3–15.4 and 15.6; Theorem 15.7; Proposition 15.8 | Proved. The single-vector Palm construction keeps an absolutely continuous physical marginal. Strip compactness uses the finite-geodesic stability lemma where a fixed vertex must survive in a limiting arm. |
| Definition 16.1; Lemmas 16.2–16.3; Theorem 1.2(i) and Corollary 1.4, proved in Section 16 | Checked; the asserted results are proved. The corner cases include unequal endpoint scales. The expectation bound fixes the sample size before the endpoint approximation index and does not demand a probability exceeding one half. The whole-line expectation conclusion retains its positive lower bound on weights. |
| Lemmas 17.1–17.2; Proposition 17.3 | Proved. The coupling assertion is used for lawful couplings with the specified marginals. Upper caps have the correct semicontinuity and the correct monotonicity under lowering/restoration. Countably many finite connector constraints give nested compact classes. |
| Lemmas 18.1–18.2; Proposition 18.3; Lemmas 18.4–18.5; Theorem 1.3(v) | Proved. The contour measure is finite and its environment projection is absolutely continuous. Its nonzero flux supplies positive drift. Recurrence gives bounded competing defects along a subsequence; planar trapping gives the bigeodesic; integrable record returns, not raw successor averaging of an arbitrary interior ray, force zero canonical defect. |
| Theorem 1.2(iii)–(v), proved in Section 19; Remark 19.1 | Proved. Corner-interval emptiness makes all ends retained, so Proposition 11.4 supplies the stronger uniform assertion (1.5), including rays at all roots. The countable-cardinality case intersects uniqueness events only over countable `D`; the uncountable case uses the perfect-set theorem. |

I specifically checked the assembly between Sections 9–16 and 17–19. I found **no circular or forward use of Theorem 1.3(v) before Section 18**. Earlier unqualified references to Theorem 1.3 are scoped to (i)–(iv) by Section 9. Lemma 17.1 is a forward reference in earlier sections, but its proof uses only the earlier metric/order/wedge facts; it does not use gap emptiness. Section 18 uses the witness version of Lemma 12.3, the uniform endpoint envelope, the genuine corner direction, fixed-slope uniqueness, the packing estimate and capped fusion in the forms actually stated earlier.

For the last argument, I checked separately the change of parameter and level under translation; the contour flux sign; the coalescence of rays along a positive-drift contour; the induced recurrence lemma; stabilization of the predecessor in the liminf construction; and the integrability of the final record-return defect. The finite contour density bound by a local weight sum and A2(ii) justify the products of local weight sums in the integrability estimates. No ordinary-ray occupation limit with an unproved absolute continuity property is substituted for this construction.

## Appendix and exposition checks

I compared Appendix A's descriptions with the supplied AH PDF, including the displayed A2 on original p. 7, Lemma 4.6 and its use in Proposition 4.4, the backward-finiteness argument, the limit exchange in Lemma 6.7, Proposition 7.2 and Claim 7.6, the single-shift ergodic arguments, Claim 11.13, Lemma 11.8 and Proposition 9.13. The appendix correctly distinguishes an invalid inference from a false FPP statement. In particular the triangular array in A.4 refutes only the interchange of limits, not Lemma 6.7 itself. The leaf-family counterexample refutes the unrestricted family statement, while the replacement concludes only for selected witnesses. With Findings 1–2 repaired, the two assertions called false have qualifying counterexamples.

The abstract and Section 1.7 distinguish prose review, kernel checking and statement comparison. Appendix B explicitly discloses the root-0 encodings, the lack of a Borel/invariant-event assertion in the formal statements, the partial shape/metric statements, and the profile encoding. I found no internal discrepancy between those qualifications and the abstract's qualified claim. Reading these qualifications does not verify the external formalization claims.

A fresh compilation of a copy made **inside this referee folder**, with three `pdflatex -interaction=nonstopmode -halt-on-error` passes, produced an 86-page PDF. The final log has no warnings, undefined references or overfull boxes. I inspected the rendered recurrence/bigeodesic page as well as the PDF text; compilation is editorial evidence, not mathematical certification.

## What I did not check

- I did not inspect or rebuild the Lean development, print its axioms, or compare its actual declarations against the prose. The frozen packet supplies a correspondence description, not those formal proof objects. All Lean certification claims remain outside this verdict.
- I did not audit the companion differentiability manuscript or reprove the classical A1 shape theorem. They are permitted premises for this assignment. Thus this is not an independent certification of differentiability for every A1 law.
- I did not check the numbered editions/page references of every textbook citation, or certify every suggested repair to the original AH paper as a separately complete replacement manuscript. I checked the mathematical facts actually used here, the appendix's diagnoses against the supplied original, and the counterexamples as specified above.
- I did not inspect the prohibited author/editor material, old referee reports, or source manuscripts to supplement a missing argument in the frozen paper. No manuscript, registry, or shared project file was changed.

Closeout: every numbered statement in the frozen prose was read with its proof; the main dependency chain and parameter/null-set orders were checked; the two surviving findings have counterarguments considered and complete local repairs above. No heuristic supports the acceptance. Shared registration, if desired, is the registry maintainer's task and is not performed by this report.

Findings: **FATAL 0; INCOMPLETE 1; MINOR 1; EXPOSITION 0.**
