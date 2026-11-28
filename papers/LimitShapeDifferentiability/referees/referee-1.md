VERDICT: ACCEPT

I accept the complete prose proof of Theorem A, including laws with atoms satisfying its stated hypotheses and both stated geometric consequences. This is an independent mathematical referee judgment about the frozen paper, relative to its explicitly permitted shape theorem, BK inequality and textbook inputs. It is not a verification of the Lean development or of the earlier OpenAI manuscript.

## Version, scope and independence

Referee: the independent Codex instance assigned to `referee-1/`, not an author of the manuscript. Date: 20 November 2026.

The object checked is `../frozen-v1/paper.pdf`, the 31-page *Differentiability of the limit shape in planar first-passage percolation*, draft dated 20 November 2026, together with `paper.tex` and all thirteen `src/*.tex` files in that frozen directory. All fifteen entries of `../frozen-v1/SHA256SUMS` passed `sha256sum -c` before the mathematical audit. In particular:

```text
paper.pdf  7172474924dfc7b9b5ccfbe3df578c4b146db3687f4caa53681e695b9c81d131
paper.tex  e80c44f738499b57eb9f51f1ff6bdc5f35a7fbcdd3fb7762023d57ce66f04572
```

The full checked manifest is recorded in `notes.md`. Locations below refer exclusively to this frozen version; page numbers are the printed PDF page numbers.

I followed `brief.md` and `../../RULES.md`. I used no internet, subagents, nested agent runs, author change log, author rulings, Lean correspondence document, work directory, other manuscript or previous referee report to reach this verdict. Project registry labels were not used as mathematical premises. All writes were inside the assigned folder. The audit included the entire mathematical text, rather than stopping after the priority sections. I made a separate adversarial recheck of the main chain after the first proof pass.

## Numbered findings

None. No FATAL, INCOMPLETE, MINOR or EXPOSITION finding survived the recheck. There is consequently no proposed repair or counterexample to a numbered statement of this version.

The following are certification evidence, not additional findings.

## Results checked and certified

**PROVED** below means that I checked the argument in this paper with its stated hypotheses and quantifiers, using only the permitted quoted inputs. **QUOTED INPUT** means that the statement is an allowed external premise; I checked its applicability, not a new proof of that theorem. The inventory contains 35 numbered mathematical environments: 32 derived assertions, two quoted theorems and one definition.

| Result | Page | Frozen source and statement line | Status and checked content |
|---|---:|---|---|
| Theorem A | 3 | `src/01-intro.tex:13` | PROVED by Theorem 3.3, Proposition 3.2 and the concluding convexity argument in Section 3.1. The hypothesis is exactly the displayed minimum-of-four second moment and mass less than (1/2) at the essential infimum. |
| Theorem 2.1 | 6 | `src/02-prelim.tex:25` | QUOTED INPUT: ordinary uniform shape theorem under the displayed moment condition and mass less than (1/2) at zero. Its applications to the original and Bernoulli laws satisfy these assumptions. |
| Lemma 2.2 | 6 | `src/02-prelim.tex:46` | PROVED: the shape theorem makes (X_\eta(v)) finite almost surely; translation invariance gives the stated uniformity in the fixed origin. |
| Theorem 2.3 | 7 | `src/02-prelim.tex:62` | QUOTED INPUT: Bernoulli BK. Its extension to repeated increasing events and to decreasing events of fair bits is justified immediately afterward. |
| Proposition 2.4 | 7 | `src/02-prelim.tex:74` | PROVED for arbitrary laws, including atoms, arbitrary finite path families and repeated families. |
| Lemma 3.1 | 8 | `src/03-corners.tex:22` | PROVED: global supporting inequalities and the one-sided thin-cone approximation follow from convexity, homogeneity and the one-sided derivatives. |
| Proposition 3.2 | 9 | `src/03-corners.tex:40` | PROVED: equality of the transverse one-sided derivatives gives full Fréchet differentiability at (u). |
| Theorem 3.3 | 9 | `src/03-corners.tex:50` | PROVED in Section 10 for each deterministic (b\in[-1,1]); no extra curvature, strict convexity or atomlessness assumption is introduced. |
| Lemma 4.1 | 11 | `src/04-planar.tex:9` | PROVED: boundary membership, finite filling and connected complement, star-connectedness, and monotonicity of filling. |
| Lemma 4.2 | 12 | `src/04-planar.tex:38` | PROVED: all corner occupancy cases give a bijection of incoming and outgoing sides. |
| Lemma 4.3 | 12 | `src/04-planar.tex:51` | PROVED: the winding-number jump argument also handles diagonal contacts; it does not require a simple Jordan boundary. |
| Corollary 4.4 | 12 | `src/04-planar.tex:59` | PROVED: the single boundary cycle gives an exterior walk of length at most (8|C|), with the asserted distance restriction. |
| Lemma 4.5 | 13 | `src/04-planar.tex:71` | PROVED: the rooted boundary-cycle count and independence within a residue class give the stated finite-length oriented-path estimate. |
| Lemma 5.1 | 14 | `src/05-usable.tex:15` | PROVED: parity independence and the star-animal enumeration give both bounds, including the infinite-cluster event. |
| Lemma 5.2 | 14 | `src/05-usable.tex:30` | PROVED: the ray-intersection union bound controls filled holes, not just bad clusters rooted at the vertex. |
| Lemma 5.3 | 14 | `src/05-usable.tex:38` | PROVED: a maximal hole has usable exterior neighbours, and small holes permit a bounded maximal choice. |
| Lemma 5.4 | 15 | `src/05-usable.tex:53` | PROVED: runs without usable vertices, directional exits and trimming, including both defect bounds. |
| Lemma 5.5 | 15 | `src/05-usable.tex:74` | PROVED: successive detours use distinct clusters meeting the original path, giving both length and distance bounds. |
| Lemma 5.6 | 16 | `src/05-usable.tex:88` | PROVED: the union bound over L-paths and the animal estimate justify the exponential failure bound and local connection cost. |
| Lemma 5.7 | 16 | `src/05-usable.tex:102` | PROVED: both directions of the local escape test are valid under their respective small-hole assumptions. |
| Lemma 6.1 | 17 | `src/06-travel.tex:5` | PROVED: a fixed number of subdivision points, the uniform shape event and positivity of the norm give the tube and passage-time bounds uniformly over deterministic endpoint pairs. |
| Lemma 6.2 | 17 | `src/06-travel.tex:28` | PROVED: a finite net, local usable connections and finite random attachments give simultaneous control of all usable endpoint pairs. No finite edge mean is used. |
| Lemma 7.1 | 18 | `src/07-fast.tex:9` | PROVED with the full stated uniformity in (s,n), polynomial upper bound on (n), both signs and lattice translates. Details below. |
| Definition 8.1 | 21 | `src/08-scales.tex:5` | CHECKED: finite strip geometry and crossing thresholds agree with their later uses. |
| Lemma 8.2 | 21 | `src/08-scales.tex:15` | PROVED uniformly for (1\le n\le Cs), treating large and bounded (n) separately. |
| Lemma 8.3 | 21 | `src/08-scales.tex:30` | PROVED even when the essential infimum or higher levels are atoms. |
| Lemma 8.4 | 21 | `src/08-scales.tex:43` | PROVED uniformly over (n\ge D_1s), using the bounded Bernoulli metric and its shape theorem. |
| Lemma 8.5 | 22 | `src/08-scales.tex:57` | PROVED: the explicit product density and its second moment give exactly the displayed inequality. |
| Lemma 8.6 | 22 | `src/08-scales.tex:72` | PROVED: conditional binomial lowering, the cubic scale and Lemma 7.1 give the claimed vanishing probability. |
| Lemma 8.7 | 23 | `src/08-scales.tex:103` | PROVED: divergence of (m_k-k), infinitely many strict records, and every required smaller-scale crossing estimate. |
| Lemma 9.1 | 24 | `src/09-grid.tex:24` | PROVED: both connection cases, endpoint-square inclusions, confinement, trial independence and the uniform error term. |
| Lemma 9.2 | 25 | `src/09-grid.tex:59` | PROVED with its stated order of quantifiers, for every allowed pair (k,m) satisfying (H_{k,m}), and for translates. |
| Lemma 10.1 | 27 | `src/10-corner.tex:35` | PROVED: block containment, bounded changes of indices and chunk displacement bounds include rounding and the last step. |
| Lemma 10.2 | 27 | `src/10-corner.tex:43` | PROVED: all greedy-extraction cases give the specified number of disjoint witnesses and the displayed defect inequalities. |
| Proposition 10.3 | 28 | `src/10-corner.tex:73` | PROVED: repeated block indices are permitted by Proposition 2.4; the enumeration and numerical bound are correct. |

### Atoms and strict inequalities

**PROVED.** In Proposition 2.4 (`src/02-prelim.tex:84–94`), the dyadic upper approximations (U_e^{(r)}\downarrow U_e) give (t_e^{(r)}\downarrow t_e) almost surely. A monotone quantile has at most countably many discontinuities, and uniform (U_e) avoids them. Flat parts from atoms do not obstruct this argument. The value (+\infty) in a top dyadic bin for an unbounded law is harmless: it disappears eventually almost surely at each of the finitely many edges. The strict inequalities satisfied by a fixed finite collection of disjoint witnesses therefore persist at a sufficiently fine level. Each witness fixes only the bits of its own edge set. Neither finite-geodesic uniqueness nor absence of ties is used.

**PROVED.** The thresholds in Lemma 8.3 exist because the distribution function is right-continuous at the essential infimum and its mass there is less than (1/2). They need not be continuity points. If the infimum has positive mass, (a_{\rm lo}=a_0) is admissible; otherwise every (a_{\rm lo}\in(a_0,b_{\rm hi})) has positive lower mass.

**PROVED.** In Lemma 8.5 (`src/08-scales.tex:65–69`), the disjoint high and low sets give

\[
 L_\epsilon=1-\epsilon\mathbf1_{(b_{\rm hi},\infty)}
       +\epsilon\frac{p_H}{p_L}\mathbf1_{[0,a_{\rm lo}]},\qquad
 \int L_\epsilon^2\,d\nu=1+\epsilon^2\left(p_H+\frac{p_H^2}{p_L}\right).
\]

This is an exact Radon–Nikodym density for atomic and non-atomic laws alike. Cauchy–Schwarz gives the displayed change-of-measure bound. In Lemma 8.6 a simple crossing can be chosen by a fixed enumeration before exposing the independent lowering variables. Its high edges are distinct, so the conditional count is binomial. The exponential estimate uses (1/2-1+e^{-1}<-1/8), correctly. At (n=s^3), (\epsilon=H_0s/n) and ( |T_0|\le100ns) give (\epsilon^2|T_0|\le100H_0^2). The fixed, possibly large density penalty is therefore compatible with the convergence to zero from Lemma 7.1.

### Finite dependence and the choices in Lemma 7.1

**PROVED.** In `src/07-fast.tex:66–70`, (G_v) uses the local escape test (\mathcal U_h), not global membership in (\mathcal C). Every test reads only edges incident to an (h)-box centred at a vertex of (\mathcal R_v). The set (T_v) described in the paper contains those edges and every edge of every path used to define the event. The global small-hole and usable-pair events appear only in the estimates of its probability, so their unbounded edge support causes no independence error.

For intersecting edge supports, the bounds on (i-i'), (j-j') imply

\[
 |v_2-v'_2|\le2A+11,\qquad |v_1-v'_1|\le4A+15.
\]

Both are less than (k_*=\lceil4A\rceil+20). Distinct sites in a common residue class consequently have disjoint edge supports. This is joint independence within the class, precisely what Lemma 4.5 needs; independence between arbitrary neighbouring sites is not asserted.

The parallel strip trials also have disjoint induced edge sets. Trimming their endpoints changes the defect by at most (2h\|f_\sigma\|), which (R1) absorbs. For links, the displacement lies on side (\sigma), with (d-2h\le x\le d+2h) and (S/3\le\sigma r\le8S/3). The chosen (D) puts it in the cone of Lemma 3.1(ii), and the tube remains inside (\mathcal R_v). The two contributions to link defect are each at most (\varepsilon s/8).

The order of choices is legitimate:

\[
 k_*\ ;\ \zeta\ ;\ N\ ;\ S_0\ ;\ \varepsilon'\ ;\ \tau\ ;\ D
 \ ;\ s_0,D_0\ ;\ s,n.
\]

After these choices, (R2) follows from an exponential hole tail times at most (C_1s^{C_0+1}) vertices; (R3) follows from Lemma 6.2 with fixed (D'). Their union bound is (\zeta/2+\zeta/4+\zeta/4=\zeta). Chaining needs only the finite-length oriented paths supplied by Lemma 4.5. With (s,n) fixed, (C_2), (\eta_2) and (W_0^-) are fixed before the chaining length tends to infinity. The resulting lower bound (1/2) for the tail probability of the finite random maximum of (X_{\eta_2}) is the stated contradiction.

### Records, the grid and Lemma 9.2

**PROVED.** In `src/08-scales.tex:94–114`, there is no assumption that crossing probabilities are monotone in length. Minimality of (m_k) and the strict record inequality are sufficient. At a record,

\[
 m_{k-j}>m_k-4j,
\]

which gives (H_{k,m}) at the lengths actually used, including the final length (1).

**PROVED.** The two cases (l_j\le w_j) and (l_j>w_j) in Lemma 9.1 both close. In the second case the trial endpoints are in `Box` before trimming; the first and last usable vertices lie in the specified end squares. The detours need not remain in the original strip, and the lemma's larger confinement region explicitly allows them. The end-square calculation has sufficient margin for both signs of (b) and for every floor error. At level (j), at most (C_{A,R}2^{5j}) cells are counted, each with failed-trial probability at most (2^{-7j}). Thus the tail is summable as (\sum_{j\ge J}2^{-2j}). The local-connection and hole errors vanish uniformly in (m\le3k) and (J).

**PROVED.** In `src/09-grid.tex:64–95`, the choices of (J), the finite coarse-pair count (N_J), and (A_J,R') all precede the use of Lemma 7.1. The entrance and exit decompositions use at most 15 intervals per level, and their total excess is bounded by (15E_Js) each. The exit construction is the same aligned interval decomposition read from its right end; it does not require a reflected probability estimate.

After trimming, both endpoints remain on the original path, so their transverse difference is at most (2Rs). Positivity of passage times therefore gives the lower longitudinal bound used to show (n'=X_2-X_1\ge l_J>0). Taking (m-k) large after (J) ensures (l_J\ge D_0s). Also (n'\le2(A+1)s^3\le s^4) for large (k). Thus Lemma 7.1 applies uniformly to every coarse pair. Its two-sign union bound is exactly

\[
 \delta_1/4+\epsilon_k+2N_J\,\delta_1/(4N_J)\le\delta_1
\]

once (k) is sufficiently large. No constant is chosen after a scale over which it was asserted to be uniform.

### The final witness count and the consequences

**PROVED.** In `src/10-corner.tex:3–15`, one sufficiently large deterministic record meets all requirements at once. The large size of (q_0^{-1}), (c_q), (C_V) or the subsequent constants affects how large this record must be, but causes no circular dependence.

The shortest-prefix extraction in Lemma 10.2 has defect between (-2\eta s) and (-\eta s), because a single step has defect at least (-C_f\ge-\eta s). A full chunk with no such prefix and defect below (\eta s) gives a witness by the separate transverse, negative longitudinal and positive longitudinal cases. In the positive longitudinal case, the last crossing of the intermediate column before the first crossing of the next column yields the required confined middle segment. If its suffix is not already a negative-defect witness, its middle defect is below (3\eta s), and the chosen (K) gives a kind-(II) witness.

Since the original path is simple, all extracted witnesses across chunks are edge-disjoint even when their blocks overlap or their block indices repeat. Proposition 2.4 therefore applies. For (t_N=\lfloor N/16\rfloor\ge1), the entropy bound and BK bound are

\[
 49^N4^N(2q_0)^{t_N}
 \le196^N392^{-16(N/16-1)}
 =392^{16}2^{-N}.
\]

For (t_N=0) the stated upper bound exceeds one. Summability gives an almost-sure assertion over all simple paths with sufficiently many chunks. The near-minimizing paths then have both (\limsup \mathcal D(P_t)/t\le0) and (\liminf \mathcal D(P_t)/t\ge\eta s/(4L)>0), a contradiction.

This proof is run for a fixed deterministic (b). Its conclusion concerns the deterministic norm. Passing from “each fixed (b)” to the deterministic theorem “every (b)” does not intersect uncountably many almost-sure events.

**PROVED.** The remainder of Section 3.1 (`src/03-corners.tex:54–63`) establishes the exact two consequences of Theorem A. Gradients of the convex norm are bounded, and their limit points are subgradients at the limiting point, so differentiability away from zero is continuous differentiability there. The radial parametrization has determinant (1/\mu(\epsilon(\vartheta))^2>0), giving a regular (C^1) curve. Every supporting line at a boundary point gives a subgradient of the norm there, and that subgradient is unique. Strict convexity is neither assumed nor concluded.

## Exposition, literature and disclosure

The descriptions of the present proof in Sections 1.3 and 3.2 agree with the detailed argument. The heavy-tail example in Section 1.1 has infinite edge mean but finite minimum-of-four second moment: its fourfold minimum has tail exponent (12/5>2). The deterministic unit-weight example correctly explains why some restriction on the lowest atom is necessary, without claiming sharpness of the threshold.

As far as I can judge from knowledge of the field, the discussions of flat edges, differentiability at the percolation-cone endpoints, and the distinction between differentiability and strict convexity are fair. The statements about the earlier OpenAI preprint and the companion papers were not independently checked against those manuscripts. They are not mathematical inputs to Sections 2–10. In particular, this proof imports no Ahlberg–Hoffman theorem or lemma.

The abstract, Section 1.4 and Appendix A consistently distinguish the prose theorem with atoms from the stated atomless Lean result. They also explicitly exclude the two geometric consequences from the claimed formalized scope and explain that statement comparison is an AI judgment. Table 1 includes all 35 numbered environments inventoried above. I found no internal expansion of formalized scope in these descriptions. This checks the disclosures' internal consistency, not their truth against the unavailable formal artifacts.

A clean local copy of the frozen sources compiled successfully through three LaTeX passes. The final log had no undefined-reference, citation, overfull or underfull warnings. Its extracted PDF text matched the frozen PDF's extracted text exactly. I also inspected rendered pages 18, 19, 24, 25, 28 and 30, including the fast-crossing diagram, grid estimates, closing contradiction and most of the correspondence table. I found no rendering defect affecting the audit.

## What I did not check

- **CONDITIONAL / unverified here:** the existence, exact statements, compilation, axiom census and dependency closure of the Lean declarations mentioned in Appendix A; the claimed historical AI comparison with them; and the expectation-limit restatement mentioned there. No Lean code or build certificate was supplied in the frozen object or used in this review.
- **Not re-proved here:** the two explicitly permitted external theorems, the standard winding-number facts and the textbook convexity, measure-theory and percolation facts. I checked their mathematical scope and their use. I did not retrieve the cited publications or verify every bibliographic detail.
- **Not compared:** the earlier OpenAI proof, any companion paper, author-side records, other proof versions or prior reviews. I make no certification of those documents.
- **Rendering limit:** the entire PDF was read through its text and source; detailed raster inspection covered the six pages listed above, not every page at full resolution.

The finite sanity check in `check_finite.py` additionally passed for all 2,628 nonempty star-connected subsets of a (3\times4) rectangle. It checks filling, boundary membership, the successor permutation, the single cycle and the exterior length bound. This is only a check against small counterexamples; the certification of Section 4 rests on its general proof.

The audit is complete within the brief's scope. No unresolved mathematical finding remains against this frozen prose proof. Finding counts: FATAL 0; INCOMPLETE 0; MINOR 0; EXPOSITION 0.
