# Errata for Ahlberg–Hoffman, and how this project handles them

This note is for mathematicians who work on planar first-passage percolation. It concerns D. Ahlberg and C. Hoffman, *Random coalescing geodesics in first-passage percolation*, arXiv:1609.02447v2 (74 pages, July 2019). We know of no later version and no journal version. The note explains which problems in its proofs matter for the main results of its Section 2, how serious each one is, and how the proofs written in this project deal with each of them. It is meant to be read in one sitting; the last section says where to read more.

**How these findings were obtained.** Every check in this project other than the Lean kernel's was done by AI agents; no person has verified these findings. This applies to the audit of the paper, the counterexamples, the repairs, our own proofs and the referee reports on them. A person should confirm any finding below before it is repeated as an established error in the paper.

**What the status words mean.** When we call a step *invalid* or *unresolved* (finding C20 is the main example), we mean that the printed inference does not follow from what precedes it. We do not mean that the statement is false. We call a statement *false* only when an explicit counterexample to the printed statement exists, and we say so each time.

**The main point.** The five main theorems are true. All five are proved in this project under A1 and under A2, by arguments that do not use the paper's lemmas as inputs, and the Lean kernel checks the formal proofs (under A1, one uniqueness clause is formalized at the origin only; the written proofs are AI-checked only; see "Our proofs" below). The errors are in the printed proofs; most of them are local and have repairs that keep the paper's argument. Two auxiliary statements are false as printed: the boundary expectation in Lemma 4.6 under A1, and Proposition 7.2. Both have replacements that cover every use in the paper. One step is unresolved: the exchange of limits in Lemma 6.7. The paper's labeling and classification theory rests on that step, so in the printed proofs every Section 2 theorem passes through it.

## Conventions and sources

- **Theorem numbers** follow the printed PDF ([arXiv:1609.02447v2](https://arxiv.org/abs/1609.02447v2)):
  - 2.1: midpoint decay, $P(0\in \mathrm{Geo}(u_k,v_k))\to 0$;
  - 2.2: no two disjoint rays and no bigeodesic in a direction of differentiability;
  - 2.4: the cardinality of $\mathcal T_0$ is almost surely constant;
  - 2.5: every ray has a Busemann function asymptotically linear to a supporting functional, with its directions in the contact arc;
  - 2.6: the realized set of functionals is a deterministic closed set $\mathcal C^\star$, with uniqueness at each $\rho\in\mathcal C^\star$.

  Number 2.3 is Definition 2.3.
- **Page numbers** are those of the PDF.
- **C01–C42** number the findings of the audit of the paper by AI agents; the detailed audit records are not included in this repository. The findings that matter for the main theorems are written out, with their counterexamples and repairs, in Appendix A of the [coalescing-geodesics paper](https://github.com/nitromannitol/FPP-Geodesics/blob/v1.0/papers/CoalescingGeodesics/paper.pdf).
- **A1** is i.i.d. continuous weights with $E[\min(t_1,\dots,t_4)^2] < \infty$. **A2** is the stationary assumption displayed on p. 7 of the paper, clauses (i)–(vii), with ergodicity under the full $\mathbb Z^2$ action.

**Our proofs referred to below.** All of them were checked by AI referees only; no person has checked them.

- **Under A1.**
  - R413 is the written proof of differentiability: it proves that the limit shape is $C^1$ for every A1 law ([sources/R413-proof.md](../sources/R413-proof.md)). It is written up as the paper [Limit shape differentiability](https://github.com/nitromannitol/FPP-Geodesics/blob/v1.0/papers/LimitShapeDifferentiability/paper.pdf).
  - R418 is the written proof of the five A1 theorems ([sources/R418-proof.tex](../sources/R418-proof.tex)). It is self-contained except for R413. It is written up as the A1 part of the [coalescing-geodesics paper](https://github.com/nitromannitol/FPP-Geodesics/blob/v1.0/papers/CoalescingGeodesics/paper.pdf).
  - R413 and R418 are also the names of the corresponding Lean namespaces.
- **Under A2**, three manuscripts:
  - The A2 midpoint manuscript proves Theorems 2.1 and 2.2: [sources/a2/combined.tex](../sources/a2/combined.tex).
  - The A2 classification manuscript proves Theorems 2.4 and 2.6, and reduces 2.5 to the emptiness of gaps at corners: [sources/a2e/proof.tex](../sources/a2e/proof.tex).
  - The A2 Theorem 2.5 manuscript proves that those gaps are empty, and Theorem 2.5: [sources/a2t/proof.tex](../sources/a2t/proof.tex).
- **In Lean.** The A1 results and the A2 results have been formalized and checked by the Lean kernel. See [README.md](../README.md). The formal statements differ from the printed ones in some conventions, listed in [ERRATA-AND-DEVIATIONS.md](ERRATA-AND-DEVIATIONS.md).

None of our proofs takes a lemma of the paper as an input. Where an argument of the paper appears in them, it is written out again, with the repair, and this note says so.

## Summary table

The last two columns say how our proofs handle each mistake: (a) we repair AH's argument, (b) we route around it, or (c) we do not need it. They also say whether the argument we use is AH's (repaired) or original.

| # | Mistake | AH location | Status | Fixable? | How our proofs handle it | Repair or original |
|---|---|---|---|---|---|---|
| 1 | Boundary expectation of the half-plane Busemann increment; "A1 reduces to A2" | Lemma 4.6, p. 13; Remark 3.1, p. 7 (C09, C03) | **False under A1** (explicit A1 law); correct under A2 | Yes: proved replacement | A1: (b), R418 Lemma `equal` uses no boundary mean. A2: does not arise | AH's crossing argument, boundary step replaced |
| 2 | Backward finiteness: a single double ray is not excluded | Prop. 4.5, pp. 11, 14 (C11) | Gap; statement true | Yes | (a) R418 Lemma `back`; same lemma under A2 | AH's statement; standard mass-transport proof |
| 3 | Portmanteau applied to non-closed events; ergodic theorem for random-cell averages | Lemmas 6.3, 6.7–6.9, Claim 9.3, pp. 21–25, 39–40 (C16, C19) | Gaps | Yes | A1: (c). A2: (a), in the classification manuscript | AH's construction, repaired |
| 4 | Dense-ray label identity: two limits exchanged without a uniform bound | Lemma 6.7, eq. (18), p. 23; also Lemmas 6.8, 8.10, 8.12 (C20) | **Unresolved**: printed inference invalid; no counterexample | Only in special cases | (c) in every proof | Original routes |
| 5 | Central geometric argument needs tail closure; wrong region in Claim 7.6 | Prop. 7.2, p. 26 (proof pp. 28–29); Claim 7.6, p. 29 (C21, C23) | **False as stated** (explicit covariant counterexample) | Yes: witness version, enough for every use | A1: (c). A2: (a), Lemma `lem:late` | AH's argument, repaired |
| 6 | Ergodicity along a single translation, under A2 | Remark 3.3, p. 8; Prop. 4.2 (9), p. 12; Lemma 9.6, p. 41; Lemma 11.4, p. 61; Damron–Hanson input to §5 (C04, C07, C26, C33) | Gaps (A2 only) | Yes | A2: (a), full-group ergodicity only. A1: does not arise | Audit repairs |
| 7 | Uniformity and the "> 1/2" bound in the midpoint count | Claim 11.13, pp. 69–70 (C38, C39) | Gaps | Yes, same conclusion | A1: (c), the case cannot occur. A2: (a) | AH's counting, repaired |
| 8 | Sector inclusion in Lemma 11.8; "linear combination of four measures" in Prop. 9.13 | Lemma 11.8, pp. 64–65; Prop. 9.13, p. 49 (C37, C31) | Inference invalid; repairs use §§8–10, hence item 4 | Only conditionally | (c): different midpoint proofs under A1 and A2 | Original |

## 1. Lemma 4.6: the boundary expectation, and the reduction of A1 to A2

**What AH state.** Lemma 4.6 (p. 13) concerns a random coalescing geodesic $G$ that eventually enters one of eight half-planes $H$. It also concerns the Busemann function $B^H_G$ of the passage metric restricted to $H$. The lemma asserts that $B^H_G(0,z)$ exists and that "for $z$ on the boundary of $H$ it equals $\rho_G(z)$ in expectation". Remark 3.1 (p. 7) says that A1 gives the remaining conditions of A2 and concludes: "It will therefore suffice to work with the conditions of **A2**."

**What is wrong.** A1 does not imply A2(ii), the moment condition $E[\omega_e^{2+\varepsilon}] < \infty$. For example, a continuous weight with $P(\omega_e > t)=1/t$ for $t\ge 1$ satisfies A1 and has infinite mean (C03).

This matters at the diagonal half-plane $H=\lbrace x_1+x_2\ge 0\rbrace $, where a boundary vertex has only two edges into $H$. The audit gives an explicit A1 law:
- with probability $0.99$ the weight is uniform on $[1,1.1]$;
- otherwise it is a heavy-tailed $W$ with $P(W > t)=(3/t)^{1/2}(\log 3/\log t)^{3/8}$ for $t\ge 3$.

For this law the minimum of four weights has a finite second moment, but the minimum of two has infinite mean. The boundary increment $B^H_G(0,z)$ has positive and negative parts that both have infinite expectation. The failure is not vacuous: the limit exists, and a random coalescing geodesic of the required kind exists (C09). The expectation in the lemma is therefore undefined.

**Status and repair.**
- **False under A1**, by explicit counterexample.
- The existence and coalescence parts of the lemma are correct.
- Under A2 the increment is integrable. The identity then needs only the constancy argument of item 6.
- The audit repairs every use of the lemma (Appendix A.1 of the [coalescing-geodesics paper](https://github.com/nitromannitol/FPP-Geodesics/blob/v1.0/papers/CoalescingGeodesics/paper.pdf)):
  - compare at the degree-four vertices $p_j=(j,1-j)$ of the zigzag boundary, where three edge-disjoint finite connectors make the increments integrable;
  - identify the mean with conditional Birkhoff averages over good boundary sites.

**What depends on it.** Lemma 4.6 is used in two places:
- the proof of Proposition 4.4 (two random coalescing geodesics with the same functional coincide);
- Lemma 9.6 (local modification).

Proposition 4.4 is used in the proof of Theorem 2.2 (§10.3), in §10.5 (Theorems 2.5 and 2.6) and in §11 (Theorem 2.1). Lemma 9.6 feeds Theorem 9.1 (coalescence). Under A1, the printed proofs of all five theorems pass through Lemma 4.6.

**How our proofs handle it: (b) routed around, keeping AH's mechanism.** R418 never uses a restricted half-plane metric or its boundary mean.
- The role of Proposition 4.4 is played by R418 Lemma `equal`: two coalescing families whose Busemann functions are asymptotic to the same $\rho$ coincide.
- Its proof is the crossing argument of AH's proof of Proposition 4.4. On the event that one family lies strictly above the other, rays from well-separated good sites on a transverse line must cross. The switched-path identity then makes the difference of the two Busemann functions increase strictly from one good site to the next.
- AH conclude from "$E[\Delta_H(k,\ell)]=0$", which is where Lemma 4.6 enters. R418 instead sums the increments with Birkhoff's theorem, conditioned on the order event. This gives linear growth, which contradicts the equal slopes.
- Integrability comes from point-to-point passage times: four edge-disjoint connecting paths give a finite second moment under A1. No edge mean is used.

The A1 part of the [coalescing-geodesics paper](https://github.com/nitromannitol/FPP-Geodesics/blob/v1.0/papers/CoalescingGeodesics/paper.pdf) takes the same route. Under A2 the problem does not arise.

**Provenance.**
- This is AH's crossing mechanism, which AH say resembles arguments of Georgiou–Rassoul-Agha–Seppäläinen and Damron–Hanson, with the boundary-mean step replaced.
- The replacement is the audit's repair of Lemma 9.6 (C26).
- R418 states that it reorganized this argument from earlier proofs written in this project, which are not included in this repository. We have not traced it further back.
- OpenAI's preprint "No bigeodesics in planar first-passage percolation" (dated September 2026) uses the paper's results as inputs. According to the introduction of the [absence-of-bigeodesics paper](https://github.com/nitromannitol/FPP-Geodesics/blob/v1.0/papers/AbsenceOfBigeodesics/paper.pdf), it replaced this step in its Appendix A. We have not compared the two replacements in detail.

## 2. Proposition 4.5: backward finiteness

**What AH state.** Proposition 4.5 (p. 11): "A random coalescing geodesic is almost surely backwards finite." That is, each vertex lies on $G(y)$ for only finitely many $y$.

The proof (p. 14) assumes that $G(0)$ is backwards infinite with positive probability. It infers that there is "a density of sites $v$ … for which $G(v)$ is backwards infinite, and consequently a density of points where two backwards infinite points coalesce", and then counts trifurcation points.

**What is wrong.** The "consequently" does not follow (C11). That a density of sites have infinitely many ancestors does not force backward-infinite chains to branch. The vertices with infinitely many ancestors could form one doubly infinite path with only finite trees attached. That configuration has no such coalescence points, and the trifurcation count does not exclude it.

**Status and repair.** Gap with a known repair; the statement is true. The repair is a mass transport on the set $I$ of vertices with infinitely many ancestors:
- send one unit from each vertex of $I$ to its successor;
- stationarity then shows that every vertex of $I$ has exactly one predecessor in $I$, so $I$ is a union of double rays;
- coalescence leaves at most one double ray;
- its last crossing of a transverse lattice line would be a translation-covariant random single vertex, which is impossible.

No single-shift ergodicity is used. The repair works under A1 and under A2.

**What depends on it.** Theorem 2.2(b) (no bigeodesic in a direction of differentiability) depends on it directly. Theorem 2.1 depends on it through Lemma 11.7.

**How our proofs handle it: (a) repaired.**
- R418 Lemma `back` is exactly this mass-transport argument.
- R418 Proposition `coal` (coalescence of the extreme rays) uses a related least-ancestor mass transport.
- Under A2, Lemma `lem:finite-ancestry` of the A2 midpoint manuscript is the same argument.

**Provenance.** The statement is AH's; AH note that similar results appear in Damron–Hanson (2014). The proof is the audit's repair, a standard mass-transport argument, not AH's trifurcation argument.

## 3. Section 6: topology of weak limits, and averages over random cells

**What AH state.** The labeling of §6 works as follows:
- for each environment, build an equal-splitting flow;
- average it over Voronoi cells $V_i$;
- pass to a weak limit $\nu$ of the laws $\nu_i$.

Several proofs then apply the Portmanteau theorem to events defined through selected rays:
- Lemma 6.7 (p. 23): "The event $A(n,\varepsilon)$ is closed, as it can be expressed as …";
- similar steps in Lemma 6.3, Lemmas 6.8–6.9 and Claim 9.3: "$D_\gamma$ is a $\nu$-continuity set", "Since this represents a closed event".

Lemma 6.7 also says that the cell average $M^i_0(\Gamma_\star,G]$ "by the ergodic theorem approaches $E[M_0(\Gamma_\star,G]]$ as $i\to\infty$ almost surely".

**What is wrong.**
- (C16) These events involve the first exit edge $\hat e_m$ of the ray $G(\omega)$. Since $G$ is only a measurable function of $\omega$, such events need not be closed, and the Portmanteau theorem does not apply as written. Limits of edge sets can also gain extra components unless connectivity to the root is kept.
- (C19) The averages are over random Voronoi cells, not over the boxes of the lattice ergodic theorem. The cited almost-sure convergence is therefore not justified.

**Status and repair.** Gaps with known repairs.
- (C16) Every $\nu_i$ has the same environment marginal $P$. Lusin's theorem then makes the countably many measurable records continuous outside a set of small $P$-probability. This gives the inequalities that the Portmanteau theorem would have given (a "common-marginal Portmanteau" lemma). Adding root-to-vertex geodesics keeps limits connected.
- (C19) Averaging over cells is an $L^1$ contraction. It sends bounded coboundaries to zero, because $P(V_i(0)\ne V_i(v))\to 0$. This gives $L^1$ convergence, and almost-sure convergence along a deterministic subsequence, which is all that is used later.

Neither repair addresses item 4.

**What depends on it.** The whole label theory of §§6 and 8, and Theorem 9.1 through Claim 9.3. In the printed proofs, that means all five theorems.

**How our proofs handle it.**
- **A1: (c) not needed.** R418 uses no flows, labels or weak limits of this kind.
- **A2: (a) repaired.** The A2 classification manuscript ([sources/a2e/proof.tex](../sources/a2e/proof.tex), section "Branching-Flow Invariants, Exact Equality C=D, and Non-Affinity in Corner Gaps") re-uses AH's equal-splitting flows with cell averages.
  - It proves a common-marginal Portmanteau lemma and uses cell averages with a random offset.
  - It uses the limiting flow label only for counterclockwise-isolated rays, where the flow stabilizes exactly at a finite depth. It therefore does not need the dense-ray identity of item 4.

**Provenance.** This is AH's construction, with both repairs.

## 4. Lemma 6.7: the dense-ray label identity (unresolved)

**What AH state.** Lemma 6.7 (p. 23) says: for $\nu$-almost every $(\omega,\varphi)$, if $(e_1,e_2,\dots)$ enumerates the edges of $G(\omega)$, then
$$\lim_n\varphi(0,e_n)=E[M_0(\Gamma_\star,G]].$$
The proof has three steps.
1. For each fixed averaging index $i$, equation (18) gives the depth limit $\lim_n\varphi_i(0,e_n)=M^i_0(\Gamma_\star,G]$.
2. The cell averages $M^i_0(\Gamma_\star,G]$ converge as $i\to\infty$.
3. The proof continues: "That $\nu_i(A(n,\varepsilon))\ge 1-\varepsilon$ for all large $i$ and $n$ is immediate from (18) and the fact that $M^i_0(\Gamma_\star,G]$ approaches $E[M_0(\Gamma_\star,G]]$."

Lemma 6.8 then deduces the identity $F(G)=E[M_0(\Gamma_\star,G]]$ between the label of a random coalescing geodesic and its flow mass.

**What is wrong.** The event $A(n,\varepsilon)$ asks the flow along $G$ to be within $\varepsilon$ of the limit at every depth $m\ge n$. The two cited facts give a depth limit for each $i$, and the limit as $i\to\infty$ of those depth limits. They do not give one depth $n$ that works for all large $i$ at once. The scalar array $a_{i,n}=1\lbrace n\le i\rbrace $, nonincreasing in $n$, shows that the inference is invalid: $\lim_i\lim_n a_{i,n}=0$, while $a_{i,n}\to 1$ as $i\to\infty$ for every $n$.

What would suffice is the uniform estimate
$$\lim_n\limsup_i E[Y_i(n)-C_i]=0,\qquad C_i=M^i_0(\Gamma_\star,G],\quad Y_i(n)=\varphi_i(0,\hat e_n(G)).$$
This estimate holds when $G$ is counterclockwise-isolated (Appendix A.4 of the [coalescing-geodesics paper](https://github.com/nitromannitol/FPP-Geodesics/blob/v1.0/papers/CoalescingGeodesics/paper.pdf)). No proof is known when $G$ is counterclockwise-dense, i.e. approximated by rays on its counterclockwise side.

**A second step with the same obstruction.**
- In the increasing-sequence case of Lemma 8.10 (pp. 34–35), the proof asserts the following: a jump between limiting labels gives positive single-source flow mass in the order interval between them, at a positive density of roots. This is not justified.
- The counterclockwise-extreme case of Lemma 8.12 (p. 35) is called analogous, although the label is defined asymmetrically.
- A repair document written by AI agents, not included in this repository, shows that a failure of this step is equivalent to a strict defect in the identity of Lemma 6.7.

**Status.** Unresolved. The printed inference is invalid, and neither the lemma nor its negation is proved. No counterexample in first-passage percolation is known, and two independent rechecks did not find one. What is known:
- The identity holds for counterclockwise-isolated $G$.
- It also holds for every $G$ approached strictly from above in the set of coalescing slopes.
- For consecutive coalescing families $G < H$ in a sector, rays strictly between them exist at all roots exactly when $c_G < F(G)$, where $c_G$ is the flow mass of $G$.
- The identity $F(G)=c_G$ is equivalent to the uniform estimate above.

The last three results come from repair documents written by AI agents, which are not included in this repository. They show that a failure can occur only at the lower end of a gap in the coalescing slopes, and exactly when rays exist inside that gap.

**What depends on it.** The chain is:
- Lemma 6.7 → Lemma 6.8 → Lemmas 6.9–6.11 (at most two rays carry a given label, at most one of them counterclockwise-isolated);
- → Corollary 7.5, Theorem 8.1 (labels of non-crossing geodesics) and Theorem 9.1(b) (coalescence);
- → the "neighboring geodesics" lemma of §10.2 and Theorems 10.8–10.11;
- → Theorems 2.2, 2.4, 2.5 and 2.6, which are proved in §10.

Proposition 9.13 and §10 are then used in §11 for Theorem 2.1. In the printed proofs, every Section 2 theorem passes through this step.

**How our proofs handle it: (c) not needed.** No proof in this project uses the labels of dense rays.
- **A1.** R413 proves that the limit shape is $C^1$. Then every boundary point has a single supporting functional, so the slope of a coalescing family directed into the contact arc of a supporting functional $\rho$ is forced to equal $\rho$.
  - Lemma `equal` (item 1) identifies the two extreme families of each contact sector.
  - Theorem `sector` gives convergence of geodesics to every target sequence in the sector.
  - A countable dense set of functionals brackets every ray, simultaneously at all roots (Theorem `allrays`).

  No labels are needed.
- **A2.** The classification manuscript uses flow labels only for isolated rays (item 3). In AH's approach, the dense case would decide whether rays can lie strictly inside a gap of the slope set at a corner. The A2 Theorem 2.5 manuscript settles that question directly: such gaps are almost surely empty ([sources/a2t/proof.tex](../sources/a2t/proof.tex), Theorem 1.1(i), proved in Section 6).

**Provenance.** Both routes are original to this project, as far as we can tell; see the provenance section below.

## 5. Proposition 7.2 and Claim 7.6: the central geometric argument

**What AH state.** Proposition 7.2 (p. 26) concerns a "translation invariant subfamily" $F(v)$ of the rays from $v$ that lie between two reference families $\Gamma_0$ and $\Gamma_1$, and a property $I$ of rays that passes to tails. Let $A(v)$ be the event that $F(v)$ contains a ray with property $I$. The proposition concludes that if $P(A(0))>0$, then almost surely "there exists $u\in\Gamma_0$ for which $A(u)\cap C(u)$ occurs", where $C(u)$ says that all of $F(u)$ lies in a cone. The proof (pp. 28–29) uses Claim 7.6, a comparison of passage times between points near the ray and points of a region outside two half-planes.

**What is wrong.** Translation covariance does not make the family closed under taking tails. The proof needs this property: it passes from a ray of $F(u)$ to its tail at a later vertex as if that tail belonged to $F$ at the new root.

Here is an explicit counterexample (C21). Call $v$ a *leaf* if $v$ lies on $\Gamma_0(w)$ for no $w\neq v$. Put
- $F(v)=\lbrace \Gamma_1(v)\rbrace $ if $v$ is a leaf, and $F(v)=\lbrace \Gamma_0(v)\rbrace $ otherwise;
- $I$ = "the Busemann function is linear to $\rho_{\Gamma_1}$".

Then $A(v)$ is the event that $v$ is a leaf, and it has positive probability. But on the positive-probability event that $0$ is not a leaf, no vertex of $\Gamma_0(0)$ is a leaf, so no $u\in\Gamma_0$ has $A(u)$. The example works already for i.i.d. uniform weights.

Claim 7.6 (p. 29) has a separate problem. For a diamond-shaped norm $c\lVert\cdot\rVert_1$, with $z=(n,\varepsilon n)$ and $y=(\varepsilon n,2\varepsilon n)$, the displayed strict inequality reverses (C23). The same claim also has a typo: $[n/2,n/2]^2$ for $[-n/2,n/2]^2$ (C22).

**Status and repair.**
- **False as stated**, by explicit counterexample.
- Repaired (Appendix A.5 of the [coalescing-geodesics paper](https://github.com/nitromannitol/FPP-Geodesics/blob/v1.0/papers/CoalescingGeodesics/paper.pdf)): assume that the family is closed under tails and that the property is measurable and covariant. Then the conclusion holds for a selected witness ray, meaning that some ray of $F(u)$ with property $I$ is confined to the cone.
- It is not known whether tail closure also gives the printed conclusion that the whole family $F(u)$ is confined.
- Claim 7.6 is repaired by using the correct region, the outer square minus the inner square $[-10\varepsilon n,10\varepsilon n]^2$, and checking both norm gaps for the diamond and its rotation.

**What depends on it.** Lemma 7.3 (labels of non-crossing families are constant), Corollary 7.5 and several lemmas of §8 depend on it. Through them, so do Theorem 8.1 and everything after it. The audit checked every application and found that each needs only the witness version.

**How our proofs handle it.**
- **A1: (c) not needed.** R418 has no analogue of this step.
- **A2: (a) repaired.** Lemma `lem:late` ("Late witnesses along rotated canonical references") of the A2 midpoint manuscript ([sources/a2/combined.tex](../sources/a2/combined.tex)) is the repaired form.
  - It is stated for a measurable, covariant, tail-closed class of rays.
  - It concludes only for witness rays.
  - In the diamond case it uses the corrected region of Claim 7.6.

  The manuscript uses it to construct covariant cuts in the set of ray ends (Lemma `lem:ideal`).

**Provenance.** This is AH's argument, with the two repairs.

## 6. Ergodicity along a single translation (A2 only)

**What AH state.** A2 (p. 7) assumes that $P$ "is ergodic with respect to translations of $\mathbb Z^2$", with (i): "$P$ has all the symmetries of $\mathbb Z^2$". Remark 3.3 (p. 8) refers to "the total ergodicity condition (i) in A2" and adds that the authors "believe that it can be replaced by P is ergodic".

Several proofs average along a single line:
- Proposition 4.2 (p. 12, equation (9)): "Using the ergodic theorem we have …", concluding $\lim_n n^{-1}B_G(0,nv)=\rho_G(v)$.
- Lemma 9.6 (p. 41): "By the ergodic theorem we find, almost surely, boundary sites $u$ and $v$".
- Lemma 11.4 (p. 61) takes an unconditional mean where stationarity gives only a conditional one.
- Section 5 imports the existence of random coalescing geodesics from Damron–Hanson (2014). Lemma 4.5 of that paper treats a frequency of good sites along a ray as deterministic.

**What is wrong.** Ergodicity under the full $\mathbb Z^2$ action does not imply ergodicity under a single translation.
- Birkhoff's theorem along one direction then gives a conditional expectation, not a constant (C04, C07, C33).
- The two-copy joining in Lemma 9.6 is stationary along the boundary but not known to be ergodic, so opposite order events may lie in different invariant components (C26).

The distinction is real. There is an A2 law with weights in $[1,10]$ and limit shape $c_0\lVert x\rVert_1$ (the *corner example*). It satisfies every displayed clause of A2 and is ergodic under $\mathbb Z^2$, but it is not ergodic under either axial shift. Its construction is in a record written by AI agents that is not included in this repository.

**Status and repair.** Gaps with known repairs; the statements survive.
- (C07) Translating by $w$ changes $B_G(0,nv)$ by $o(n)$, so the directional limit is invariant under all of $\mathbb Z^2$, hence constant; $L^1$ convergence identifies it as $\rho_G(v)$.
- (C26) Condition on a strict-order event. The two cocycles have the same deterministic drift, and the crossing difference is nonnegative with conditional mean zero.
- (C33) A mass-transport inequality replaces the unconditional mean.
- The Damron–Hanson step has a similar replacement.

Under A1 the weights are i.i.d., hence mixing, and none of this arises.

**What depends on it.** Under A2:
- Proposition 4.2 (linear Busemann function of a random coalescing geodesic) is used throughout the paper.
- Lemma 9.6 feeds Theorem 9.1.
- Lemma 11.4 feeds Theorem 2.1.
- Section 5 supplies the random coalescing geodesics on which everything is built.

**In fairness to the authors.** Remark 3.3 shows that they knew where this assumption was used and expected ergodicity of the full action to suffice. Reading A2 as total ergodicity would remove these gaps. It would also narrow the stated scope, since the corner example would be excluded.

**How our proofs handle it: (a) repaired, with our own construction of the families.**
- The A2 manuscripts assume ergodicity only for the full $\mathbb Z^2$ action and say so. The referee of the A2 Theorem 2.5 manuscript checked that single-shift ergodicity is not assumed anywhere.
- They use conditional Birkhoff averages with separate constancy arguments, as in the repairs above. R418's equal-slope comparison already "needs neither boundary moments nor ergodicity of the transverse shift".
- They construct the coalescing families themselves instead of importing them from Damron–Hanson.

**Provenance.** The repairs are the audit's. The construction of coalescing families follows the half-plane averaging technique of Damron and Hanson.

## 7. Claim 11.13: the midpoint count for polygonal shapes

**What AH state.** The proof of Theorem 2.1 splits according to the number of sides of the limit shape: "In the case when $\mathcal B$ is a polygon with a small number of sides (less than 40), this will require a much more careful analysis" (p. 58). Claim 11.13 (pp. 69–70) belongs to that case.
- Part (i) asserts bounds "for all $n\ge n_0$ and $k\ge k_0$".
- Part (ii): "Mimicking the argument of Lemma 11.4 we find $M$ large so that $P(\#S^M_{k,\ell,n}>36)>1/2$."

**What is wrong.**
- (C38) The excursion argument before (i) is for a fixed barrier index. Local convergence does not control all later excursions uniformly in $n$ and $k$.
- (C39) A positive expected density of good indices does not give a probability above $1/2$ uniformly in $k$ and $n$, and the pointwise ergodic theorem gives no rate.

**Status and repair.** Gaps with known repairs; the conclusion holds with a smaller constant (Appendix A.7 of the [coalescing-geodesics paper](https://github.com/nitromannitol/FPP-Geodesics/blob/v1.0/papers/CoalescingGeodesics/paper.pdf)).
- For (i): fix the central barrier index before choosing its excursion cutoff and the sample size, and afterwards increase only the endpoint indices.
- For (ii): if $0\le N\le M$ and $E N > M\delta/4$, then $P(N>36)\ge\delta/4-36/M > \delta/8$ once $M>288/\delta$. A fixed positive bound is all the argument needs.

**What depends on it.** Only Theorem 2.1, and only when the limit shape is a polygon with fewer than 40 sides.

**How our proofs handle it.**
- **A1: (c) not needed.** By R413 the limit shape is $C^1$, so it is not a polygon. In any case R418 does not follow AH's midpoint argument (item 8).
- **A2: (a) repaired.** The last step of the A2 midpoint proof ([sources/a2/combined.tex](../sources/a2/combined.tex), section "Unconditional Proof of Theorem … and Corollary …") does the following:
  - it translates the midpoint event to $M$ sample points;
  - it shows that at most $6\times 6=36$ indices can have both endpoints in minor wedges, since two such indices would share a merger pair;
  - it uses the first-moment bound with $M>36/\varepsilon$;
  - it chooses the parameters in a fixed order.

**Provenance.** This is AH's counting scheme, with both repairs. The manuscript does not attribute this step to AH; the match is in the structure of the argument.

## 8. Lemma 11.8 and Proposition 9.13: geometric steps in the midpoint proof

**What AH state.** Lemma 11.8 (p. 64) bounds the probability that $0\in\mathrm{Geo}(y,z)$ with $y,z$ counterclockwise between $G$ and $G'$. Its proof (p. 65) begins: "Since $G < G' < \bar G$ the intersection of the two sets $\lbrace x:\rho_G(x)\ge0\rbrace $ and $\lbrace x:\rho_{G'}(x)\ge0\rbrace $ forms an (infinite) sector of which all but finitely many points lie counterclockwise between $G$ and $G'$, almost surely."

Proposition 9.13 (p. 49), used for the final contradiction of §11, bounds the number of coalescence classes. Its proof says: "decompose $\nu$ into a linear combination of four measures".

**What is wrong.**
- (C37) The sector $\lbrace \rho_G\ge0\rbrace \cap\lbrace \rho_{G'}\ge0\rbrace $ is determined by the normals of the two functionals, not by the directions of the rays $G$ and $G'$. It need not lie between them.
- (C31) A single configuration may contain rays in several sectors, so splitting its paths by sector does not decompose its law into a mixture.

**Status and repair.** The printed inferences are invalid, and the known repairs are conditional.
- **Proposition 9.13.** The decomposition can be replaced by pushforwards under four covariant sector-deletion maps (C31). The bound on each part still uses the one-sector classification of §§8–9.
- **Lemma 11.8.**
  - The audit's repair (C37) uses the simultaneous Busemann linearity and ordering of §10, which rest on item 4.
  - A separate repair attempt, written by AI agents and not included in this repository, shows that the half-plane inclusion cannot be repaired as stated. It obtains the exclusion only under an additional cross-cut condition.
  - We know of no repair that is independent of §§8–10.

**What depends on it.** Theorem 2.1 (§11).

**How our proofs handle it: (c) not needed; different midpoint proofs.**
- **A1.** R418 proves midpoint decay directly.
  - Because the shape is $C^1$, every direction lies in a contact sector.
  - For a fixed sector, geodesics to every target sequence approaching it converge to the canonical ray, simultaneously at all roots (R418 Theorem `sector`).
  - Suppose $0\in\mathrm{Geo}(u_k,v_k)$ for infinitely many $k$. A local limit of the paths from $0$ towards $u_k$ would then make infinitely many vertices ancestors of $0$, contradicting finite ancestry (item 2).

  AH remark (pp. 58–59) that when the shape has no corners "it is possible to give a significantly shorter argument", but they do not give one. We cannot tell whether R418's argument is the one they had in mind.
- **A2.** The A2 midpoint manuscript excludes midpoint visits in two ways, followed by the count of item 7:
  - near smooth points, flat faces and sparse corners, by finite ancestry and compactness;
  - at the remaining corners, by a general-normal ordered-strip exclusion theorem and a sector-avoidance proposition.

**Provenance.** Original, as far as we can tell.

## What is original and what follows Ahlberg–Hoffman (and OpenAI)

**Taken from AH, with repairs.**
- The definitions and statements: random coalescing geodesics, contact arcs, and the five target theorems.
- The equal-slope comparison (R418 Lemma `equal` and its A2 counterparts). This is AH's crossing argument for Proposition 4.4, with the boundary-mean step replaced (item 1).
- Finite ancestry: AH's Proposition 4.5, with the mass-transport proof of the repair (item 2).
- Late witnesses under A2 (Lemma `lem:late`): AH's Proposition 7.2 and Claim 7.6, repaired (item 5).
- The single-edge resampling count under A2 (Lemma `lem:count` of the A2 midpoint manuscript). This is a corrected form of the count in AH's weight-continuity argument (§8.1), in which the ray selections in the modified and original environments may differ.
- Flow labels under A2 (classification manuscript): AH's §6 construction with the C16 and C19 repairs, used only for isolated rays (item 3).
- The midpoint count under A2: AH's Claim 11.13 with the C38 and C39 repairs (item 7).

**Original to this project, as far as the sources show.**
- **R413**: the limit shape is $C^1$ for every A1 law, with no assumption on the shape. Its text says that it takes techniques, not results, from OpenAI's proof of differentiability for Gamma weights.
- **The architecture of R418 under A1:**
  - use $C^1$ to identify slopes and drop the label theory entirely;
  - extreme rays of each contact sector;
  - identification of the extremes at a common slope;
  - convergence for all targets in a sector;
  - a countable dense set of functionals for the simultaneous statements;
  - the short midpoint argument of item 8.
- **Under A2:**
  - the general-normal ordered-strip exclusion and sector avoidance in the midpoint proof;
  - the arguments for $\mathcal C=D$ and for the constant ray count in the classification manuscript;
  - the proof that corner gaps are empty (A2 Theorem 2.5 manuscript, Section 6). It uses divergence of the excess over canonical rays, a recurrence argument that needs no ergodicity, and a covariant bigeodesic obtained from backward rays, whose existence leads to a contradiction.
- **The counterexamples** of items 1 and 5, the scalar array of item 4, and the A2 corner example of item 6.

**Other literature.**
- The construction of coalescing families by half-plane averaging follows Damron and Hanson.
- Coalescence by a finite modification of the weights goes back to Licea and Newman. R418's version uses a protected ray and a least-ancestor mass transport.
- We could not determine from the sources how much of R418's coalescence argument is adapted from Licea–Newman or from AH §9.

**OpenAI.**
- R413 generalizes the technique of OpenAI's Gamma-weight differentiability proof, as noted above.
- OpenAI's no-bigeodesics preprint takes AH Theorems 2.5–2.6, 10.8–10.11 and Proposition 4.5 as inputs. According to our AI-written report on that preprint, which is not included in this repository, it replaced the Lemma 4.6 step and flagged no other problem in the cited proofs.
- This project's proof of the absence of bigeodesics under A1 ([sources/bigeo/proof.tex](../sources/bigeo/proof.tex)) takes those inputs from R413 and R418. Its argument follows the architecture of OpenAI's proof (Sections 3–8 of the preprint), and the credit for that architecture, including the final contradiction, is OpenAI's (see the introduction of the [absence-of-bigeodesics paper](https://github.com/nitromannitol/FPP-Geodesics/blob/v1.0/papers/AbsenceOfBigeodesics/paper.pdf)).

## What remains open

1. **Lemma 6.7 in AH's own framework.** The general counterclockwise-dense case of Lemma 6.7 is open, together with the related step in Lemmas 8.10 and 8.12. Our proofs do not need it, but without it the printed proofs of the Section 2 theorems are incomplete.
   - One unrefereed observation: the last two results listed in the section on Lemma 6.7 reduce the identity for a family $G$ to the absence of rays inside the gap of coalescing slopes at $G$. Our proofs establish that absence: there are no gaps under A1, since every supporting functional is realized, and corner gaps are empty under A2.
   - Combining the two would appear to prove Lemma 6.7 for every fixed coalescing family. No one has checked this combination, or whether the hypotheses of the last three results listed in the section on Lemma 6.7 are met, and we do not claim it.
2. **The all-family conclusion of Proposition 7.2.** It is not known whether the printed conclusion holds for families closed under tails. Only the witness version is proved.
3. **Lemma 11.8 without §§8–10.** No repair of Lemma 11.8 that avoids §§8–10 is known.
4. **Human verification.** Everything here is AI-checked only; in particular, no person has checked the C20 finding. We have not asked Ahlberg or Hoffman whether they have an unpublished fix.
5. **Later papers.** Later papers that cite Theorems 2.4–2.5 now have proofs of those statements under A1 and A2, in this project. We have not checked whether each citation uses exactly the form we prove (for instance, events that may depend on a fixed direction).

## Where to read more

- The errors in the printed proofs, with the counterexamples and repairs written out: Appendix A of the [coalescing-geodesics paper](https://github.com/nitromannitol/FPP-Geodesics/blob/v1.0/papers/CoalescingGeodesics/paper.pdf) (LaTeX source: [appA-errata.tex](https://github.com/nitromannitol/FPP-Geodesics/blob/v1.0/papers/CoalescingGeodesics/src/appA-errata.tex)). The audit records behind the C-numbers and the repair documents mentioned above are not included in this repository.
- The written proofs that the Lean formalization follows: [sources](../sources/). The four papers of release v1.0 and the reports of their AI referees: [papers](https://github.com/nitromannitol/FPP-Geodesics/tree/v1.0/papers) (each paper has a `referees/` folder).
- Where the Lean formalization departs from the printed sources (AH, R418, R413): [ERRATA-AND-DEVIATIONS.md](ERRATA-AND-DEVIATIONS.md).

## All findings

The audit has 42 findings, C01–C42:
- 40 confirmed errors or omissions;
- one rejected allegation (C06: the density step in Proposition 3.4 is correct by stationary domination);
- one unresolved issue (C20, item 4).

The table lists the 41 findings other than C06, in page order, with a plain fix for each. "Item $n$" refers to the numbered sections above. Besides those eight items, the entries are local and do not affect the Section 2 theorems or the conclusions their proofs need. Several of them are described, with repairs, in Appendix A.9 of the [coalescing-geodesics paper](https://github.com/nitromannitol/FPP-Geodesics/blob/v1.0/papers/CoalescingGeodesics/paper.pdf).

| Finding | Where | What is wrong | Fix |
|---|---|---|---|
| C01 | §2, p. 3 | The passage time is called a metric, but it is only a pseudometric for some configurations (for example all weights zero). | Say pseudometric; it is a metric almost surely under the assumptions. |
| C02 | §2, p. 4 | The result attributed to Licea and Newman also assumes independent continuous weights with an exponential moment. | State their hypotheses. |
| C03 | Remark 3.1, p. 7 | "It will therefore suffice to work with the conditions of A2": A1 does not imply the moment condition A2(ii), e.g. $P(\omega_e\gt t)=1/t$ for $t\ge1$. | Treat A1 separately (item 1). |
| C04 | Remark 3.3, p. 8 | Condition (i) of A2 is lattice symmetry, not "total ergodicity"; A2 does not make single translations ergodic. | Item 6. |
| C05 | Proposition 3.4, proof, p. 9 | The cutoff changes name, the reciprocal is inverted ($100/\varepsilon$ for $\varepsilon/100$), and the neighbourhood of $z$ need not fit in the ball of radius $\vert z\vert$. | One cutoff $\varepsilon/100$; count in the ball of radius $2\vert z\vert$. |
| C08 | Proposition 4.3, p. 11 | The supporting line $\lbrace\rho_G=1\rbrace$ is written as a subset of $\mathbb R$. | $\mathbb R^2$. |
| C07 | Proposition 4.2, p. 12, eq. (9) | Birkhoff's theorem along $v$ gives a conditional expectation, not $\rho_G(v)$ (item 6). | Translating by $w$ changes $B_G(0,nv)$ by $o(n)$, so the limit is invariant under $\mathbb Z^2$, hence constant; $L^1$ convergence identifies it as $\rho_G(v)$. |
| C09 | Lemma 4.6, p. 13 | False under A1 (item 1). | Item 1. |
| C10 | Proposition 4.4, proof, p. 14 | "$z$ cannot lie on neither" of the two common prefixes. | "cannot lie on both". |
| C11 | Proposition 4.5, proof, p. 14 | Backward finiteness: the "consequently" does not follow (item 2). | Mass transport. |
| C12 | §5.1, p. 15 | The bound on $\theta_\alpha(z)$ is missing absolute values, so it does not give tightness. | Put absolute values on the coordinates. |
| C13 | Theorem 5.2, p. 16 | The linear functional $\rho$ is given codomain $\mathbb R^2$; "geodesic geodesic". | $\mathbb R$; delete the repeated word. |
| C14 | §5.2, p. 16 | The push-forward is reversed: $\beta\mapsto G_\beta(\omega)$ pushes Lebesgue measure to $\hat\nu(\omega)$, not the other way. | Reverse it. |
| C15 | §5.2, pp. 16–17 | $G_\beta$ is defined as a supremum of a set that is empty at $\beta=0$. | Prove the identities for $0\lt\beta\lt1$ and define the endpoints separately. |
| C16 | Lemmas 6.3, 6.7–6.9, Claim 9.3, pp. 21–25, 39–40 | The Portmanteau theorem is applied to events that need not be closed (item 3). | Common-marginal Lusin argument. |
| C17 | §6.5, p. 22 | The label is defined "for each ccw-isolated geodesic $g$", but it is used for all rays. | The restriction belongs to the approximants $g'$. |
| C18 | Lemma 6.6, p. 22, eq. (17) | The condition restricts the fixed ray $g$ instead of the varying ray $g'$. | Replace $g$ by $g'$. |
| C19 | Lemma 6.7, p. 23 | The ergodic theorem is cited for averages over random Voronoi cells (item 3). | $L^1$ convergence by contraction; almost surely along a subsequence. |
| C20 | Lemma 6.7, p. 23, eq. (18) | An exchange of limits that does not follow (item 4). | **Open** for counterclockwise-dense rays. |
| C21 | Proposition 7.2, pp. 26, 28 | False as stated (item 5). | Tail-closed families; witness ray. |
| C22 | Claim 7.6, p. 29 | $[n/2,n/2]^2$ is a single point (item 5). | $[-n/2,n/2]^2$. |
| C23 | Claim 7.6, proof, p. 29 | For $\mu=c\Vert\cdot\Vert_1$, $z=(n,\varepsilon n)$ and $y=(\varepsilon n,2\varepsilon n)$ the displayed strict inequality is reversed (item 5). | Take the outer square minus the inner square $[-10\varepsilon n,10\varepsilon n]^2$, and check the diamond and the square. |
| C24 | Lemma 8.3, proof, p. 31 | $T(0,v)+T(v,v_k)-T(0,v_k)$ is bounded by $2T(0,v)$, not $T(0,v)$. | Factor 2. |
| C25 | Lemma 8.10, proof, p. 35 | $g_{\alpha+}$ is written as a set where its extremal ray is meant. | Insert $\inf$. (The increasing case of this proof has the separate gap of item 4, part of C20.) |
| C27 | Proposition 9.2, proof, p. 40 | "$x_n/\vert x_n\vert\to1$". | $\to x$. |
| C26 | Lemma 9.6, proof, p. 41 | The two-copy joining is stationary along the boundary but not known to be ergodic (item 6). | Condition on a strict-order event; the two cocycles have the same deterministic drift. |
| C28 | Figure 8, caption, p. 47 | "the vertical line $\lbrace y=m\rbrace$" is horizontal. | $x=m$. |
| C29 | Theorem 9.1(b), proof, p. 48 | "at most two ccw-isolated geodesics with label $\alpha$"; Lemma 6.11 gives one, and the argument needs one. | "one". |
| C30 | §9.5, p. 49 | The definition of a shift-invariant measure on non-crossing geodesics omits the invariance of the joint law. | Require it. |
| C31 | Proposition 9.13, proof, p. 49 | "Decompose $\nu$ into a linear combination of four measures" is not a mixture (item 8). | Push-forwards under four covariant sector-deletion maps; each part still uses Sections 8–9, hence item 4. |
| C42 | Lemma 10.7, p. 54 | Direction information at one root does not give uniform control at moving mesh points. | Replace each mesh point by a nearby good vertex. |
| C32 | Theorem 10.10(b), p. 56 | Consecutive pairs that bound a large empty interval of functionals are farther apart than $2/n$. | Treat those pairs separately. |
| C40 | Lemma 11.1, pp. 59, 70 | The proof passes to a subsequence, but the statement says "for all large $k$". | State it along a subsequence. |
| C34 | Lemmas 11.2–11.3, pp. 60–61 | Adjacent sample points are exactly $\ell$ apart, outside the strict hypothesis $\vert i-j\vert\gt\ell$. | Assume $\ge\ell$; the proof needs only $\gt2\ell/3$. |
| C33 | Lemma 11.4, proof, p. 61 | An unconditional mean where stationarity gives only a conditional one (item 6). | Mass transport. |
| C35 | Lemma 11.6, proof, p. 64 | $\sup_k$ should be $\inf_k$ along a subsequence. | Extract the subsequence. |
| C36 | Lemma 11.7, proof, p. 64 | The ancestor set should contain the root. | Use $\lbrace y: 0\in G(y)\rbrace$. |
| C37 | Lemma 11.8, proof, p. 65 | The sector need not lie between the two rays (item 8). | Uses Section 10, hence item 4. |
| C38 | Claim 11.13(i), p. 69 | A bound uniform in $n$ and $k$ from an argument for one fixed index (item 7). | Fix the central index first. |
| C39 | Claim 11.13(ii), pp. 69–70 | The claim that the number $N$ of good indices among $M$ exceeds $36$ with probability above $1/2$ does not follow (item 7). | $P(N\gt36)\gt\delta/8$ once $M\gt288/\delta$, which suffices. |
| C41 | Bibliography, [BH], p. 72 | The reference has no title or identifier. | Complete it. |
