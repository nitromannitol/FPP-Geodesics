VERDICT: ACCEPT

The replacement proves the complete assertion of Lemma 17.2(i), including simultaneous coalescence of $G_r(x;\omega)$ and $G_r(y;\omega')$ for every pair of roots $x,y\in\mathbb Z^2$, for each fixed deterministic $r\in D$. Its cited inputs have the required scope and do not depend on Lemma 17.2. The later uses examined below do not require a stronger finite-modification assertion. There is one optional clarification of the statement, classified MINOR below; acceptance does not depend on it.

Checked version: the supplied `../frozen-v3/` snapshot, on 2026-11-19. The first command was `sha256sum -c SHA256SUMS` in that directory; every listed file passed. In particular:

```text
paper.pdf
05896ee43284fb148975ec20599462a6e6f341cf8467af61ec751e563f8ff68d
paper.tex
716f159394952e67e2f901b5c21318e4e164efbbfd3b9c6668d6815df3740a0c
src/p2-16-fusion.tex
2c73d751c86a00a7398c1ee669faa48f173d1117797f6fa94563df8e5f97d044
```

The proof checked is `src/p2-16-fusion.tex:30–42`, printed on PDF pages 65–66. The PDF contains the replacement, including its final all-pairs conclusion. All source locations below refer to this frozen snapshot. No internet, subagents, or other project files were used. The scope is this proof, adequacy and noncircularity of its inputs, and compatibility of its later applications; this is not an independent referee verdict on every other proof in the paper.

FATAL findings: none.

INCOMPLETE findings: none in the assigned proof or the scope of its applications.

MINOR M1 — make the roots explicit in the statement. Location: `src/p2-16-fusion.tex:25`, Lemma 17.2(i). The notation “$G_r(\omega)$ and $G_r(\omega')$ share a common tail” refers to families without displaying their roots. The proof at lines 30 and 42 explicitly establishes the stronger, unambiguous all-pairs formulation. Proposed optional fix: replace the conclusion with “almost surely, simultaneously for every $x,y\in\mathbb Z^2$, $G_r(x;\omega)$ and $G_r(y;\omega')$ share a common tail.” No proof change is needed.

**Line-by-line verification of (i).**

1. **PROVED — the common good event (line 30).** Theorem 1.3(i), `thm:families`, supplies a coalescing environmental family with common Busemann function linear to the specified $r$. Theorem 13.1, `thm:fixed`, supplies uniqueness among *all* rays linear to this fixed $r$, simultaneously at every lattice root. Intersect these full events with the metric event. A Borel full subevent is available as explained in `src/p2-09-prelim.tex:3`. Both marginals being $\mathbb P$ suffices to put both coordinates in it almost surely; neither independence nor stationarity of the coupling is required. This uses a fixed $r$, not an intersection over all of $D$.

2. **PROVED — passage-time bound (lines 32–36).** Every weight is finite and nonnegative, and $F_0$ is finite, so $\Delta<\infty$. Loop erasure produces a simple competitor with no larger $T'$-cost. Its edited edges occur at most once, giving
   \[
   T(u,w)\le T(\widehat\pi)\le T'(\widehat\pi)+\Delta
   \le T'(\pi)+\Delta.
   \]
   Taking the infimum and reversing the two environments proves the displayed bound for every pair of vertices. The proof correctly avoids applying a once-per-edge estimate to an arbitrary path with repeated edges.

3. **PROVED — choice of $m$ (line 38).** Simplicity makes $g$ eventually avoid the finite vertex set $V$. Properness of $T'$ implies $T'(y,g_j)\to\infty$: otherwise infinitely many distinct $g_j$ would lie in a finite metric ball. Thus one $m$ satisfies both requirements, including the finitely many inequalities indexed by $u\in V$. This same $m$ works for every subsequent $n$. If $F_0=\varnothing$, the conditions involving $V$ are vacuous and the argument still applies.

4. **PROVED — unchanged segment and both cases for $q$ (line 38).** Write $a=g_m$, $b=g_{m+n}$. The ray segment from (a) to (b) has unchanged cost $T'(a,b)$. A competing path avoiding $F_0$ also has unchanged cost, at least $T'(a,b)$. Otherwise split $q$ at any occurrence of a visited endpoint $u\in V$. The two subpath costs dominate the corresponding $T$-distances, even if $q$ has loops. Applying the passage-time bound to those distances gives
   \[
   \begin{aligned}
   T(q)&\ge T'(a,u)+T'(u,b)-2\Delta\\
       &\ge T'(a,b)+2\bigl(T'(y,a)-T'(y,u)-\Delta\bigr)\\
       &\ge T'(a,b).
   \end{aligned}
   \]
   The middle line uses the two triangle inequalities and the exact ray identity $T'(y,b)-T'(y,a)=T'(a,b)$. Thus the two losses of $\Delta$ really are compensated. Every prefix of $h$ minimizes in $T$, hence so does every finite subsegment. The suffix remains simple and infinite, so it is an $\omega$-ray.

5. **PROVED — Busemann comparison and uniform linearity (line 40).** Section 9 supplies existence of the Busemann limit for the newly established $\omega$-ray $h$. In $\omega'$, deleting a finite prefix of $g$ leaves its Busemann function unchanged, so the other limit is $B_r^{\omega'}$. For every pair of test vertices, the finite-target differences differ by at most $2\Delta$; taking limits yields
   \[
   |B_h^\omega(x',z)-B_r^{\omega'}(x',z)|\le2\Delta.
   \]
   This bound is uniform in the test vertices. In particular, adding a bounded error to the uniform spatial asymptote at $x'=0$ preserves its (o(|z|)) error. No interchange of a spatial supremum and a target limit is needed. This establishes linearity to $r$, not equality of the two Busemann functions.

6. **PROVED — identification and all roots (line 42).** Apply Theorem 13.1 in $\omega$ at the root $g_m$, obtaining $h=G_r(g_m;\omega)$. Its all-root event includes this environment-dependent root. Internal coalescence of the $\omega$-family then identifies its end with that of every $G_r(x;\omega)$. The argument applies pointwise to every (y) on the same pair of good configurations. It therefore gives simultaneous coalescence for every $x,y$, with no additional exceptional event for a chosen root.

**Cited statements and absence of circularity.**

- **PROVED — Theorem 1.3(i) has exactly the needed scope.** Its statement is `src/01-intro.tex:140–149`, especially line 143. “Environmental coalescing family” is defined at line 114 to include rays from all roots and almost-sure coalescence of all pairs. The common Busemann notation is explained at line 152. Its proof is in `src/p2-10-families.tex:61–65`. The relevant supporting arguments are Lemmas `lem:cocycle`, `lem:compare`, `lem:finite-ancestry`, `lem:contact`, and Proposition `prop:references`, all established in Sections 9–10 using the stated A2 assumptions and textbook facts. They do not use Lemma 17.2. In particular, the upward-modification argument constructing the reference families at lines 35–41 of that file does not invoke canonical finite-edit invariance from Section 17.
- **PROVED — Theorem 13.1 is uniqueness among arbitrary candidates.** Its statement is `src/p2-13-slopes.tex:3–4`, and its proof is lines 6–65. It quantifies over every ray at every root with the uniform Busemann asymptote to the fixed deterministic $r$, exactly as required for $h$. Its proof uses the earlier canonical family, shape/properness, finite ancestry, planar separation, boundary ergodic averages, and measurable selection. Neither the proof nor these inputs uses Lemma 17.2, Proposition 17.3, or the emptiness theorem proved in Section 18. References to later conclusions elsewhere in the same source file are not inputs to this proof.
- **PROVED — Lemma 9.1 supplies the metric facts.** Its statement and proof are `src/p2-09-prelim.tex:9–63`. Line 10 includes positive weights, finite metric balls, and unique finite geodesics; properness is justified at line 56. These suffice for the choice of $m$. The finite-edit passage-time estimate is proved anew in Lemma 17.2(i), not imported from any later result.
- **PROVED — the Section 9 Busemann facts are pathwise and simultaneous.** `src/p2-09-prelim.tex:65–73` proves existence for every ray by bounded monotone finite-target potentials, as well as common Busemann functions for coalescing representatives. These facts do not assume all rays are linear or that corner end intervals are empty. Section 9 has a forward reference to Lemma 17.1 at line 165, but Lemma 17.1's proof (`src/p2-16-fusion.tex:14–17`) uses only Section 9 order and wedge facts and does not use Lemma 17.2. This reference supplies no circular dependency. The convention at `src/p2-09-prelim.tex:3` also explicitly limits early references to Theorem 1.3 to parts (i)–(iv); its part (v) is not being used here.

**Later applications.**

1. **PROVED — Lemma 17.2(ii), `src/p2-16-fusion.tex:45`.** The needed conclusion is that the new canonical ray from the encoded root $v'$ shares the old canonical tail. This is directly covered by (i), including when the comparison uses a tail reached from another root. The perturbation is interpreted as the conditional single-edge redraw used in Lemma 12.1 (`src/p2-12-gaps.tex:7–15`), followed by restriction to the successful lowering event. For each fixed edge that redraw has both physical marginals $\mathbb P$ and changes only that edge. Restriction to a positive-probability input or success event does not resurrect a null exceptional set. One applies this for each deterministic edge before selecting or counting eligible edges; one need not claim that an adaptively selected edit preserves $\mathbb P$. Finite uniqueness then identifies the new canonical prefixes to sufficiently late vertices of the shared tail with the finite paths forced through the lowered edge. The new proof thus supplies exactly the previously required tail identification.

2. **PROVED — Proposition 17.3, `src/p2-16-fusion.tex:55–58`.** Its explicit use of Lemma 17.2 is of part (ii), for the fixed boundary slopes $a,b$. The selected interior ray is distinct from both boundary rays, so the simultaneous competing-ray conclusion applies to it even though it is selected from the environment. Its preservation of canonical boundaries uses the stated excess estimate and Theorem 13.1; the bounded Busemann comparison in (i) supplies the same linearity argument if needed. Preservation of upper caps is justified by the displayed monotonicity estimates, not by an assertion that finite edits preserve Busemann values exactly. Nothing here applies canonical-family invariance to an arbitrary interior end. The conditional redraw required by the counting lemma is within (i)'s coupling scope.

3. **PROVED — Section 18, `src/p2-17-emptiness.tex`.** Line 5 imports part (ii) for the countable skeleton (Q), together with Proposition 17.3. The concrete defect use at line 63 is along $G_a$, against the distinct fixed canonical slopes (b,-a), and is covered by (ii). The explicit conditional redraw at line 65 has the required marginals. At lines 67–75, the proof separately establishes preservation of the relevant rays and the particular Busemann equalities it needs; it does not infer those equalities from end invariance alone. Proposition 17.3 is subsequently used for all-root representatives and approximation at lines 30 and 99–101. These are consequences with the required root scope. The later contour parameter is not treated as a new deterministic slope to which (i) is simultaneously applied. The absolutely continuous physical marginals in the contour arguments preserve the full events already established; those arguments introduce no new finite-edit coupling assumption.

4. **PROVED — Section 19, `src/p2-18-proofs.tex:3–18`.** There is no direct invocation of (i). Its influence is through part (ii), fusion, and the Section 18 emptiness conclusion. The final arguments retain the distinction between fixed-slope uniqueness and simultaneous assertions: line 10 uses uniqueness for each fixed $\rho$; line 14 intersects fixed-slope events over $D$ only when $D$ is countable; line 18 fixes the direction and hence its slope. They require neither an uncountable common event for (i) nor invariance under arbitrary deterministic edits outside the good event.

All mathematical steps used to accept the replacement above are proved from the cited earlier manuscript results and the elementary estimates displayed here. No heuristic or additional conditional hypothesis is used in this verdict.
