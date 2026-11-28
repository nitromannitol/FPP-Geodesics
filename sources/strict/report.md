# Report: strict convexity of the planar FPP limit shape under weak i.i.d. hypotheses

Ahmed's project 3. Author: Claude (Opus 5.5), 2026-11-12. AI-written; **not independently refereed**. Files: `notes.md` (log and inventory), `proof.md` (proof), this report.

## 1. What is proved

**Theorem 1** (`proof.md` §1.2). Let the undirected nearest-neighbour edge weights of $\mathbb Z^2$ be i.i.d. with law $\nu$ on $[0,\infty)$, $a_0=\operatorname{ess\,inf}\nu$. Assume

- **(H$_p$)** $\mathbb E\tau^p<\infty$ for some $p>1$, and
- **(H$_0$)** $\nu(\{a_0\})<p_c^{\rm bond}(\mathbb Z^2)=\tfrac12$.

Then the time-constant unit ball is strictly convex: $\mu((1-t)x+ty)<1$ for distinct $x,y\in\partial\mathcal B$ and $t\in(0,1)$.

Status of the proof: every law-dependent step is proved in full in `proof.md` §§2–7 (percolation input, metric estimates, random lowering, calibration, roads, both bounds on $b(n)$, the gauge tail, the extraction event). The law-free contraction $b(Dn)\le\rho\,b(n)$ is R415's construction, reused with the zero-weight and slot-tie adaptations in `proof.md` §6.2; `proof.md` §7 shows statement by statement that its written proof uses the law only through the replaced statements. So the proof is **complete relative to R415's refereed contraction modules** (and R414 for the modules the two packets share). Textbook inputs: the shape theorem, finite Bernoulli BK, subcritical exponential decay with $p_c=1/2$ (only needed when $\nu(\{a_0\})\ge1/3$), and elementary measure theory/geometry.

**Open decision for the authors (not resolved here).** Whether subcritical exponential decay below $p_c$ and the bound $p_c(\mathbb Z^2)\ge1/2$ may be quoted under `../RULES.md` rule 3 remains to be decided. The second independent referee (`../strict-referee-2/referee.md`, observation on [T3]) checked the elementary case $\nu(\{a_0\})<1/3$, where the path count in `proof.md` §1.4 supplies the needed decay without [T3]. For the full stated range $\nu(\{a_0\})<1/2$, that referee's acceptance assumes [T3] is an allowed input.

## 2. Hypotheses compared

| | law regularity | moment | theorem |
|---|---|---|---|
| R415 | absolutely continuous | exponential | strictly convex |
| R414 | atomless | $\mathbb E\tau^{10000}<\infty$ | strictly convex |
| **this** | **atom at the infimum of mass $<1/2$; any other atoms** | **$\mathbb E\tau^{p}<\infty$, some $p>1$** | strictly convex |
| target (brief) | atom at the infimum $<\vec p_c\approx0.6447$ ($a_0>0$), resp. $\nu(\{0\})<1/2$ | $\mathbb E\min(\tau_1,\dots,\tau_4)^2<\infty$ | strictly convex |

New laws covered: all laws with a $(1+\varepsilon)$-moment and no atom at the infimum (all Gamma, all continuous and purely singular laws with a $(1+\varepsilon)$-moment); all finitely supported laws whose smallest atom has mass $<1/2$ (e.g. $\frac13\delta_1+\frac23\delta_2$); laws with $\nu(\{0\})\in(0,\frac12)$. For $a_0=0$, (H$_0$) is exactly the shape-theorem condition. (H$_p$) implies the Cox–Durrett moment.

## 3. What is not proved, and where the method stops

**(a) Cox–Durrett moment alone.** The one step for which I see no replacement under $\mathbb E\min(\tau_1,\dots,\tau_4)^2<\infty$ alone is the truncation bias in the moderate-deviation lower tail (`proof.md` Lemma 3.3, used in Lemma 3.5). (**[unverified remark, not used in the proof]** `proof.md` also uses the edge mean and the $p$-th moment for convenience in Lemmas 3.1(b,c), 3.2(b,c), 3.5 and 3.7; these uses can be replaced by the $L^2$ local costs of Lemma 3.1(d), but the replacements are not written out.) Lower tails come from clipping the weights at $M$, concentrating the bounded problem by entropy, and lifting; the lift costs $\mathbb E(\tau-M)_+\cdot\mathbb E|\gamma_M|$, which needs $\mathbb E\tau<\infty$ with a polynomial rate in $M$. With only a finite mean there is no rate, and every downstream union bound fails (they need polynomial rates: the selected-cut tails $n^{-m_*\vartheta}$ against $n^{2L+10}$ cells, and $N=n^L$ with $(Nn)^{\chi}=o(N)$). The natural repair for Cox–Durrett — lift each capped edge of the clipped geodesic through one of three fixed detours — is not available by the same argument: the monotone-inclusion step that makes the lifting expectation factor (`proof.md` Lemma 3.3) has no analogue, because inclusion of a capped edge in the clipped geodesic depends on the detour costs being large. (This is an unproved assessment of the route, not a proved route failure.) The following parts are already written so that they need only Cox–Durrett: the shape theorem input, the calibration (Lemma 3.8 uses only $L^2$ local costs), cut integrability (passage times instead of edge weights), cheap paths, and the law-free contraction given the interfaces.

**(b) Atoms at a positive infimum with $\tfrac12\le\nu(\{a_0\})<\vec p_c$.** The only use of the law's regularity is the positive lower bound $b(n)\ge c_0$: one route of a large parallelogram must become strictly cheaper under a change of law with bounded likelihood ratio, which needs a positive density of *lowerable* edges on that route's crossing. Weights at $a_0$ cannot be lowered. If $\nu(\{a_0\})<1/2$ the $a_0$-edges (indeed all edges below some $b_{\rm hi}>a_0$) do not percolate, and every long path has a positive density of edges above $b_{\rm hi}$ (`proof.md` Lemma 2.1, a renormalization argument). If $\nu(\{a_0\})>1/2$ they percolate, all-$a_0$ paths of every length exist, and the uniform statement over all long paths is false; at $\nu(\{a_0\})=1/2$ it is not available either (critical clusters). One would need that near-geodesic road crossings in face directions carry a positive density of edges above $a_0$ — a strict-inequality statement relating $\mu$ to $a_0$ times the chemical distance of the $a_0$-cluster. This was not attempted.

**(c) Simplicity.** The brief asked for a clean architecture. The new proof isolates the law completely (two interfaces, below) and removes several unneeded ingredients of R414/R415 (uniform two-sided box estimates, edge-weight maxima, uniqueness of geodesics, density/atomlessness assumptions, high moments). It does **not** shorten R415's law-free contraction (≈40 pages: gauges, phases, selected observations, access/tunnels, link extraction, road improvement). I found no simpler mechanism for the contraction and did not claim one.

## 4. Architecture

Contradiction scheme (OpenAI Part II strategy, as in R414/R415). A nontrivial face $[a,b]$ with support $h$ gives a stationary cocycle $\mathcal B$, $|\mathcal B|\le T$, $\mathbb E\mathcal B(0,x)=h(x)$; defect $D(\gamma)=\tau(\gamma)-\mathcal B(\gamma)\ge0$. Roads are local stationary paths in two face directions; $b(n)$ is the least mean defect per period. Then $c_0\le b(n)\le Cn^{\alpha_0}$ and $b(Dn)\le\rho\,b(n)$, $\rho<1/2$; iteration contradicts.

The law enters through exactly two interfaces:

1. **Metric interface (MI)** (`proof.md` Prop. 3.10): stretched-exponential moderate-deviation **lower** tails; single-pair **upper** tails with polynomial decay; $g-\mu\le C|z|^{\chi}$ with $\chi=8/(7+p)$; linear geodesic length; cheap paths; and $\mathbb E\max_{|y|_\infty\le L}|T(0,y)-\mu(y)|=o(L)$ for the calibration. Key observations: downstream, only *lower* deviations are ever needed uniformly over boxes; metric-graph endpoints need no edge maximum (shrink to the end vertices); the calibration mean needs only the a.s. shape theorem plus uniform integrability.
2. **Saving interface (SI)** (`proof.md` Lemma 4.3): R414's random high→low replacement on a deterministic $O(n^2)$-edge region (exact product likelihood, $\mathbb E(d\mathbb Q/d\mathbb P)^2\le e^{C\epsilon^2|\mathcal E|}$) lowers a selected old crossing by a fixed amount, because every long path has a positive density of high edges when the infimum atom is subcritical.

Dependency layers:

- **Layer 0 (textbook):** shape theorem; Bernoulli BK; subcritical exponential decay, $p_c=1/2$.
- **Layer 1 (law → interfaces), new:** Lemma 2.1 (closed edges on long paths: blocks, animals, BK-free independence) ⇒ Cor. 2.2 (high edges), Cor. 2.3 (cheap paths). Lemma 3.2 (geodesics, mean length, length tail by truncation+Chebyshev), Lemma 3.3 (lifting a clipped geodesic: monotone inclusion; $\mathbb EZ_M\le\mathbb E(\tau-M)_+\mathbb E|\gamma_M|$), Lemma 3.4 (entropy), Lemma 3.5 (asymmetric tails with explicit exponents $\chi_1=1-\frac{p-1}8$, upper exponent $\frac{p-1}8$), Lemmas 3.6–3.7 (BK for strict paths; nonrandom fluctuation $\chi=8/(7+p)$), Lemma 3.8, Props. 3.9–3.10. Lemmas 4.1–4.3.
- **Layer 2 (flat face), adapted:** Lemma 5.1 (calibration), Def. 6.1 and Lemma 6.2 (roads, period identity), Prop. 6.3 ($b(n)\le C_sn^{\alpha_0}$, $\alpha_0=\max\{\chi,\frac{3-p}2\}$), Prop. 6.4 ($b(n)\ge c_0$).
- **Layer 3 (law-free contraction), R415 verbatim** with Lemma 7.2 (gauge tail, no edge maximum) and Lemma 7.3 (extraction event $\mathsf M_n(C_K)$ for each fixed finite $C_K\ge1$, taking the maximum for any prescribed finite list of distance bounds; $\chi_L=\frac{1+\chi}2$, $L=\lceil2/(1-\chi_L)\rceil$, $m_*\vartheta>2L+10$).
- **Layer 4:** conclusion.

For $p=2$: $\chi_1=\frac78$, $\chi=\frac89$, $\alpha_0=\frac89$, $\chi_L=\frac{17}{18}$, $L=36$, $\vartheta=\frac1{18}$, $m_*>1476$.

## 5. Plan for a Lean formalization on top of `lean/AhlbergHoffman/`

Reference sizes: R413 (≈20 pp) became ≈13.4k Lean lines and R418 (17 pp) ≈14.9k, plus 13.9k lines of shared `Infra/`. The strict convexity proof is ≈15 pp of new/adapted material plus ≈40 dense pages of R415 contraction; a rough estimate is 50–70k Lean lines, three quarters of it in the contraction.

### 5.1 Inputs that already exist

| proof.md item | Lean source | action |
|---|---|---|
| [T1] shape theorem | `Infra/Shape/Theorem.lean` `exists_isShapeNorm_of_iid` | its only use of atomlessness is to get `F{0} < p_c` (`Infra/Shape/Norm.lean:188`); **generalize the hypothesis** to `F{0} < p_c` (small) |
| local costs (Lemma 3.1(d)) | `Infra/Shape/Moments.lean` (`hCost`, `vCost` = min over 4 bypasses; `L^2` bounds; locality) | reuse |
| [T2] Bernoulli BK | `Infra/BK.lean`, `Infra/BK/Core.lean`, `Infra/BK/Lift.lean` | reuse |
| Lemma 3.6 (BK for strict weighted paths) | `R413/WeightedBK/*` (equal-mass dyadic bins; **assumes atomless**) | generalize to any law via quantiles of uniforms, as in `proof.md` (moderate) |
| Lemma 2.1, Cor. 2.2, 2.3 | FPP-variance Kesten estimate under `F{0} < bondCriticalProb 1`, no moment: `Bridge/Law.lean:125` `measure_exists_isPath_walkCost_lt_le`; marked weights in `R413/Lowering/HighEdges.lean` `measure_fewHighEvent_le` | reuse under the defined $p_c$; to retain the numerical threshold $1/2$, **formalize Harris's theorem** $\theta(1/2)=0$, hence $1/2\le p_c$; add the "paths from a finite set with ≥ m edges" form (union bound + translation) |
| Lemma 3.2(a) geodesics | `Bridge/Law.lean` `ae_exists_isPath_isGeodesic` | reuse |
| Lemma 4.1 thresholds | `R413/Lowering/HighEdges.lean` `exists_thresholds` (atomless) | generalize to `ν{a_0} < p_c` (small) |
| Lemma 4.2 lowering, χ² transfer | `R413/Lowering/Coupling.lean` (`map_lowerAll`), `ChiSquare.lean` (`measure_lowered_le`) | reuse (same conventions: high $=(b_{\rm hi},\infty)$, low $=[0,a_{\rm lo}]$) |
| Lemma 4.3 saving on a crossing | `R413/Lowering/Lemma6*.lean` | adapt to a selected crossing of a deterministic region |
| Lemma 3.4 entropy | FPP-variance `IsotropicVariance/Infra/Entropy/Tensorization.lean`, `Infra/Concentration/{Herbst,BoundedDifference,ProductEntropy,Truncation}.lean` | adapt to minima over finite path families |
| Lemma 5.1 tools | `Infra/WeakLimit.lean` (tightness on countable products, closed conditions, UI convergence of integrals); `R418/Basic/Cocycle.lean` (`IsDominatedCocycle`) | reuse; `R418/Exist/Main.lean` `exist` builds a dominated cocycle but assumes A1 and differentiability, so formalize Lemma 5.1's finite-box construction instead |
| ergodic, Kingman | `Infra/Ergodic/*` | only needed inside the shape theorem |
| planar crossing | `Infra/Planar/{Square,Strip,Line}.lean` | reuse for road intersections, rectangle crossings, wall meetings |
| supporting functionals, faces | `Infra/Convex/{Basic,Smooth}.lean` (`IsSupporting`, `supp`) | add maximal face and extreme endpoints (small) |

Here $p_c$ in the Lean plan means `CurvatureVariance.bondCriticalProb 1`, defined as $\sup\{p:\theta(p)=0\}$ in FPPVariance `CurvatureVariance/Statements/Percolation/BondCriticalProb.lean:44`. The existing `bondCriticalProb_bounds` gives only $1/4\le p_c\le1$ in dimension two; it does not supply $1/2\le p_c$. Thus the planned numerical $1/2$ version requires the Harris formalization item above. This is a Lean proof obligation, separate from the open author decision about quoting [T3] in the written proof.

### 5.2 New formal content

1. **Metric interface** (Lemmas 3.2(b–d), 3.3, 3.5, 3.7, 3.8, Props. 3.9, 3.10): lifting by monotone inclusion; entropy tails; the BK skeleton and convex-polygon argument (largest single item of this layer); boundary mean by UI.
2. **Calibration** (Lemma 5.1) and scaled defect (5.2).
3. **Road class** (Def. 6.1): a structure for parametrized two-sided walks with nominal parameter, tracking, locality radius, covariance and finite period mean; the Borel coding of R415 `roads-and-gauges.tex:166–176` must be turned into a concrete measurable type (risk: this is the main design decision).
4. **Bounds on $b(n)$** (Lemma 6.2, Props. 6.3, 6.4).
5. **Contraction** (R415 §§4–10), in law-free modules with the two interface lemmas as hypotheses:
   - abstract selection lemmas (`selected-observations.tex`: sparse paths, candidates, matching, thin diagrams, row concentration, dyadic levels) — pure probability/combinatorics, independent of FPP, a good first target;
   - single-window gauge (`found:lem-finite-cell`): conditional expectation on products of independent cells (Mathlib `condExp`, `iIndepFun`);
   - interpolation, envelopes, measurable local optimizers (risk: measurable selection over finitely many route types with continuous endpoint fractions);
   - phases, templates, access, tunnels, collection;
   - link extraction (extreme-point modulus, halos, distinct-column scan, capped means);
   - road improvement (worlds, transitions, rare replacement, rescaling) and the contraction.
6. **Conclusion** (iteration and strict convexity).

### 5.3 Suggested staging

- **Stage A — sealed reduction.** Freeze a statement "contraction property ⇒ strict convexity" in which the contraction is an explicit hypothesis (a `Prop` structure on the road-class infimum $b$). Prove Layers 0–2, the two law-dependent inputs of the contraction (the metric part of Lemma 7.2 and the edge event of Lemma 7.3), and §8 under (H$_p$), (H$_0$). This yields a machine-checked reduction of strict convexity to one proposition whose remaining proof uses the law only through results already formalized in Stage A.
- **Stage B.** The abstract selection lemmas (§5.2 item 5, first bullet).
- **Stage C.** Gauges, phases, access/tunnels.
- **Stage D.** Link extraction and road improvement; discharge the contraction hypothesis of Stage A.

Prerequisite before Stage A: an independent referee of `proof.md` (new parts and the transfer table), in the repository's usual form.

## 6. Files

- `notes.md`: running log; precise law-use inventory of R415 and R414 with file:line references and the reason for each use; classification of mechanisms; target vs. proved hypotheses; obstructions.
- `proof.md`: the proof, each step labelled [P] (proved here), [T] (textbook), or [R415] (reused verbatim after the transfer check), with a self-check record (§9).

## Decision (Scott, 2026-11-13)

The percolation facts used in §8 (p_c = 1/2 for bond percolation on ℤ² and exponential decay below p_c) may be quoted as textbook theorems, with exact statements and hypotheses; the theorem therefore stands for ν({a₀}) < 1/2. These facts are to be formalized in Lean eventually so that a Lean development is unconditional.
