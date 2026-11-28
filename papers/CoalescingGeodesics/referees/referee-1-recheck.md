RECHECK: PASS

1. **First report, Finding 1 (INCOMPLETE): REPAIRED.**

   **Location:** `../../frozen-v2/src/appA-errata.tex:13` and `:15`, Appendix A.1, PDF p. 80.

   **Exact replacement anchors:** “The hypothesis of the lemma can be met for this law, without any result of~\cite{AH}”; “Put $h:=\max_{p\in\B}(p_1+p_2)>0$”; “Theorem~\ref{a1:t:sector} gives a measurable covariant coalescing family $G_\rho$”; and “Its existence and coalescence assertions hold for every measurable covariant coalescing family whose rays eventually move into $H$”.

   The invocation of AH Theorem 5.2 has been removed. Its replacement supplies both a qualifying family and an independent argument for the restricted limit. The reference at line 9 to what AH Lemma 4.6 *asserts* is a description of the statement being tested: “where it exists” makes that step explicitly conditional. The subsequent argument at line 15 establishes existence without assuming the lemma. There is no circular use of its conclusion.

   **Scope of acceptance.** This accepts a complete local repair under the same Part I premises expressly permitted in the first report: the classical A1 shape theorem and the companion differentiability theorem. The latter remains an external research premise, declared in `src/02-common.tex:17` and `src/01-intro.tex:110`; I have not independently certified it. No additional smoothness or strict convexity assumption is introduced by this repair. No registry result or AH theorem is an input to my check.

   **Proved checks of the law and the finite-target estimates.** The displayed survival function of $W$ is continuous, decreasing from 1 at 3 to 0 at infinity, and therefore specifies an atomless law on $(3,\infty)$. The mixture with the uniform law is atomless and has weights at least 1. Independence gives, for $t\ge3$,

   \[
   \mathbb P(Y_j>t)=\delta^j(3/t)^{j/2}
       (\log3/\log t)^{3j/8}.
   \]

   The tail-integral formulas yield $\mathbb E Y_4^2<\infty$ and $\mathbb E Y_2=\infty$ with exactly the logarithmic exponents printed in A.1. Thus this is an A1 law, without assuming A2 or an edge mean. The separate $1/t$ example at line 7 also satisfies A1 and fails A2(ii).

   All four displayed bypasses lie in $H$. Here $C_x$ and $C_z$ are the larger of the two respective *specified path costs*, as indicated by “along the paths”. The edges defining $C_x$ avoid the two edges defining $Y_x$, and the edges defining $C_z$ avoid the two defining $Y_z$. These give the two independence assertions actually needed. Since weights are at least 1, restricted minimizers exist: a fixed finite competitor bounds both their cost and their length. Atomlessness and independence give uniqueness simultaneously for all finite restricted endpoint pairs.

   For $v\in H\setminus\{x,z\}$, replacing the first edge of a restricted minimizer by the appropriate bypass gives exactly

   \[
   Y_x-C_x\le T_H(x,v)-T_H(z,v)\le C_z-Y_z.
   \]

   No expectation or coalescence assumption is used in these inequalities.

   **Internal results used in the changed text.** Theorem 6.3 is `src/p1-06-sector.tex:115`–134. Its statement supplies a measurable covariant coalescing family for **each fixed deterministic** supporting functional, with common Busemann function linear to that functional, on one event valid at all roots. Lemma 3.3 is `src/p1-03-metric.tex:118`–124. It explicitly says that a ray linear to $\rho$ has direction set contained in $S_\rho$; its proof at lines 125–136 derives this from tightness and the shape theorem. These are precisely the conclusions used in A.1. I checked their statement forms and the local deduction, rather than treating the previous referee's verdict as a substitute for this check.

   **Proved deduction from those internal results.** The deterministic norm ball is compact and contains a neighbourhood of zero, so $0<h<\infty$. For $y\ne0$, $y/\mu(y)\in\partial\mathcal B$, and hence $(y_1+y_2)/h\le\mu(y)$. Equality holds in a maximizing direction. Thus $\rho(y)=(y_1+y_2)/h$ is a supporting functional. On the compact unit-direction contact sector,

   \[
   u_1+u_2=h\mu(u)\ge h\min_{w\in S^1}\mu(w)>0.
   \]

   Theorem 6.3 applies to this single deterministic $\rho$. Lemma 3.3 then gives, along every selected ray, $g_{n,1}+g_{n,2}\to+\infty$. Consequently each ray eventually lies in **every** parallel inner translate of $H$, as required by AH's definition on original p. 11. This is stronger than eventual membership in $H$ alone. The family is environmental and covariant, so it meets the random-coalescing-geodesic hypothesis of the statement being refuted. No simultaneous assertion over uncountably many functionals is needed.

   **Proved check of the new “Status and use” argument.** This argument uses stationarity, coalescence, unique finite geodesics and eventual motion into all inner translates of $H$; it uses no moment estimate. The positive-weight example above supplies finite restricted minimizers directly.

   Write $p_j=(j,-j)$ and let $J$ be the indices whose family ray stays in $H$. Start a family ray at a boundary site. Its normal coordinate tends to $+\infty$, so its last visit to the boundary exists. The suffix there is the family ray at that vertex: coalescence and uniqueness of finite geodesics prohibit two family rays from separating after an intersection. This supplies a point of $J$ almost surely.

   The law of $J$ is stationary under integer shifts, by translation through $(1,-1)$. A nonempty stationary subset of $\mathbb Z$ cannot be bounded below with positive probability: its least point on that invariant event would have a translation-invariant nonzero subprobability distribution on $\mathbb Z$. The same argument applies to a greatest point. Hence $J$ is unbounded in both directions. No density assertion or ergodicity of the boundary shift is required.

   Fix a boundary site $p_j$, and choose good sites on either side. Their rays meet and then agree. The finite portions up to a common vertex form an arch across the boundary staircase. If $p_j$ lies on the arch, its canonical suffix already stays in $H$. Otherwise planar separation puts it in a finite component of the restricted graph cut off by that arch. Extra contacts of the arch with the staircase cause no problem: take the boundary excursion bracketing $p_j$, or the corresponding bounded component. Every restricted path from $p_j$ to a sufficiently late target on the common family tail must therefore hit a vertex of the finite arch.

   At any such hit, the canonical suffix to the late target stays in $H$ and is a global geodesic. It is thus also a restricted geodesic. Uniqueness forces a restricted minimizing path to follow that suffix, through a fixed downstream vertex $c_j$. Its prefix is the fixed unique restricted minimizer from $p_j$ to $c_j$. This proves stabilization and coalescence with the original family; it does not infer them from convergence of passage-time differences.

   Apply this argument at $x=0$ and $z=(1,-1)$, and choose one vertex $c$ downstream of both resulting vertices and of the merger with $G_\rho(0)$. For all sufficiently late targets $v_k$ on $G_\rho(0)$,

   \[
   T_H(x,v_k)-T_H(z,v_k)=T_H(x,c)-T_H(z,c).
   \]

   The restricted Busemann limit therefore exists, is finite, and is measurable as a limit of passage times. This proves the existence premise used earlier in A.1. The “no moment condition” clause concerns this geometric argument in the standing unique-geodesic setting; it does not assert an expectation without integrability.

   **Proved conclusion.** One can take $M=33/10$: making the three edges in either set of bypasses light gives $\mathbb P(C_x\le M)>0$ and $\mathbb P(C_z\le M)>0$. The relevant independence gives

   \[
   \begin{aligned}
   \mathbb E(B^H_{G_\rho}(0,z))^+
   &\ge \mathbb P(C_x\le M)\,\mathbb E(Y_x-M)^+=\infty,\\
   \mathbb E(B^H_{G_\rho}(0,z))^-
   &\ge \mathbb P(C_z\le M)\,\mathbb E(Y_z-M)^+=\infty.
   \end{aligned}
   \]

   Independence of the Busemann limit from the local weights is neither asserted nor needed. Its expectation is undefined, whereas $\rho(z)=0$. This is a counterexample to the expectation assertion **under A1**, not merely to an abstract inference. Its existence and coalescence premises have been supplied without AH results. Under A2, by contrast, $|B^H_G(x,z)|\le T_H(x,z)$ and a fixed two-edge connector has finite mean, which verifies the integrability sentence.

   **Changed-sentence inventory and refutation pass.** Every actual textual change in the supplied diff is covered as follows:

   | Changed sentence or clause | Check |
   | --- | --- |
   | “These bounds hold for every target $v\notin\{x,z\}$.” | Proved for targets of the restricted metric, hence $v\in H$; see Finding 2 below. |
   | “The lemma asserts that the limit along $G$ exists; where it exists…” | Correct conditional description of the target statement. The subsequent independent stabilization proof discharges existence. |
   | “The hypothesis of the lemma can be met … without any result of~\cite{AH}.” | Proved using the paper's internal Theorem 6.3, under its unchanged Part I premises. |
   | “Put $h:=\max\cdots$; then $\rho\cdots$ is a supporting functional…” | Proved by the normalization and compactness calculation above. |
   | “Theorem~\ref{a1:t:sector} gives … (Lemma~\ref{a1:l:rayb}) and eventually move into $H$.” | Both cited statements give the claimed conclusions, including AH's stronger definition of eventual motion. |
   | Expanded existence/coalescence sentence in “Status and use”. | Proved by stationary good sites, finite separation and uniqueness, as detailed above. |

   In a separate refutation pass I tested loss of uniform positivity on the contact sector, dependence of the chosen functional on the environment, sparse good sites without directional ergodicity, extra boundary contacts of the arch, and a minimizing path leaving the canonical suffix after meeting it. Compactness, determinism of the norm, the stationary least/greatest-point argument, bounded-component separation and finite-geodesic uniqueness respectively resolve these objections. I found no surviving defect. The additional proof detail above expands the printed argument; it introduces no new hypothesis or mathematical input.

2. **First report, Finding 2 (MINOR): REPAIRED.**

   **Location:** `../../frozen-v2/src/appA-errata.tex:9`, Appendix A.1, PDF p. 80.

   **Exact replacement anchor:** “These bounds hold for every target $v\notin\{x,z\}$.”

   **Proved check.** The lower bound uses a first edge from $x$ and requires $v\ne x$; the upper bound uses a first edge from $z$ and requires $v\ne z$. Both exclusions are now present. As throughout this restricted-metric paragraph, a target is a vertex of $H$. The previous counterexample at $v=x$ is therefore excluded, as is its counterpart at $v=z$. A simple escaping ray eventually avoids both vertices and eventually belongs to $H$, so both bounds pass to the restricted limit established above. No repair remains outstanding.

**New findings:** None. FATAL 0; INCOMPLETE 0; MINOR 0; EXPOSITION 0. The verdict accepts the complete Appendix A.1 repair within the stated premise envelope; it is not a fresh whole-paper verdict.

**Frozen version and verification evidence.** I first ran `sha256sum -c SHA256SUMS` in `../../frozen-v2/`: all 24 entries matched. The checked PDF SHA-256 is `d0ab760e9ec6bd3634116fe6450abd18ee4094e05a0b3317539361954c45d8fc`; the Appendix A source SHA-256 is `15d383f0149b4488d264cfca68a950c5317499d0a49530e0cd09471991fec34e`; the entry TeX SHA-256 is `716f159394952e67e2f901b5c21318e4e164efbbfd3b9c6668d6815df3740a0c`. These identify all source locations above. The first report SHA-256 is `ede12b6e979f52ea490287afa905f97f1a62941eb053c13f4477746e47298ac5`; the supplied diff SHA-256 is `738262621ea3e541f5daa1c4d1e1bd3bd5af003ab7c93bae5c5758f331e79312`.

Comparing the two manifests found no added or removed listed files and digest changes only for `paper.pdf` and `src/appA-errata.tex`. Regenerating the Appendix A unified diff reproduced every supplied hunk. I compared the diagnoses and hypothesis definitions with the supplied AH PDF, particularly original pp. 7, 11 and 13; that PDF's SHA-256 is `0c3aab9bd5df1b8277459a4b6870c433a07314acd273cefa4a8d01624351fefb`. I extracted the revised PDF text, confirmed the internal references render as Theorem 6.3 and Lemma 3.3, and inspected rendered p. 80. Three fresh `pdflatex -interaction=nonstopmode -halt-on-error` passes on a copy in `verification-build/` all succeeded, producing 86 pages; the final log contains no warnings, undefined references or overfull boxes. Compilation is editorial evidence, not proof certification. Supporting extraction, rendering and build artifacts are confined to this recheck folder.

**What I did not check.** I did not re-audit the unchanged main theorem proofs, the companion differentiability proof, the Lean development, its axioms or its prose correspondence. The existence deduction above is conditional on the unchanged Part I theorem and its explicitly declared companion premise; the geometric stabilization and expectation calculations were checked directly. I did not certify the unmodified appendix's proposed repairs as a complete replacement proof of the original AH paper, or recheck Appendix A.2–A.9. I did not read `../../CHANGES.md`, `../../RULINGS.md`, `../../work/` or the source manuscripts. I used no internet or subagents, changed no input or shared registry file, and wrote only inside the assigned recheck folder. No heuristic supports this verdict.
