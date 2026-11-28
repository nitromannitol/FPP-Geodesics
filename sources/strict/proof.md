# Strict convexity of the planar first-passage limit shape under a $(1+)$-moment and a subcritical infimum atom

Author: Claude (Opus 5.5), 2026-11-12, for Scott Armstrong's team (Ahmed's project 3). AI-written, not independently refereed.

**Status labels.** Every step carries one of: **[P]** proved here in full; **[T]** textbook input, quoted with its exact hypotheses (§1.4); **[R415]** a statement of the refereed packet R415 (`checks/scott-regularity-generalization-2026-11-06/strict-convexity/architecture-round2/`) whose written proof is reused verbatim, after the transfer check of §7 shows that the proof uses the law only through statements proved here. No Ahlberg–Hoffman result, OpenAI result, or other research result is used. Nothing below is heuristic.

---

## 1. The theorem, its hypotheses, and the architecture

### 1.1 Setting

Let $E$ be the set of undirected nearest-neighbour edges of $\mathbb Z^2$ and let $(\tau_e)_{e\in E}$ be i.i.d. with law $\nu$ on $[0,\infty)$. For a finite walk $\gamma$, $\tau(\gamma)$ is the sum of the weights of its traversed edges, with multiplicity, and $|\gamma|$ its number of traversals. $T(x,y)=\inf_{\gamma:x\to y}\tau(\gamma)$. Write
$$a_0=\operatorname{ess\,inf}\nu=\min\operatorname{supp}\nu,\qquad m_1=\mathbb E\tau_e,\qquad g(z)=\mathbb E\,T(0,z).$$

**Hypotheses.**

- **(H$_p$)** $\mathbb E\tau_e^{\,p}<\infty$ for some $p>1$. Decreasing $p$ keeps (H$_p$) true, so we assume throughout $1<p\le 2$.
- **(H$_0$)** $\nu(\{a_0\})<p_c$, where $p_c=p_c^{\rm bond}(\mathbb Z^2)=\tfrac12$.

### 1.2 Main theorem

> **Theorem 1.** Under (H$_p$) and (H$_0$), the time-constant norm $\mu$ exists, and its unit ball $\mathcal B=\{x:\mu(x)\le1\}$ is strictly convex: for distinct $x,y\in\partial\mathcal B$ and $t\in(0,1)$, $\mu((1-t)x+ty)<1$.

Comparison. R414 assumes an atomless law with $\mathbb E\tau^{10000}<\infty$; R415 an absolutely continuous law with an exponential moment. Theorem 1 needs a moment of order $p>1$ only, and allows atoms anywhere, including an atom at the infimum of mass $<1/2$ (for $a_0=0$ this is exactly the shape-theorem condition $\nu(\{0\})<p_c$). Examples newly covered: every law with $\mathbb E\tau^{1+\varepsilon}<\infty$ and no atom at its infimum; every finitely supported law with $\nu(\{\min\operatorname{supp}\nu\})<1/2$, e.g. $\tfrac13\delta_1+\tfrac23\delta_2$; laws with $\nu(\{0\})\in(0,\tfrac12)$.

What is **not** proved: the Cox–Durrett moment alone ($\mathbb E\min(\tau_1,\dots,\tau_4)^2<\infty$) and atoms at a positive infimum with $\tfrac12\le\nu(\{a_0\})<\vec p_c$. The precise obstructions are recorded in `notes.md` §6 and `report.md`.

### 1.3 Constants and exponents used throughout

With $1<p\le2$ fixed:
$$\chi_1=1-\tfrac{p-1}8,\qquad \gamma_0=\tfrac{p-1}8,\qquad \chi=\frac{1}{1+\gamma_0}=\frac{8}{7+p},\qquad \alpha_0=\max\Big\{\chi,\frac{3-p}2\Big\}.$$
Note $\chi_1\le\chi<1$ (because $(9-p)(7+p)=64-(p-1)^2\le 64$) and $\alpha_0<1$. For $p=2$: $\chi_1=7/8$, $\chi=8/9$, $\alpha_0=8/9$. Constants $C,c$ may depend on $\nu$ (through $p$, $\mathbb E\tau^p$, $m_1$, and the percolation constants of §2) and change from line to line; dependence on further parameters is indicated by subscripts.

### 1.4 Textbook inputs

- **[T1] Shape theorem** (Auffinger–Damron–Hanson, *50 years of FPP*, Thm 2.16, conditions (2.6)–(2.7); Cox–Durrett; Kesten). If $\mathbb E\min(\tau_1,\dots,\tau_4)^2<\infty$ (four independent copies) and $\nu(\{0\})<p_c$, there is a norm $\mu$ on $\mathbb R^2$ (positive off $0$, invariant under the lattice symmetries) such that for every $\varepsilon>0$, almost surely, $|T(0,y)-\mu(y)|\le\varepsilon|y|_1$ for all but finitely many $y\in\mathbb Z^2$. (The book states eventual inclusions $(1-\varepsilon)\mathcal B\subset t^{-1}\{y+[-\frac12,\frac12]^2:T(0,y)\le t\}\subset(1+\varepsilon)\mathcal B$; applying them just above and below $t=T(0,y)$ gives the radial form.)
- **[T2] BK inequality** for finitely many independent Bernoulli variables: for decreasing events $A_1,\dots,A_k$, $\mathbb P(A_1\circ\cdots\circ A_k)\le\prod_i\mathbb P(A_i)$ (Grimmett, *Probability on Graphs*, 2nd ed., Thm 4.17; decreasing version by complementing bits; finite lists by iteration).
- **[T3] Subcritical exponential decay** (Grimmett, *Percolation*, 2nd ed., Thm 5.4; Menshikov 1986, Aizenman–Barsky 1987) together with $p_c(\mathbb Z^2)=1/2$ (Kesten 1980; Grimmett, Thm 11.11): if each edge is open independently with probability $q<p_c$, there is $\psi(q)>0$ with $\mathbb P_q(0\leftrightarrow\partial[-K,K]^2)\le e^{-\psi K}$ for all $K\ge1$. For $q<1/3$ this follows from the elementary count $\mathbb P_q(0\leftrightarrow\partial[-K,K]^2)\le\sum_{j\ge K}4\cdot3^{j-1}q^j$, so for $\nu(\{a_0\})<1/3$ the whole proof is elementary in this respect.
- **[T4] Elementary facts.** Conditional expectation and product integration; Tonelli, monotone/dominated convergence; Markov, Chebyshev, Cauchy–Schwarz, Minkowski; Borel–Cantelli; tightness and weak compactness of probability measures on countable products of Polish spaces and the closed-set inequality; Carathéodory's theorem in the plane; supporting lines of convex sets; the planar crossing property (a left–right crossing of a rectangle meets every top–bottom crossing); the variational formula $\operatorname{Ent}(Z)=\inf_{c>0}\mathbb E[Z\log(Z/c)-Z+c]$ and tensorization of entropy for independent coordinates (both reproved in R415 `metric-inputs.tex:28–65`; used in Lemma 3.4 below).

### 1.5 Architecture of the proof

Suppose $\partial\mathcal B$ contains a nontrivial segment. Take the maximal face $[a,b]\subset\partial\mathcal B$ containing it and its supporting functional $h$: $h\le\mu$, $h(a)=h(b)=1$. Then $a,b$ are extreme points of $\mathcal B$ and linearly independent, and $\mu=h$ on the cone $\mathcal C=\{\lambda a+\lambda'b:\lambda,\lambda'\ge0\}$.

1. **Calibration** (§5). A stationary cocycle $\mathcal B(x,y)$ with $|\mathcal B(x,y)|\le T(x,y)$ and $\mathbb E\mathcal B(0,x)=h(x)$. The *defect* $D(\gamma)=\tau(\gamma)-\mathcal B(\gamma_{\rm start},\gamma_{\rm end})$ is additive and $\ge0$ on every path. Under the flat-face hypothesis, travel in directions of $\mathcal C$ has zero defect *per unit length*.
2. **Roads** (§6). Local stationary random paths in two directions $A,B$ of $\mathcal C$ at spatial scale $n$; $b(n)$ is the least achievable mean defect per period (R415's class, verbatim).
3. **Lower bound** $b(n)\ge c_0>0$ (§6.4): if both road families had tiny mean defect, two routes around a large parallelogram would both be near-geodesics; lowering weights in a region crossed by only one route (a change of law with bounded likelihood second moment) makes that route strictly cheaper, contradicting near-optimality of the other. This is the **only** place where regularity of the law enters; what it needs is that every long path carries a positive density of edges whose weight can be lowered — guaranteed when the infimum atom is subcritical (§2).
4. **Upper bound** $b(n)\le Cn^{\alpha_0}$ (§6.3) and **contraction** $b(Dn)\le\rho\,b(n)$, $\rho<1/2$ (§7; R415's construction). The contraction is law-free given the *metric interface* (Prop. 3.10): moderate-deviation lower tails, single-pair upper tails, a rate for $g-\mu$, linear geodesic length, and the boundary mean for the calibration. The moment hypothesis enters only through the metric interface. Its essential use is the truncation bias of Lemma 3.3. **[unverified remark, not used in the proof]** Its other uses (the mean $m_1$ in Lemmas 3.1(b,c), 3.2(b) and 3.5, and the $p$-th moment in the length tail Lemma 3.2(c)) are for convenience and could be replaced by the local costs of Lemma 3.1(d), which need only the Cox–Durrett moment (replacements not written out).
5. Iterating 4 against 3 is a contradiction (§8).

The law therefore enters through exactly two interfaces:

- **(MI) metric interface** = Proposition 3.10 (with Lemma 3.2 and Corollary 2.3);
- **(SI) saving interface** = Lemma 4.3.

---

## 2. Percolation input: long paths have many closed edges

Throughout this section each edge is *open* independently with probability $q<p_c$ and *closed* otherwise. A path is self-avoiding if it visits no vertex twice.

**Lemma 2.1 [P, using T3].** There are $\theta,c>0$ and $C<\infty$, depending only on $q$, such that for every finite $V\subset\mathbb Z^2$ and every integer $m\ge1$,
$$\mathbb P\big(\exists\text{ a self-avoiding path from }V\text{ with }m'\ge m\text{ edges, fewer than }\theta m'\text{ of them closed}\big)\le C|V|e^{-cm}.$$

*Proof.* Fix an integer $K\ge1$ (chosen below). For $z\in K\mathbb Z^2$ let $\Lambda_z=z+\{0,\dots,K-1\}^2$ (a *block*) and $\hat\Lambda_z=z+\{-K,\dots,2K-1\}^2$. Let $\partial_{\rm in}\hat\Lambda_z$ be the vertices of $\hat\Lambda_z$ having a neighbour outside $\hat\Lambda_z$; it is disjoint from $\Lambda_z$. Call $z$ *bad* if some open path using only edges with both endpoints in $\hat\Lambda_z$ joins $\Lambda_z$ to $\partial_{\rm in}\hat\Lambda_z$. Such a path from $x\in\Lambda_z$ reaches $\ell^\infty$-distance $K$ from $x$, so by [T3]
$$\varepsilon_K:=\mathbb P(z\text{ bad})\le K^2e^{-\psi K}\longrightarrow0.$$
The event $\{z\text{ bad}\}$ depends only on edges inside $\hat\Lambda_z$; hence bad events of blocks whose indices $z/K$ differ by at least $3$ in $\ell^\infty$ are independent.

*Counting.* Identify blocks with $z/K\in\mathbb Z^2$. A connected set of $j$ sites of $\mathbb Z^2$ containing a given site is determined by a depth-first traversal of a spanning tree, a closed walk of $2(j-1)$ unit steps; there are at most $16^j$ such sets. Among any $i$ sites, at least $i/9$ lie in one coset of $3\mathbb Z^2$, and their bad events are independent. Therefore, for a fixed block $b_0$,
$$\mathbb P\big(\exists\text{ connected }\mathcal S\ni b_0,\ |\mathcal S|=j,\ \text{at least }j/2\text{ bad blocks in }\mathcal S\big)\le16^j\,2^j\,\varepsilon_K^{\,j/18}\le e^{-j}$$
once $K$ is fixed so large that $32\,\varepsilon_K^{1/18}\le e^{-1}$. Let $G_m(b_0)$ be the event that every connected $\mathcal S\ni b_0$ with $|\mathcal S|\ge(m+1)/K^2$ contains fewer than $|\mathcal S|/2$ bad blocks. Summing, $\mathbb P(G_m(b_0)^c)\le2e^{-m/K^2}$; and $G_m(b_0)\subset G_{m'}(b_0)$ for $m'\ge m$.

*Geometry.* Let $\gamma$ be a self-avoiding path from $v$ with $m'\ge m$ edges, and let $\mathcal S$ be the set of blocks it visits. It contains $\operatorname{block}(v)$, is connected (consecutive vertices lie in equal or adjacent blocks), and $|\mathcal S|\ge(m'+1)/K^2$ because $\gamma$ has $m'+1$ distinct vertices and a block has $K^2$. Let $z\in\mathcal S$ be good and $t_z$ the first time $\gamma$ is in $\Lambda_z$. Either $\gamma$ visits $\partial_{\rm in}\hat\Lambda_z$ after $t_z$ — then the segment from $t_z$ to the first such visit stays in $\hat\Lambda_z$ and, $z$ being good, contains a closed edge with both endpoints in $\hat\Lambda_z$ — or $\gamma$ ends inside $\hat\Lambda_z$, which happens for at most $9$ blocks. An edge has both endpoints in $\hat\Lambda_z$ for at most $9$ blocks $z$. Hence on $G_m(\operatorname{block}(v))$,
$$\#\{\text{closed edges of }\gamma\}\ \ge\ \frac{|\mathcal S|/2-9}{9}\ \ge\ \frac{m'+1}{18K^2}-1\ \ge\ \frac{m'}{36K^2}\qquad(m'\ge36K^2).$$
Take $\theta=1/(36K^2)$ and $c=1/K^2$; for $m<36K^2$ enlarge $C$. A union over $v\in V$ finishes the proof. $\square$

**Corollary 2.2 (high edges) [P].** Assume (H$_0$). Choose $b_{\rm hi}>a_0$ with $\nu([0,b_{\rm hi}])<p_c$ (possible since $\nu([0,b])\downarrow\nu([0,a_0])=\nu(\{a_0\})$ as $b\downarrow a_0$). There are $\theta_1,c,C>0$ such that for every finite $V$ and $m\ge1$, except on an event of probability $\le C|V|e^{-cm}$, every self-avoiding path from $V$ with $m'\ge m$ edges has at least $\theta_1m'$ *high* edges, i.e. edges with $\tau_e>b_{\rm hi}$.

*Proof.* Lemma 2.1 with "open" $=\{\tau_e\le b_{\rm hi}\}$, $q=\nu([0,b_{\rm hi}])<p_c$. (This is Kesten's estimate for the Bernoulli weights $\mathbf 1\{\tau_e>b_{\rm hi}\}$; same convention as R413 (5.1)/(5.4) and R414 `law:levels`.) $\square$

**Corollary 2.3 (cheap paths) [P].** Assume (H$_0$). There are $\varepsilon_0,c>0$, $C<\infty$, $M_0\ge1$ such that for every finite $V$, $m\ge1$, and for the weights $\tau^{(M)}=\tau\wedge M$ with any $M\in[M_0,\infty]$ (where $\tau^{(\infty)}=\tau$),
$$\mathbb P\big(\exists\text{ self-avoiding path from }V\text{ with }m'\ge m\text{ edges and }\tau^{(M)}\text{-cost}\le\varepsilon_0m'\big)\le C|V|e^{-cm}.$$

*Proof.* If $a_0>0$, take $\varepsilon_0=a_0/2$, $M_0=a_0+1$: every edge has $\tau^{(M)}\ge a_0$, so the event is empty. If $a_0=0$, (H$_0$) says $\nu(\{0\})<p_c$; choose $\delta\in(0,1]$ with $\nu([0,\delta])<p_c$ and declare $e$ open iff $\tau_e\le\delta$. For $M\ge M_0:=2$, $\{\tau_e\wedge M>\delta\}=\{\tau_e>\delta\}$. A path with $m'$ edges and cost $\le\varepsilon_0m'$, $\varepsilon_0:=\theta\delta/2$, has fewer than $\theta m'$ closed edges, since each closed edge costs more than $\delta$. Apply Lemma 2.1. $\square$

---

## 3. Metric estimates under (H$_p$) and (H$_0$)

### 3.1 Shape theorem and local costs

**Lemma 3.1 [P from T1].** (a) $\mathbb E\min(\tau_1,\dots,\tau_4)^2<\infty$ and $\nu(\{0\})<p_c$; hence [T1] applies and gives the norm $\mu$.
(b) $T(0,kz)/k\to\mu(z)$ almost surely and in $L^1$, for each $z\in\mathbb Z^2$.
(c) $g$ is subadditive and $\mu(z)\le g(z)\le m_1|z|_1$.
(d) *Local costs.* For $u\in\mathbb Z^2$ and $i\in\{1,2\}$ let $\ell_i(u)$ be the least $\tau$-cost among the following four edge-disjoint paths from $u$ to $u+e_i$ (written for $i=1$; rotate for $i=2$): the edge itself; $u,u+e_2,u+e_1+e_2,u+e_1$; $u,u-e_2,u+e_1-e_2,u+e_1$; and $u,u-e_1,u-e_1+e_2,u-e_1+2e_2,u+2e_2,u+e_1+2e_2,u+2e_1+2e_2,u+2e_1+e_2,u+2e_1,u+e_1$. Then $T(u,u+e_i)\le\ell_i(u)$, $\ell_i(u)$ depends only on edges with both endpoints within $\ell^\infty$-distance $2$ of $u$ (so $\ell_i(u),\ell_{i'}(u')$ are independent when $|u-u'|_\infty\ge5$), and $\mathbb E\ell_i(u)^2<\infty$.

*Proof.* (a) $\mathbb P(\min>t)=\mathbb P(\tau>t)^4\le(\mathbb E\tau^p)^4t^{-4p}$ and $4p>2$. If $a_0=0$, (H$_0$) is $\nu(\{0\})<p_c$; if $a_0>0$, $\nu(\{0\})=0$. (b) A.s. convergence is [T1]. $T(0,kz)\le S_k$, the cost of $k$ translated copies of a fixed coordinate path; $S_k/k$ is an average of $k$ i.i.d. integrable variables, hence uniformly integrable; so is $T(0,kz)/k$, and $L^1$ convergence follows. (c) Subadditivity of $g$ is the triangle inequality and translation invariance; $g(kz)\le kg(z)$ and $g(kz)/k\to\mu(z)$ by (b); $g(z)\le m_1|z|_1$ by a coordinate path. (d) The four paths are edge-disjoint and have at most $9$ edges each, so $\mathbb P(\ell_i>t)\le\prod_{k=1}^4\mathbb P(\tau(\pi_k)>t)\le(9\mathbb P(\tau>t/9))^4$ and $\mathbb E\ell_i^2=\int_0^\infty2t\,\mathbb P(\ell_i>t)\,dt\le C\int_0^\infty t\,\mathbb P(\tau>t)^4dt<\infty$ by (a). $\square$

### 3.2 Geodesics, mean length, length tails

Fix once and for all a total order on finite step-sequences. For $M\in[M_0,\infty]$, let $T_M$, $g_M$ be passage times and their means for $\tau^{(M)}$, and let $\gamma_M(x,y)$ be the first self-avoiding $\tau^{(M)}$-minimizer from $x$ to $y$ in this order (relative to $x$); $\gamma=\gamma_\infty$. Ties are allowed.

**Lemma 3.2 [P].**
(a) For each $M\in[M_0,\infty]$, a.s. minimizers exist for all pairs; $\gamma_M(x,y)$ is measurable and $\gamma_M(x+u,y+u)(\omega)=u+\gamma_M(x,y)(\theta_u\omega)$.
(b) $\mathbb E|\gamma_M(0,z)|\le C_\ell(|z|_1+1)$ uniformly in $M\in[M_0,\infty]$.
(c) With $K_{\rm geo}=4m_1/\varepsilon_0$, for $z\ne0$, $R=|z|_1$ and $m\ge K_{\rm geo}R$: $\ \mathbb P(|\gamma(0,z)|\ge m)\le C\,R\,m^{-p}+Ce^{-cm}$.
(d) For fixed $z\ne0$, a.s. $|\gamma(0,Nz)|\le(2\mu(z)/\varepsilon_0)N$ for all large $N$.

*Proof.* (a) By Corollary 2.3 and Borel–Cantelli, a.s. for each vertex $x$ there is $m_x(\omega)<\infty$ such that every self-avoiding path from $x$ with $m'\ge m_x$ edges has $\tau^{(M)}$-cost $>\varepsilon_0m'$. Loop erasure does not increase cost. Hence, for every $t$, the self-avoiding paths from $x$ of cost $\le t$ have fewer than $\max\{m_x,t/\varepsilon_0\}$ edges and form a finite set; since loop erasure maps every walk from $x$ to $y$ to a self-avoiding one of no larger cost, a minimizer exists. Covariance of the order gives the last claim.
(b) If $|\gamma_M(0,z)|\ge m$ then either $T_M(0,z)>\varepsilon_0m$ or there is a self-avoiding path from $0$ with $\ge m$ edges and cost $\le\varepsilon_0m$. With $S_z$ the $\tau$-cost of a fixed coordinate path from $0$ to $z$, $T_M\le S_z$; so $\mathbb P(|\gamma_M|\ge m)\le\mathbb P(S_z>\varepsilon_0m)+Ce^{-cm}$, and summing over $m$ gives $\le\mathbb ES_z/\varepsilon_0+C=m_1R/\varepsilon_0+C$.
(c) As in (b), $\mathbb P(|\gamma|\ge m)\le\mathbb P(S_z>\varepsilon_0m)+Ce^{-cm}$. Put $t=\varepsilon_0m/2\ge2m_1R=2\mathbb ES_z$. Writing $S_z=\sum_{k\le R}\tau_k$,
$$\mathbb P(S_z>\varepsilon_0m)\le R\,\mathbb P(\tau>t)+\mathbb P\Big(\sum_k(\tau_k\wedge t-\mathbb E[\tau_k\wedge t])>t\Big)\le R\frac{\mathbb E\tau^p}{t^p}+R\frac{\mathbb E[(\tau\wedge t)^2]}{t^2}\le 2R\,\mathbb E\tau^p\,t^{-p},$$
using $\mathbb E[(\tau\wedge t)^2]\le t^{2-p}\mathbb E\tau^p$ ($p\le2$).
(d) By Lemma 3.1(b), $T(0,Nz)\le2\mu(z)N$ for large $N$; on the event of (a) for $x=0$, the geodesic then has fewer than $\max\{m_0(\omega),2\mu(z)N/\varepsilon_0\}$ edges. $\square$

### 3.3 Lifting a clipped geodesic

**Lemma 3.3 [P].** For $M\in[M_0,\infty)$, $z\ne0$, put $Z_M=\sum_{e\in\gamma_M(0,z)}(\tau_e-M)_+$. Then
$$T_M(0,z)\le T(0,z)\le T_M(0,z)+Z_M,\qquad\mathbb EZ_M\le\mathbb E(\tau-M)_+\,\mathbb E|\gamma_M(0,z)|\le C\,|z|_1\,M^{1-p},$$
and in particular $0\le g(z)-g_M(z)\le C|z|_1M^{1-p}$.

*Proof.* The pointwise bounds: $\tau^{(M)}\le\tau$, and $\gamma_M$ is a competitor for $T$ with $\tau(\gamma_M)=T_M+Z_M$.

Fix an edge $e$ and let $\mathcal G_e=\sigma(\tau_f\wedge M:f\ne e)$. Replacing $\tau_e\wedge M$ by any $u\in[0,M]$ changes every path cost by at most $M$; so for every such $u$ all minimizers from $0$ to $z$ lie in the set of self-avoiding paths from $0$ of original $\tau^{(M)}$-cost $\le S_M+2M$ ($S_M$ the cost of a fixed coordinate path), which is a.s. finite by Lemma 3.2(a). Hence, given $\mathcal G_e$, $\gamma_M$ is a well-defined function of $u=\tau_e\wedge M\in[0,M]$: self-avoiding paths through $e$ have minimal cost $u+\mathsf a$ and paths avoiding $e$ have minimal cost $\mathsf b$, where $\mathsf a,\mathsf b$ are $\mathcal G_e$-measurable. If $u<\mathsf b-\mathsf a$ every minimizer uses $e$; if $u>\mathsf b-\mathsf a$ none does; at equality the fixed order decides. Hence $u\mapsto\mathbf 1\{e\in\gamma_M\}$ is nonincreasing, and $\mathbf 1\{e\in\gamma_M(M)\}\le\mathbf 1\{e\in\gamma_M(u)\}$ for all $u\le M$. Since $(\tau_e-M)_+>0$ forces $u=M$, and $\tau_e$ is independent of $\mathcal G_e$,
$$\mathbb E\big[(\tau_e-M)_+\mathbf 1\{e\in\gamma_M\}\mid\mathcal G_e\big]=\mathbb E(\tau-M)_+\,\mathbf 1\{e\in\gamma_M(M)\}\le\mathbb E(\tau-M)_+\,\mathbb P(e\in\gamma_M\mid\mathcal G_e).$$
Take expectations and sum over $e$ (Tonelli): $\mathbb EZ_M\le\mathbb E(\tau-M)_+\mathbb E|\gamma_M|$. Finally $\mathbb E(\tau-M)_+\le\mathbb E[\tau\mathbf 1\{\tau>M\}]\le\mathbb E\tau^p\,M^{1-p}$, and Lemma 3.2(b). $\square$

(This is R414 `metric-inputs.tex:34–64` with the moment $10000$ replaced by $p$; the conditional form above avoids conditioning on $\{\tau_e\ge M\}$.)

### 3.4 Concentration

**Lemma 3.4 (entropy bound for bounded weights) [P].** Let $F$ be the minimum cost over a nonempty finite family of self-avoiding paths, each with at most $L$ edges, of independent weights with values in $[0,M]$. Then for $t>0$,
$$\mathbb P(|F-\mathbb EF|>t)\le2\exp\Big\{-\frac{t^2}{C_*(LM^2+Mt)}\Big\}$$
with a numerical constant $C_*$.

*Proof.* (As R415 `metric-inputs.tex:28–65`; reproduced.) Select a minimizing path $\pi^*$ by a fixed order. Let $F_e^{\max}$ be $F$ with the weight of $e$ replaced by $M$ and $\Delta_e=F_e^{\max}-F$. Then $0\le\Delta_e\le M$, $\Delta_e=0$ for $e\notin\pi^*$ (the cost of $\pi^*$ is unchanged and $F$ is monotone), so $\sum_e\Delta_e^2\le LM^2$; and $F_e^{\max}$ does not depend on the weight of $e$. Tensorization of entropy for independent coordinates, $\operatorname{Ent}(Z)\le\mathbb E\sum_e\operatorname{Ent}_e(Z)$ [T4], and the variational bound $\operatorname{Ent}_e(Z)\le\mathbb E_e[Z\log(Z/c)-Z+c]$ with $Z=e^{\lambda F}$, $c=e^{\lambda F_e^{\max}}$ give
$$\operatorname{Ent}(e^{\lambda F})\le\mathbb E\Big[e^{\lambda F}\sum_e\phi(\lambda\Delta_e)\Big],\qquad\phi(u)=e^u-u-1.$$
For $0<\lambda\le1/M$, $\phi(\lambda\Delta_e)\le\frac e2\lambda^2\Delta_e^2$; for $\lambda<0$, $\phi(\lambda\Delta_e)\le\frac12\lambda^2\Delta_e^2$. With $H(\lambda)=\log\mathbb Ee^{\lambda F}$ this reads $\lambda H'(\lambda)-H(\lambda)\le\frac e2LM^2\lambda^2$, i.e. $(H(\lambda)/\lambda)'\le\frac e2LM^2$; integrating from $0$, $H(\lambda)\le\lambda\mathbb EF+\frac e2LM^2\lambda^2$ for $0<\lambda\le1/M$, and similarly $H(-s)\le-s\mathbb EF+\frac12LM^2s^2$ for all $s>0$. Markov's inequality with $\lambda=\min\{t/(eLM^2),1/M\}$, resp. $s=t/(LM^2)$, gives the bound. $\square$

**Lemma 3.5 (asymmetric tails) [P].** For $z\ne0$, $R=|z|_1$:
$$\mathbb P\big(T(0,z)<g(z)-C R^{\chi_1}\big)\le Ce^{-cR^{1/4}},\qquad\mathbb P\big(T(0,z)>g(z)+CR^{\chi_1}\big)\le CR^{-(p-1)/8}.$$

*Proof.* Let $M=M_0+R^{1/4}$ ($\le2R^{1/4}$ for $R\ge R_0$; smaller $R$ are absorbed in $C$). Fix $K\ge1$ with $\varepsilon_0K\ge(e-1)m_1+1$, and let $F$ be the minimum of $\tau^{(M)}$-costs over self-avoiding paths from $0$ to $z$ with at most $KR$ edges. A coordinate path is in the class, so $T_M\le F\le S_M\le MR$, where $S_M$ is its $\tau^{(M)}$-cost.

*Restriction.* If $F\ne T_M$, the selected $\tau^{(M)}$-geodesic has more than $KR$ edges and cost $T_M\le S_M$; so either $S_M>\varepsilon_0KR$ or Corollary 2.3 is violated. Since $e^{x}\le1+(e-1)x$ on $[0,1]$, $\mathbb Ee^{S_M/M}\le e^{(e-1)m_1R/M}$, whence $\mathbb P(S_M>\varepsilon_0KR)\le e^{-R/M}$. Thus $\mathbb P(F\ne T_M)\le e^{-R/M}+Ce^{-cKR}\le Ce^{-cR^{3/4}}$, and $0\le\mathbb EF-g_M\le MR\,\mathbb P(F\ne T_M)\le C_3$.

*Concentration.* Lemma 3.4 with $L=KR$ and $t=R^{\chi_1}$: since $LM^2\le4KR^{3/2}$ and $Mt\le2R^{1/4+\chi_1}\le2R^{5/4}$, the exponent is at least $cR^{2\chi_1-3/2}\ge cR^{1/4}$ (as $2\chi_1-\frac32=\frac12-\frac{p-1}4\ge\frac14$).

*Lifting.* Lemma 3.3: $g-g_M\le CR\,M^{1-p}\le C R^{1-(p-1)/4}\le R^{\chi_1}$ for $R\ge R_0$, because $1-\frac{p-1}4<\chi_1$.

*Lower tail.* Using $T\ge T_M$: $\{T<g-3R^{\chi_1}\}\subset\{T_M<g_M-2R^{\chi_1}\}\subset\{F\ne T_M\}\cup\{F<\mathbb EF-R^{\chi_1}\}$, with probability $\le Ce^{-cR^{3/4}}+2e^{-cR^{1/4}}$.

*Upper tail.* Using $T\le T_M+Z_M$ and $g\ge g_M$: $\{T>g+3R^{\chi_1}\}\subset\{Z_M>R^{\chi_1}\}\cup\{F\ne T_M\}\cup\{F>\mathbb EF+R^{\chi_1}\}$, and $\mathbb P(Z_M>R^{\chi_1})\le CR^{1-(p-1)/4-\chi_1}=CR^{-(p-1)/8}$ by Markov. $\square$

### 3.5 The nonrandom fluctuation

**Lemma 3.6 (BK for strictly cheap paths) [P from T2].** Let $A_i=\{T(x_i,y_i)<s_i\}$, $i\le k$. Then the probability that there exist pairwise edge-disjoint paths $\pi_i:x_i\to y_i$ with $\tau(\pi_i)<s_i$ for all $i$ is at most $\prod_i\mathbb P(A_i)$.

*Proof.* (R414 `metric-inputs.tex:169–171`, reproduced.) First restrict all paths to a finite box $\Lambda$; the events increase to the unrestricted ones as $\Lambda\uparrow\mathbb Z^2$, so monotone convergence finishes. In $\Lambda$, write $\tau_e=q(U_e)$ with i.i.d. uniform $U_e$ and $q$ the (left-continuous) quantile function of $\nu$, $q(1):=+\infty$. Put $U_e^{(\ell)}=2^{-\ell}(\lfloor2^\ell U_e\rfloor+1)$; it is a nondecreasing function of the first $\ell$ binary digits of $U_e$, decreases in $\ell$, and tends to $U_e$. A monotone function has countably many discontinuities, so a.s. $q(U_e^{(\ell)})\downarrow q(U_e)$ for all $e\in\Lambda$. The events $A_i^{(\ell)}$ (same definition with weights $q(U^{(\ell)})$) are decreasing in finitely many fair bits, and edge-disjoint witnesses use disjoint bits; [T2] gives $\mathbb P(A_1^{(\ell)}\circ\dots\circ A_k^{(\ell)})\le\prod_i\mathbb P(A_i^{(\ell)})\le\prod_i\mathbb P(A_i)$ (as $q(U^{(\ell)})\ge q(U)$). Strict inequalities along finitely many witnessing paths persist for large $\ell$, so the disjoint occurrence of the $A_i$ is contained in $\liminf_\ell$ of the disjoint occurrence of the $A_i^{(\ell)}$, and Fatou's lemma concludes. $\square$

**Lemma 3.7 (nonrandom fluctuation) [P].** For all $z\in\mathbb Z^2$: $\ 0\le g(z)-\mu(z)\le C(1+|z|_1)^{\chi}$, $\ \chi=8/(7+p)$.

*Proof.* Fix an integer $r\ge2$. For $|y|_\infty=r$ (so $|y|_1\in[r,2r]$), Lemma 3.5 gives $p_r:=\sup_{|y|_\infty=r}\mathbb P(T(0,y)<g(y)-t_r)\le Ce^{-cr^{1/4}}$ with $t_r=C(2r)^{\chi_1}$.

*Skeletons.* Cut a self-avoiding path from $0$ at successive first exits from the $\ell^\infty$-balls of radius $r$ about the previous cut; full portions have displacements $y_i$ with $|y_i|_\infty=r$ and at least $r$ edges. Call a full portion bad if its cost is $<g(y_i)-t_r$. The cut points are determined by $(y_1,\dots,y_m)$, there are at most $(8r)^m$ such sequences, and the bad portions of a fixed sequence are edge-disjoint witnesses. With $\delta_r=r^{-1/8}$, Lemma 3.6 and a union bound over sequences and over sets of $\lceil\delta_rm\rceil$ indices give
$$\mathbb P(\exists\text{ path whose first }m\text{ full portions contain}\ge\delta_rm\text{ bad ones})\le\big(16r\,C^{\delta_r}e^{-cr^{1/8}}\big)^m\le e^{-2m}$$
for $r\ge r_0$. By Borel–Cantelli, a.s. for all large $m$ no self-avoiding path from $0$ has $\ge\delta_rm$ bad portions among its first $m$.

*Geodesics to $Nz$.* Fix $z\ne0$ and $r\ge r_0$. By Lemma 3.2(d) the geodesic to $Nz$ has $m_N\le C|z|_1N/r$ full portions, and $m_N\ge|Nz|_\infty/r-1\to\infty$. For large $N$, using $g(y)\le2m_1r$,
$$\sum_{i\le m_N}g(y_i)\le T(0,Nz)+m_N\big(t_r+2m_1r\,\delta_r\big)\le T(0,Nz)+C|z|_1N\,r^{-\gamma_0},$$
since $r^{\chi_1-1}=r^{-\gamma_0}$ and $r^{-1/8}\le r^{-\gamma_0}$. The incomplete last portion has displacement of $\ell^\infty$-norm $<r$, so $\sum_iy_i=Nz+O(r)$, and $\sum_ig(y_i)\ge\mu(\sum_iy_i)\ge N\mu(z)-Cr$.

*Polygon.* $K_r=\operatorname{conv}(\{0\}\cup\{y/g(y):|y|_\infty=r\})$ is compact and convex, and $w_N=\sum_iy_i/\sum_ig(y_i)\in K_r$. By Lemma 3.1(b) and the last display, along a subsequence $w_N\to z/s$ with $\mu(z)\le s\le\mu(z)+C|z|_1r^{-\gamma_0}$. Since $0\in K_r$, $z/(\mu(z)+C|z|_1r^{-\gamma_0})\in K_r$.

*Rounding.* For $x\in\mathbb Z^2\setminus\{0\}$ put $t=\mu(x)+C|x|_1r^{-\gamma_0}$. Carathéodory writes $x/t$ as a convex combination of at most three points of $K_r$; dropping $0$, $x=\sum_{i\le3}a_iy_i$ with $a_i\ge0$, $|y_i|_\infty=r$, $\sum a_ig(y_i)\le t$. The residual $x-\sum\lfloor a_i\rfloor y_i$ is a lattice vector of $\ell^1$-norm $\le6r$, so by subadditivity and Lemma 3.1(c),
$$g(x)\le\sum\lfloor a_i\rfloor g(y_i)+6m_1r\le\mu(x)+C|x|_1r^{-\gamma_0}+6m_1r.$$
Take $r\asymp|x|_1^{1/(1+\gamma_0)}$ (and $r\ge r_0$) to get $g(x)-\mu(x)\le C|x|_1^{\chi}$; small $|x|$ go into $C$. The lower bound is Lemma 3.1(c). $\square$

### 3.6 The metric interface

A *metric-graph point* is a vertex or a point of an edge; $T(x,y)$ between metric-graph points is the infimum over continuous paths, charging fractions of edge weights. $\mu_{\max}=\max(\mu(e_1),\mu(e_2))$.

**Lemma 3.8 (boundary mean) [P].** $\ \mathbb E\max_{|y|_\infty\le L}|T(0,y)-\mu(y)|=o(L)$ as $L\to\infty$.

*Proof.* Let $X_L=L^{-1}\max_{|y|_\infty\le L}|T(0,y)-\mu(y)|$. By [T1], for each rational $\varepsilon>0$, a.s. $|T(0,y)-\mu(y)|\le\varepsilon|y|_1$ off a finite set of $y$, so $\limsup_LX_L\le2\varepsilon$; hence $X_L\to0$ a.s. For uniform integrability, bound $T(0,y)$ along the coordinate path from $0$ to $(y_1,0)$ to $y$ by local costs (Lemma 3.1(d); the step between $u$ and $u+e_i$ is bounded by $\ell_i(u)$ in either direction):
$$\max_{|y|_\infty\le L}T(0,y)\le H_L+V_L,\qquad H_L=\sum_{i=-L}^{L-1}\ell_1((i,0)),\qquad V_L=\max_{|i|\le L}\Sigma_i,\quad \Sigma_i=\sum_{j=-L}^{L-1}\ell_2((i,j)).$$
By Minkowski $\|H_L\|_2\le C L$. Each column sum $\Sigma_i$ has mean $\le CL$ and, by finite-range dependence (Lemma 3.1(d)), variance $\le CL$; hence $\mathbb E\max_i(\Sigma_i-\mathbb E\Sigma_i)^2\le\sum_i\operatorname{Var}\Sigma_i\le CL^2$ and $\|V_L\|_2\le CL$. Thus $X_L\le(H_L+V_L)/L+2\mu_{\max}$ is bounded in $L^2$, hence uniformly integrable, and $\mathbb EX_L\to0$. $\square$

**Proposition 3.9 (all-pairs lower bound) [P].** Let $b\ge1$, $C_0\ge1$, $\alpha\in(\chi,1)$. With probability at least $1-C\,n^{4b+4}e^{-cn^{\alpha/8}}$, every pair of metric-graph points $x,y\in[-n^b,n^b]^2$ with $|y-x|_1\le C_0n$ satisfies
$$T(x,y)\ge\mu(y-x)-n^\alpha-2\mu_{\max}.$$
Consequently $\mathbb E\max_{x,y}\big(\mu(y-x)-T(x,y)\big)_+\le2n^\alpha+2\mu_{\max}$ over these pairs, for $n\ge n_0(b,C_0,\alpha)$.

*Proof.* *Vertices.* Let $R=|y-x|_1$. If $R\le n^{\alpha/2}$, then $\mu(y-x)\le\mu_{\max}n^{\alpha/2}<n^\alpha$ for large $n$ and the bound is trivial. If $n^{\alpha/2}<R\le C_0n$, put $\alpha'=(\chi+\alpha)/2$; then $R^{\alpha'}\le n^\alpha$ for large $n$, and since $g\ge\mu$ (Lemma 3.1(c)), Lemma 3.5 gives
$$\mathbb P\big(T(x,y)<\mu(y-x)-n^\alpha\big)\le\mathbb P\big(T(0,y-x)<g(y-x)-R^{\alpha'}\big)\le Ce^{-cR^{1/4}}\le Ce^{-cn^{\alpha/8}},$$
because $R^{\alpha'}\ge CR^{\chi_1}$ for large $R$ (as $\alpha'>\chi\ge\chi_1$). Union over at most $(2n^b+3)^4$ pairs.
*Metric-graph points.* If $x,y$ lie on one edge, $T(x,y)\ge0\ge\mu(y-x)-\mu_{\max}$. Otherwise every path from $x$ to $y$ passes through an endpoint $u$ of $x$'s edge and an endpoint $w$ of $y$'s edge, so $T(x,y)\ge\min_{u,w}T(u,w)\ge\min_{u,w}\mu(w-u)-n^\alpha\ge\mu(y-x)-n^\alpha-2\mu_{\max}$; the box and distance are enlarged by $2$, which changes only constants. No edge-weight maximum is needed.
*Expectation.* The deficit is at most $\mu(y-x)\le\mu_{\max}C_0n$, so its expected maximum is $\le n^\alpha+2\mu_{\max}+\mu_{\max}C_0n\cdot Cn^{4b+4}e^{-cn^{\alpha/8}}$. $\square$

**Proposition 3.10 (metric interface MI) [P].** Under (H$_p$), (H$_0$):
1. *(single pair)* For every $\alpha\in(\chi,1)$: $\mathbb P(T(0,z)<\mu(z)-|z|_1^\alpha)\le Ce^{-c|z|_1^{1/4}}$ and $\mathbb P(T(0,z)>\mu(z)+|z|_1^\alpha)\le C_\alpha|z|_1^{-(p-1)/8}$.
2. *(all pairs, lower)* Proposition 3.9.
3. *(mean)* $0\le g(z)-\mu(z)\le C(1+|z|_1)^\chi$ (Lemma 3.7).
4. *(length)* Lemma 3.2(b)–(d); cheap paths, Corollary 2.3.
5. *(boundary mean)* Lemma 3.8.

*Proof of 1.* Lower: $g\ge\mu$ and Lemma 3.5, since $|z|_1^\alpha\ge3C|z|_1^{\chi_1}$ for large $|z|$. Upper: by Lemma 3.7, $\{T>\mu+R^\alpha\}\subset\{T>g+R^\alpha-CR^\chi\}\subset\{T>g+3CR^{\chi_1}\}$ for large $R$; apply Lemma 3.5. $\square$

Comparison with R415/R414: R415 `model:metric` (and R414's version) assert *two-sided* uniform bounds on polynomial boxes. Downstream, only the **lower** half is used uniformly (calibration excepted, now handled by Lemma 3.8), and metric-graph endpoints need no edge maximum (proof of Prop. 3.9). Upper deviations are only ever needed at single pairs, where the polynomial bound of item 1 suffices.

---

## 4. Random lowering on a deterministic region (saving interface)

**Lemma 4.1 (levels) [P].** Assume (H$_0$) and let $b_{\rm hi}$ be as in Corollary 2.2. Put $a_{\rm lo}=a_0$ if $\nu(\{a_0\})>0$, and otherwise fix any $a_{\rm lo}\in(a_0,b_{\rm hi})$. Then
$$p_L:=\nu([0,a_{\rm lo}])>0,\qquad p_H:=\nu((b_{\rm hi},\infty))\ge1-\nu([0,b_{\rm hi}])>\tfrac12,\qquad \Delta:=b_{\rm hi}-a_{\rm lo}>0.$$

*Proof.* If $\nu(\{a_0\})>0$, $p_L\ge\nu(\{a_0\})$. Otherwise $\nu([a_0,a_{\rm lo}])>0$ because $a_{\rm lo}>a_0=\operatorname{ess\,inf}\nu$. The bound on $p_H$ is the choice of $b_{\rm hi}$. $\square$

**Lemma 4.2 (exact output likelihood) [P].** (R414 `perturbation-input.tex:18–40`, reproduced.) Let $\mathcal E$ be a deterministic finite set of edges and $0<\epsilon<1$. Take auxiliary inputs, independent of each other and of the original inputs: coins $\xi_e\sim\mathrm{Bernoulli}(\epsilon)$ and samples $Y_e\sim\nu(\cdot\mid[0,a_{\rm lo}])$, $e\in\mathcal E$. Put $\tau'_e=Y_e$ if $e\in\mathcal E$, $\xi_e=1$ and $\tau_e>b_{\rm hi}$; otherwise $\tau'_e=\tau_e$. All other inputs (weights off $\mathcal E$ and any private inputs $U$ independent of the weights) are unchanged. Then $\tau'\le\tau$ edgewise, and the law $\mathbb Q$ of $(\tau',U)$ has density with respect to the law $\mathbb P$ of $(\tau,U)$
$$\frac{d\mathbb Q}{d\mathbb P}=\prod_{e\in\mathcal E}L_\epsilon(\tau_e),\qquad L_\epsilon(t)=1+\epsilon\Big(\frac{p_H}{p_L}\mathbf 1_{[0,a_{\rm lo}]}(t)-\mathbf 1_{(b_{\rm hi},\infty)}(t)\Big),$$
with $\mathbb E_{\mathbb P}(d\mathbb Q/d\mathbb P)^2=(1+C_\nu\epsilon^2)^{|\mathcal E|}$, $C_\nu=p_H+p_H^2/p_L$. Consequently $\mathbb Q(E)^2\le e^{C_\nu|\mathcal E|\epsilon^2}\,\mathbb P(E)$ for every measurable $E$.

*Proof.* For one edge, $\mathbb P(\tau'_e\in A)=\nu(A\setminus(b_{\rm hi},\infty))+(1-\epsilon)\nu(A\cap(b_{\rm hi},\infty))+\epsilon p_H\nu(A\cap[0,a_{\rm lo}])/p_L$, whose $\nu$-density is $L_\epsilon$ (the two sets are disjoint). The output coordinates on $\mathcal E$ are independent of each other and of the unchanged inputs, so the density is the product. $\int(L_\epsilon-1)d\nu=0$ and $\int(L_\epsilon-1)^2d\nu=\epsilon^2(p_H^2/p_L+p_H)$, giving the second moment. Cauchy–Schwarz gives $\mathbb Q(E)=\mathbb E_{\mathbb P}[\mathbf 1_E\,d\mathbb Q/d\mathbb P]\le\mathbb P(E)^{1/2}(\mathbb E_{\mathbb P}(d\mathbb Q/d\mathbb P)^2)^{1/2}$. $\square$

**Lemma 4.3 (saving interface SI) [P].** In the setting of Lemma 4.2 let $\mathcal E$ consist of the edges with both endpoints in a deterministic vertex set $S$ with $|S|\le C_Vn^2$, and $\epsilon=H/n$ with $n>2H$. Let $\rho$ be a self-avoiding path with all its edges in $\mathcal E$ and at least $m$ edges, selected as a measurable function of the original inputs $(\tau,U)$. Then outside an event $\mathcal F_n$ of the original inputs with $\mathbb P(\mathcal F_n)\le CC_Vn^2e^{-cm}$, $\rho$ has at least $\theta_1m$ edges with $\tau_e>b_{\rm hi}$; and on $\mathcal F_n^c$, conditionally on $(\tau,U)$, with probability at least $1-e^{-\theta_1mH/n}$, $\ \tau'(\rho)\le\tau(\rho)-\Delta$. For every walk $\rho'$, $\tau'(\rho')\le\tau(\rho')$.

*Proof.* $\mathcal F_n$ is the exceptional event of Corollary 2.2 with $V=S$; it does not depend on how $\rho$ is selected. Given $(\tau,U)$, the coins on the at least $\theta_1m$ high edges of $\rho$ are independent, so all fail with probability $\le(1-H/n)^{\theta_1m}\le e^{-\theta_1mH/n}$. A success on a high edge replaces a weight $>b_{\rm hi}$ by one $\le a_{\rm lo}$, a saving $\ge\Delta$; every other change is nonpositive. $\square$

---

## 5. The calibration

**Lemma 5.1 (dominated cocycle with prescribed mean) [P].** Let $h$ be linear with $h\le\mu$ and $h(v)=\mu(v)$ for some $v\ne0$. There is an edge-measurable $\mathcal B(x,y)$, $x,y\in\mathbb Z^2$, such that almost surely, simultaneously for all vertices and translations,
$$\mathcal B(x,z)=\mathcal B(x,y)+\mathcal B(y,z),\qquad|\mathcal B(x,y)|\le T(x,y),\qquad\mathcal B_{\theta_u\omega}(x,y)=\mathcal B_\omega(x+u,y+u),$$
the increments are integrable, and $\mathbb E\mathcal B(0,x)=h(x)$.

*Proof.* (R415 `roads-and-gauges.tex:17–70`, with two replaced steps, marked ★.) Normalize $|v|_\infty=1$. For $N\ge4$ let $Q_N=[-N,N]^2\cap\mathbb Z^2$, $\partial Q_N=\{y:|y|_\infty=N\}$, and
$$p_N(x)=\max_{y\in\partial Q_N}\{h(y)-T(x,y)\}.$$
The triangle inequality gives $|p_N(x)-p_N(x')|\le T(x,x')$.

★*Boundary mean.* Let $|x|_\infty\le N/2+1$. For $y\in\partial Q_N$, $h(y)-T(x,y)=h(x)+h(y-x)-T(x,y)\le h(x)+\mu(y-x)-T(x,y)$. Choose $y_\star\in\partial Q_N$ within Euclidean distance $1$ of the first point where the ray $x+tv$, $t\ge0$, meets $\partial[-N,N]^2$; since $\mu(tv)=h(tv)$ and $\mu,h$ are Lipschitz, $|\mu(y_\star-x)-h(y_\star-x)|\le C$. Hence
$$|p_N(x)-h(x)|\le C+\max_{y\in\partial Q_N}|T(x,y)-\mu(y-x)|.$$
For $y\in\partial Q_N$, $|y-x|_\infty\le2N$. By translation invariance and Lemma 3.8,
$$\sup_{|x|_\infty\le N/2+1}\big|\mathbb Ep_N(x)-h(x)\big|\le C+\mathbb E\max_{|w|_\infty\le2N}|T(0,w)-\mu(w)|=:\varepsilon_NN,\qquad\varepsilon_N\to0.\tag{5.1}$$
(R415 used uniform two-sided box estimates with super-polynomial failure here; Lemma 3.8 needs only the Cox–Durrett moment.)

*Averaging.* Let $R_N=\lfloor N/2\rfloor$ and let $\lambda_N$ be the average over $z\in Q_{R_N}$ of the laws of $\big(\theta_z\omega,(p_N(y+z)-p_N(x+z))_{x,y\in\mathbb Z^2}\big)$ on $[0,\infty)^E\times\mathbb R^{\mathbb Z^2\times\mathbb Z^2}$. The first marginal is always $\nu^{\otimes E}$, and the absolute value of each increment coordinate is at most the first-coordinate cost of any fixed path from $x$ to $y$. Choosing compact coordinate intervals with summably small exceptional probabilities shows tightness; a subsequence converges weakly to some $\lambda$. Additivity and the inequalities $|B(x,y)|\le\tau(\pi)$ for each fixed finite path $\pi:x\to y$ are closed conditions on finitely many coordinates, so they hold $\lambda$-a.s. for all countably many instances; infimizing over $\pi$ gives $|B(x,y)|\le T(x,y)$. For a fixed $u$, the shift of $\lambda_N$ by $u$ differs from $\lambda_N$ in total variation by at most $|Q_{R_N}\triangle(Q_{R_N}+u)|/|Q_{R_N}|\to0$, so $\lambda$ is jointly stationary.

*Mean.* With $q_N(x)=\mathbb Ep_N(x)-h(x)$, for $i=1,2$,
$$\mathbb E_{\lambda_N}B(0,e_i)-h(e_i)=|Q_{R_N}|^{-1}\sum_{z\in Q_{R_N}}\{q_N(z+e_i)-q_N(z)\},$$
which telescopes along the $2R_N+1$ rows, so by (5.1) its absolute value is at most $2\varepsilon_NN/(2R_N+1)\to0$. ★*Uniform integrability.* Under every $\lambda_N$, $|B(0,e_i)|\le T(0,e_i)$ evaluated in the first coordinate, whose law is that of $T(0,e_i)$ under $\nu^{\otimes E}$ and is integrable (Lemma 3.1(c)); the same domination holds under $\lambda$. Hence $\mathbb E_{\lambda_N}B(0,e_i)\to\mathbb E_\lambda B(0,e_i)$ (truncate at level $K$; the truncation errors are bounded by $\mathbb E[T(0,e_i)\mathbf 1\{T(0,e_i)>K\}]$ uniformly). So $\mathbb E_\lambda B(0,e_i)=h(e_i)$, and additivity and stationarity give $\mathbb E_\lambda B(0,x)=h(x)$. (R415 used $|B(0,e_i)|\le\tau_{\{0,e_i\}}$, i.e. a finite edge mean.)

*Edge measurability.* Let $\mathcal B(x,y)=\mathbb E_\lambda[B(x,y)\mid\omega]$. Conditional expectation preserves additivity, the mean, and $|\mathcal B|\le T$ (each path cost is $\omega$-measurable). Joint stationarity gives $\mathbb E[B(x+u,y+u)\mid\omega]=\mathbb E[B(x,y)\mid\omega]\circ\theta_u$ a.s., by testing against bounded functions of $\omega$ and changing variables. Remove the countably many null sets and all their translates, and set $\mathcal B=0$ on the resulting invariant null set. $\square$

**Scaled calibration and defect.** Let $h$ support the hypothetical face (§1.5). Put $\mathcal G_n=n^{-1}\mathbb Z^2$, $B_n(x,y)=\mathcal B(nx,ny)$, extended to metric-graph points by affine interpolation along each edge, $P_n(x)=B_n(0,x)-nh(x)$, and for a path $\gamma:x\to y$, $Q_n(\gamma)=\tau(\gamma)-nh(y-x)$ and
$$D_n(\gamma)=Q_n(\gamma)-P_n(y)+P_n(x)=\tau(\gamma)-B_n(x,y)\ge0.\tag{5.2}$$
Nonnegativity for a partial traversal of an edge $\{u,u'\}$ follows from $|\mathcal B(u,u')|\le T(u,u')\le\tau_{\{u,u'\}}$ and linearity; then additivity gives (5.2) for all paths between metric-graph points, counting repeated traversals with multiplicity. Also $B_n$ is additive, $\mathbb EB_n(x,y)=nh(y-x)$ for $x,y\in\mathcal G_n$, and $B_{n,\omega}(x+z,y+z)=B_{n,\theta_z\omega}(x,y)$ for $z\in\mathcal G_n$ (the shift acts by $nz$ on microscopic inputs). Adjoining private inputs independent of the weights preserves all these identities. These are exactly R415 `(eq:fb-calibration)` and `(eq:fb-defect)`.

---

## 6. Roads and the two bounds on $b(n)$

### 6.1 Geometry and roads

The face, $h$, $a$, $b$ are as in §1.5; $a,b$ are extreme and linearly independent. Exactly as in R415 `roads-and-gauges.tex:95–128`: choose rational $v,w\in\mathcal C$ close to $a,b$, a rational $0<s<1/4$, and set
$$A=v+sw,\qquad B=w+sv,\qquad r=s/1000,\qquad\|x\|_*=|[v\ w]^{-1}x|_\infty;$$
restrict to $n$ for which $nA,nB$ are lattice vectors; fix $K_{\rm lat},M_{\rm geo}\ge1$ with $\max_i\|e_i\|_*\le K_{\rm lat}$ and $|A|_2,|B|_2\le M_{\rm geo}$; these constants are uniform over the allowed neighbourhoods of $a,b$ and over $s<1/4$. Since $A,B\in\mathcal C$, $\mu(A)=h(A)$ and $\mu(B)=h(B)$.

**Definition 6.1 (admissible road; R415 Def. `def:fb-road`, verbatim).** For $d\in\{A,B\}$, an admissible $d$-road is a measurable oriented two-sided lattice walk with a continuous nondecreasing nominal parameter on its edge occurrences, tending to $\mp\infty$ at the two ends, with finitely many occurrences in each compact parameter interval, such that a point with nominal parameter $t$ satisfies $\|x-td\|_*\le r$. It is constructed from the weights and a private product field $U$ independent of them, on which lattice shifts act measure-preservingly (spatial and road-position indices shifted together); its restriction to a parameter interval $I$ depends only on inputs at $\|\cdot\|_*$-distance $\le10$ from $\{td:t\in I\}$; the rule commutes with translation by $d$ together with a unit shift of the parameter; the marked cut $X_i$ is the first occurrence of level $i$, so $X_i(\omega,U)=id+X_0(\theta_{id}\omega,\theta_{id}U)$; and the cost between consecutive marked cuts has finite expectation. The Borel coding of parametrized walks is that of R415 `roads-and-gauges.tex:166–176`.

**Lemma 6.2 (random-cut period identity) [P].** For every admissible $d$-road, $\mathbb E[P_n(X_{i+1})-P_n(X_i)]=0$ and $\mathbb ED_n(\gamma[i,i+1])=\mathbb EQ_n(\gamma[i,i+1])\ge0$.

*Proof.* (R415 `roads-and-gauges.tex:179–211`.) By joint stationarity take $i=0$. The cocycle identity and the cut covariance give $P_{n,\omega}(X_1)=P_{n,\omega}(d)+P_{n,\theta_d\omega}\big(X_0(\theta_d\omega,\theta_dU)\big)$; the first term has mean $0$ and the second the law of $P_n(X_0)$. ★*Integrability* (R415 invoked a finite edge mean): by tracking and locality, $X_0$ lies on one of finitely many deterministic edges; by affine interpolation $|B_n(0,X_0)|\le\max T(0,u)$ over the finitely many endpoints $u$ of those edges, which is integrable by Lemma 3.1(c); and $n|h(X_0)|$ is bounded. (5.2) gives the second identity. $\square$

For a pair of admissible roads (an $A$-road and a $B$-road) put $\beta=\max\{\mathbb EQ_n(\gamma_A[0,1]),\mathbb EQ_n(\gamma_B[0,1])\}$, and let $b(n)$ be the infimum of $\beta$ over admissible pairs. Lemma 6.2 gives $b(n)\ge0$, and, by nonnegativity of defects on subpaths, a forward road portion between levels $u\le v$ has defect at most the sum of the complete-period defects meeting $[u,v]$, pathwise.

### 6.2 Remarks on zero weights

**[P]** The uses of positive weights in R415 `roads-and-gauges.tex:92`, `:747` and `links.tex:41` hold verbatim for nonnegative weights (fractions of an edge weight; loop deletion does not increase cost; a reverse traversal has its own nonnegative cost). Further uses are:

- `improvement.tex:279–282`: both candidates are physical paths with nonnegative edge traversal costs;
- `improvement.tex:660–667`: transition integrability uses nonnegative physical costs, so every physical subpiece costs at most the whole path;
- `access.tex:716–719`: the bound on physical passage cost needs only nonnegativity;
- `links.tex:94–111`: the vertex-ended link minimizer uses $-2\tau(x\to v)\le0$;
- `links.tex:88` and `roads-and-gauges.tex:747–749`: band and drawdown constraints survive loop deletion because it retains a subsequence of the traversal order.

These uses need only that every traversal is charged a nonnegative amount, so that a subpath costs no more than the whole path and deleting loops or partial edges does not increase cost. Every extremum taken over physical competitors in R415 is a minimum (`roads-and-gauges.tex:769–781`, `access.tex:462`, `links.tex:82`), so restricting to loop-free route types loses nothing when zero weights are present. The suprema at `roads-and-gauges.tex:778–779` are over road-window occurrences, not over physical routes.

In R415 `improvement.tex:653` interpolate the endpoint gauges of a piece linearly in the fraction of its edge occurrences traversed (instead of the fraction of its positive cost); the only use of that interpolation (`improvement.tex:654–668`) is that each interpolated gauge is a convex combination of the two endpoint gauges, which still holds.

**[P]** In the slot choice at R415 `improvement.tex:297`, append the rule: if $B_i=L_i$, choose the baseline piece. The rule reads only the inputs of $B_i$ and $L_i$, so it is measurable and local and commutes with translation by $A$. The value $Z_i=\min(B_i,L_i)$ is unchanged, as is the fact that the selected candidate's physical cost is no larger than its baseline competitor's (`improvement.tex:667–669`).

### 6.3 Initialization

**Proposition 6.3 [P].** For fixed $s,v,w$ there are admissible pairs with $b(n)\le C_sn^{\alpha_0}$, $\alpha_0=\max\{\chi,\frac{3-p}2\}<1$, for all sufficiently large $n$ in a fixed arithmetic progression.

*Proof.* (R415 `roads-and-gauges.tex:230–279`, with the restriction loss redone.) Let $K_{\rm geo}$ be as in Lemma 3.2(c). Choose an integer $m_\delta$ with $\delta=1/m_\delta$ satisfying $\delta\max(|A|_1,|B|_1)\le r/(1000K_{\rm lat}K_{\rm geo})$, and require $n\delta A,n\delta B\in\mathbb Z^2$. For $d\in\{A,B\}$ and $k\in\mathbb Z$, put $a_k=k\delta d$ (scaled), and let $\mathsf B_k$ be the $\|\cdot\|_*$-ball of radius $r/4$ about $a_k$. Let $\mathcal P_k$ be the family of self-avoiding nearest-neighbour paths from $na_k$ to $na_{k+1}$ whose vertices lie in $n\mathsf B_k\cap\mathbb Z^2$. This family is finite and is nonempty because the coordinate path specified below lies in the ball. Choose its first minimum-cost member in the fixed order on relative step sequences, and denote it by $\gamma_k^{\rm res}$. Since all weights are nonnegative, loop erasure of any walk confined to the ball preserves its endpoints and confinement and does not increase its cost. Thus this finite minimum equals the infimum over all confined walks. The selector is measurable and translation-covariant. Let $\pi_k$ be a fixed coordinate path from $na_k$ to $na_{k+1}$ (microscopic), with $R:=|n\delta d|_1$ edges; it stays within $\|\cdot\|_*$-distance $K_{\rm lat}\delta|d|_1\le r/1000$ of $a_k$, and so do the four local paths of Lemma 3.1(d) at each of its steps, for large $n$. Their concatenation can be loop-erased inside the ball, so
$$\tau(\gamma^{\rm res}_k)\le\sigma_k:=\sum_{\text{steps }(u,u+e_i)\text{ or }(u+e_i,u)\text{ of }\pi_k}\ell_i(u),\qquad\|\sigma_k\|_2\le R\,\max_i\|\ell_i\|_2\le C_sn.$$
If the selected unrestricted geodesic $\gamma_k$ from $na_k$ to $na_{k+1}$ stays in $\mathsf B_k$, then $\tau(\gamma^{\rm res}_k)=T(na_k,na_{k+1})$. Otherwise $\gamma_k$ has at least $m:=rn/(4K_{\rm lat})\ge K_{\rm geo}R$ edges, which by Lemma 3.2(c) has probability $\le CRm^{-p}+Ce^{-cm}\le C_sn^{1-p}$. Therefore
$$\mathbb E\big[\tau(\gamma^{\rm res}_k)-T(na_k,na_{k+1})\big]\le\|\sigma_k\|_2\,\mathbb P(\gamma_k\not\subset\mathsf B_k)^{1/2}\le C_sn^{(3-p)/2}.$$
By Lemma 3.7, $\mathbb ET(na_k,na_{k+1})=g(n\delta d)\le\mu(n\delta d)+C_sn^\chi$, and $\mu(n\delta d)=n\delta h(d)$. Summing over the $m_\delta$ patches of a unit period gives $\mathbb EQ_n(\text{period})\le C_s(n^\chi+n^{(3-p)/2})$. Parametrize each patch monotonically from $k\delta$ to $(k+1)\delta$ proportionally to its number of edge occurrences; its points are within $r/4+K_{\rm lat}\delta|d|_1<r$ of the nominal line, its inputs lie within that distance, the rule commutes with translation by $d$, the marked cut at level $i$ is $na_{im_\delta}$, and periods have finite expected cost ($\le\sum_k\mathbb E\sigma_k$). This is an admissible road. $\square$

### 6.4 The uniform positive lower bound

**Proposition 6.4 [P].** There is $c_0>0$, depending only on $\nu$, the face, and the locality radius $10$ (not on the road rules, on small $s$, or on the nearby rational directions), such that $b(n)\ge c_0$ for all sufficiently large admissible $n$.

*Proof.* (R414 `roads-and-gauges.tex:283–420`, with Lemma 4.3 in place of the atomless counting.) Fix an admissible pair with common bound $\beta$. Write $(\xi,\eta)=[A\ B]^{-1}x$ and $\rho=2r$; the conversion bounds of R415 `roads-and-gauges.tex:109–113` give $\|x\|_*\ge\frac34|[A\ B]^{-1}x|_\infty$.

*Two routes.* Let $L=200$. Take two translated $A$-roads on the nominal lines $\eta=0,\ \eta=L$ and two $B$-roads on $\xi=0,\ \xi=L$, with the same weights and independent private inputs. At each nominal corner, the two incident roads cross the square of coordinate half-width $2\rho$ about the corner (left–right, resp. bottom–top) within parameter windows of half-width $4\rho$; the planar crossing property and $K_{\rm lat}/n\le r$ give a common vertex within coordinate distance $2\rho$ of the corner and parameter distance $3\rho$ on both roads; select the lexicographically first such vertex and the first pair of eligible occurrences (a local measurable rule). $R_1$ = bottom then right side between the selected corners; $R_2$ = left then top side. They have the same endpoints, and each is a union of portions of the periods $-1,0,\dots,L$, so with $C_R=2(L+2)$,
$$\mathbb ED_n(R_j)\le C_R\beta\quad(j=1,2),\qquad|\tau(R_1)-\tau(R_2)|\le D_n(R_1)+D_n(R_2).\tag{6.1}$$

*A region crossed only by $R_1$.* Let $S=\{(L/2)A+uA+vB:|u|,|v|\le2\}$ and $\mathcal E_n(S)$ the edges with both endpoints in $S\cap\mathcal G_n$; $|S\cap\mathcal G_n|\le C_Vn^2$ with $C_V=(8M_{\rm geo}+3)^2$. The whole input support of $R_2$, its endpoints and corner selections lies in the $\|\cdot\|_*$-neighbourhood of radius $10$ of the left and top nominal sides and their corner windows, at coordinate distance $\ge L/2-2-4\rho$ from $S$, i.e. $\|\cdot\|_*$-distance $\ge\frac34(L/2-2-4\rho)>10$. So changing weights in $\mathcal E_n(S)$ does not change $R_2$ or its endpoints, even when all rules are recomputed. The bottom-road portion with parameters in $[L/2-1,L/2+1]$ belongs to $R_1$; for large $n$ every edge meeting it has both endpoints in $S$; removing its two partial end edges and loop-erasing leaves a self-avoiding path $\rho_1$ with all edges in $\mathcal E_n(S)$, at least $m:=\lceil n/(4K_{\rm lat})\rceil$ edges, cost $\le$ that of the portion, selected measurably from the original inputs.

*Lowering and transfer.* Let $\Delta,\lambda=\Delta/2$ be from Lemma 4.1. Fix $H$ with $e^{-\theta_1H/(4K_{\rm lat})}\le1/8$, and apply Lemma 4.2 on $\mathcal E_n(S)$ with $\epsilon=H/n$, keeping all private inputs. By Lemma 4.2, $\mathbb E_{\mathbb P}(d\mathbb Q/d\mathbb P)^2\le\mathcal K:=\exp(C_\nu\,2C_V\,H^2)$, independent of $n$ and the rules. Let $E$ be the event that the current $R_2$ costs at least $\lambda$ more than the passage time between its current endpoints. Consider, in the coupling, the intersection of: $\mathcal F_n^c$ (Lemma 4.3 for $\rho_1$; probability $\ge1-q_n$, $q_n=CC_Vn^2e^{-cn/(4K_{\rm lat})}$); a successful coin on $\rho_1$ (conditional probability $\ge7/8$); and $D_n(R_1)+D_n(R_2)\le\lambda$ (probability $\ge1-2C_R\beta/\lambda$ by (6.1) and Markov). On it, the old $R_1$ is a path between the unchanged endpoints of $R_2$ with new cost $\le\tau(R_1)-\Delta\le\tau(R_2)+\lambda-\Delta=\tau'(R_2)-\lambda$, so the output lies in $E$. Hence
$$\mathbb Q(E)\ge1-q_n-\tfrac18-2C_R\beta/\lambda.$$
Under $\mathbb P$, on $E$ domination gives $D_n(R_2)\ge\tau(R_2)-T(\text{endpoints})\ge\lambda$, so $\mathbb P(E)\le C_R\beta/\lambda$, and Lemma 4.2 gives $\mathbb Q(E)^2\le\mathcal K\,\mathbb P(E)$. Take $n$ with $q_n\le1/8$. If $\beta<\lambda/(8C_R)$ then $\mathbb Q(E)\ge1/2$ and $\beta\ge\lambda/(4C_R\mathcal K)$. In all cases
$$\beta\ \ge\ c_0:=\frac{\lambda}{8C_R\mathcal K}>0.$$
Only the old $R_1$ is used, as a competitor; no calibration of the output law is used. $\square$

---

## 7. Local gauges and the contraction

### 7.1 The reused construction and the transfer principle

The contraction $b(Dn)\le\rho\,b(n)$ is R415's Proposition `improvement:contraction-proposition` (`improvement.tex:715–796`). Its proof occupies R415 `roads-and-gauges.tex:443–1060`, `phases.tex`, `selected-observations.tex`, `access.tex`, `links.tex`, `improvement.tex`. These are reused verbatim with the adaptations in §6.2 and at the three places listed in §7.2–7.4.

**Transfer principle.** Every statement of those modules is proved in R415 from:

- (S1) independence of the weights and private inputs grouped into disjoint cells, and invariance of their product law under lattice translations (and under the phase shifts of `phases.tex`);
- (S2) the calibration identities and defect (5.2), the period identity (Lemma 6.2), and the road definition (Def. 6.1);
- (S3) first moments of locally constructed variables (defects, gauges, envelopes, link and tunnel costs), bounded in terms of $\beta$ and of the outputs listed below;
- (S4) elementary planar geometry, convex geometry, measurable selection and measure theory ([T4]);
- (S5) the law-dependent outputs: $c_0\le\beta\le C_sn^{\alpha_0}$ (Props. 6.3, 6.4), the gauge tail bound (Lemma 7.2 below, replacing R415 `found:lem-gauge-tail`), and the edge event of the long-geodesic extraction (Lemma 7.3 below, replacing R415 `links.tex:474–496`).

Under (H$_p$), (H$_0$) each item of (S1)–(S5) holds: (S1), (S4) trivially; (S2) by §5–6; (S3) because the variables are the same functions of the inputs and their first moments were bounded in R415 only through (S2) and (S5); (S5) by Props. 6.3, 6.4 and Lemmas 7.2, 7.3. Hence every statement of the reused modules holds under (H$_p$), (H$_0$), with the numerical exponents changed as in §7.4.

That the reused proofs use the law **only** through (S1)–(S5) was checked by reading every module and by a search for every possible law use (moments, $\log$, "exponential", "every negative power", uniqueness, density, quantile, positivity of weights, edge maxima, metric lemmas); see `notes.md` §§2–3 and the table in §7.5. As an independent consistency check, R415's modules `phases.tex`, `selected-observations.tex`, `access.tex`, `improvement.tex` coincide with R414's (accepted for atomless laws with only polynomial moments) up to the gauge-support accounting, which is law-free. Positivity of weights is replaced by nonnegativity as in §6.2.

### 7.2 The gauge tail without an edge maximum

**Lemma 7.2 (replaces R415 `found:lem-gauge-tail`, `roads-and-gauges.tex:834–915`) [P].** Suppose $\beta\le C_sn^\alpha$ for a fixed $\alpha<1$. Fix the neighbourhood and the finitely many labels of R415 `found:lem-envelope`. After subtraction of one common deterministic reference-label mean, a local random variable $V$ bounds the absolute gauges at all those occurrences and the absolute raw signed $Q_n$-costs of their bounded road adjustments, and for every fixed $\alpha'\in(\max\{\alpha,\chi\},1)$,
$$\mathbb EV\le C_sn^{\alpha'},\qquad\mathbb P(V>\epsilon n)\le C_s\epsilon^{-1}n^{\alpha'-1}.$$

*Proof.* Only the first paragraph of R415's proof changes. Fix a scaled box containing the road portions, the bounded comparison trips used in the proof, and every edge meeting them; microscopically it has side $O(n)$. Let
$$K_n^{\rm vert}=\max\big(\mu(n(y-x))-T(nx,ny)\big)_+$$
over its lattice vertices; by Proposition 3.9 (with $b=2$ and the exponent $\frac12(\max\{\alpha,\chi\}+\alpha')$), $\mathbb EK_n^{\rm vert}\le Cn^{\alpha'}$. Put $K_n=K_n^{\rm vert}+2\mu_{\max}$.

*Every forward road subinterval in the box has $Q_n\ge-K_n$.* Let it run from $x$ to $y$ (metric-graph points). If it contains no vertex occurrence it lies in one edge, and $Q_n\ge-n|h(y-x)|\ge-\mu_{\max}$ because $|h|\le\mu$. Otherwise let $x',y'$ be its first and last vertex occurrences; the sub-walk from $x'$ to $y'$ costs no more than the subinterval (weights are nonnegative), and
$$\tau(\text{subinterval})\ge T(nx',ny')\ge\mu(n(y'-x'))-K_n^{\rm vert}\ge\mu(n(y-x))-2\mu_{\max}-K_n^{\rm vert}\ge nh(y-x)-K_n,$$
using $\mu\ge h$. (R415 instead extended the subinterval to vertices, paying twice the maximal edge weight of the box, which needs $\mathbb E\max_e\tau_e=o(n^{\alpha'})$.)

The rest of R415's proof is unchanged and law-free: for a complete period $q=Q_n(i,i+1)$, $\mathbb E|q|\le\mathbb Eq+2\mathbb EK_n\le\beta+2\mathbb EK_n$; if $q=q_1+q_2+q_3$ is split at two occurrences, $-K_n\le q_2\le q+2K_n$, which bounds raw subinterval costs, also for selected intervals; the gauge (R415 `found:eq-gauge-formula`) is one centered conditional expectation of a calibration difference approximated by a bounded signed trip (R415 `found:lem-network`), with operator norm $\le2$; interpolation extends to windows; the random-phase centering is as written. Markov's inequality gives the tail. $\square$

### 7.3 The long geodesic of the extraction

**Parameters.** Put
$$\chi_L=\tfrac12(1+\chi),\qquad L=\Big\lceil\frac2{1-\chi_L}\Big\rceil,\qquad N=n^L,\qquad\alpha'=\tfrac12(1+\alpha_0),\qquad\vartheta=1-\alpha'=\tfrac12(1-\alpha_0),$$
and choose the integer $m_*>4$ in R415 `access:selected-cuts` with $m_*\vartheta>2L+10$. Since $L(1-\chi_L)\ge2>\chi_L$, we have $(L+1)\chi_L<L$, i.e. $(Nn)^{\chi_L}=o(N)$. These replace "$\chi=0.99$, $L>99$" in R415 `links.tex:357–358` and the "$9/10$" of R415 `roads-and-gauges.tex:234–238`.

**Lemma 7.3 (replaces the edge event in the proof of R415 `links:extraction`, `links.tex:474–496`) [P].** Let $x_n^\star$ be a deterministic nearest vertex of $\mathcal G_n$ to $Na$ and $\gamma$ the selected geodesic from $0$ to $nx_n^\star$. Fix a finite $C_K\ge1$. There are events $\mathsf M_n(C_K)$, depending only on the weights, with $\rho_n=\mathbb P(\mathsf M_n(C_K)^c)\to0$, on which
1. $|Q_n(\gamma)|\le q_nN$ with $q_n=C((Nn)^{\chi_L}+1)/N\to0$;
2. $|\gamma|\le CNn$ edges and $\gamma\subset[-CN,CN]^2$ (scaled);
3. every pair of points $x,y$ of the scaled metric graph (vertices of $\mathcal G_n$ and points of its edges) in $[-CN-C_K,CN+C_K]^2$ with $|y-x|\le C_K$ satisfies $T(nx,ny)\ge n\mu(y-x)-e_n$, with $e_n=n^{\chi_L}+2\mu_{\max}=o(n)$.

Constants and the lower threshold for $n$ may depend on $C_K$, the law and the fixed geometry, but not on the input-road rule. Any prescribed finite list of such bounds can be enforced on the same event by first taking their maximum.

*Proof.* Put $R_n=|nx_n^\star|_1\asymp Nn$. Let $A_n$ be the single-pair event from Proposition 3.10(1) with exponent $\chi_L$. Since $\mu(Na)=Nh(a)$ and $|nx_n^\star-nNa|\le C$, endpoint rounding contributes only a deterministic constant, so on $A_n$,
$$|Q_n(\gamma)|\le C\big((Nn)^{\chi_L}+1\big)=q_nN.$$
Its failure probability is at most $CR_n^{-(p-1)/8}+Ce^{-cR_n^{1/4}}$. Let $B_n$ impose the length bound from Lemma 3.2(c) at a sufficiently large fixed multiple of $R_n$. Its failure probability is at most $CR_n^{1-p}+Ce^{-cR_n}$; the length bound also confines the path to the stated scaled box, after increasing its fixed constant.

Finally let $C_n(C_K)$ be the all-pairs event from Proposition 3.9 with $b=L+2$, exponent $\chi_L$, and fixed distance constant $2C_K$. For large $n$, the box required in item 3 is contained in its microscopic polynomial box. The inequality $|z|_1\le2|z|_2$ supplies the distance comparison. Its failure probability is at most
$$Cn^{4L+12}\exp\{-cn^{\chi_L/8}\}.$$
It gives the lower deficit $e_n=n^{\chi_L}+2\mu_{\max}$ for all the prescribed metric-graph pairs. Set $\mathsf M_n(C_K)=A_n\cap B_n\cap C_n(C_K)$. The sum of these failure bounds tends to zero. $\square$

Fix the maximum of the finitely many bounded-distance constants used in the extraction before constructing $\mathsf M_n(C_K)$, and abbreviate this event by $\mathsf M_n$. With these replacements R415's proof of `links:extraction` (`links.tex:474–832`) runs verbatim: it uses $\mathsf M_n$ exactly through (1)–(3), with $\chi$ replaced by $\chi_L$; its "graph-endpoint assertion" is (3), which needs no edge-weight maximum; its union bound over the $O(n^{2L+10})$ mark cells uses only the selected-cut tail $C_K(a_n/(\lambda n))^{m_*}=Cn^{-m_*\vartheta}$ with $a_n=C_1n^{1-\vartheta}$ from Lemma 7.2, so $\pi_n\le\rho_n+Cn^{2L+10-m_*\vartheta}\to0$.

### 7.4 The contraction

**Theorem 7.4 (R415 `improvement:contraction-proposition`, under (H$_p$), (H$_0$)) [R415 + §7.1–7.3].** For suitable fixed rational $v,w$ near $a,b$ and rational $s>0$, there are an integer $D\ge1$ and $\rho<1/2$ such that $b(Dn)\le\rho\,b(n)$ for every sufficiently large admissible $n$; both sides refer to the road class of Definition 6.1, costs in original units.

*Proof.* R415 `improvement.tex:715–796` verbatim, with the uniform input class "$\beta\le2C_sn^{1-c}$" read as $\beta\le2C_sn^{\alpha_0}$ (Prop. 6.3) and the lower bound $\beta\ge c_0$ from Prop. 6.4. The interfaces (G) and (L) of R415 `improvement.tex:30–115` are supplied by R415 `found:lem-finite-cell`, `found:lem-envelope`, `found:lem-common-gauge`, `phases:locality`, the interpolation identity (all law-free), Lemma 7.2, and R415 `links:asymmetric`, `links:matched` with (`links:negative-moment`), proved via Lemma 7.3 as explained in §7.3. The order of choices is R415's: structural $D$ first, then $s$ and $\epsilon$, then $\delta$, $K_\delta$, the cap menu, the geometric tolerances; our exponents $\chi_L,L,m_*$ are fixed structural constants chosen before all of these. $\square$

### 7.5 Transfer table

"Law input" lists everything the R415 proof uses beyond (S1)–(S4). "—" means none.

| R415 statement (file:line) | Content | Law input | Here |
|---|---|---|---|
| `found:lem-network` (rg:481) | local signed comparisons between road anchors | (S2) | verbatim |
| `found:lem-finite-cell` (rg:564) | single-window conditional-expectation gauge, constant $16R+6$ | — (independent cells, $L^1$) | verbatim |
| `found:rem-means` (rg:684) | label means | (S2) | verbatim |
| interpolation, local extrema (rg:690–782) | (`found:eq-slope`)–(`found:eq-interpolation-error`), measurable optimizers | (S2); loop deletion (§6.2) | verbatim |
| `found:lem-envelope` (rg:783) | local envelope $\mathbb EU\le C\beta$ | (S2) | verbatim |
| `found:lem-gauge-tail` (rg:834) | $\mathbb EV\le C_sn^{\alpha'}$ | metric lower deficit; edge max | **Lemma 7.2** |
| `found:lem-common-gauge` (rg:916) | common gauge in exterior completions | (S1),(S2) | verbatim |
| `found:rem-offsets` (rg:1045) | averaging mesh offsets | — | verbatim |
| `phases:locality` (ph:97) and conventions | phases, covariance, column independence, templates | (S1) | verbatim |
| `probability:sparse`, `…:integrated-tails`, `…:candidates`, `…:matching`, `…:thin-geometry`, `…:weak-two`, `…:thin-tails`, `…:rows`, `…:dyadic` (so:30–615) | abstract selection estimates | — (hypotheses stated abstractly) | verbatim |
| local input (ac:23–106) | envelopes $U_c,V_c$ with $\mathbb EV_c\le a_n=C_1n^{1-\vartheta}$ | Lemma 7.2 | verbatim, $\vartheta$ of §7.3 |
| `access:conditioning` (ac:167), `access:physical` (ac:228) | conditional charges; forward realization | (S1),(S2) | verbatim |
| `access:selected-cuts` (ac:306) | $\mathbb P(E_z>t)\le C_K\min(1,t^{-m})$ | — ($m$ independent candidates) | verbatim, $m=m_*$ |
| `access:accounting` (ac:511), templates (ac:550), corridors (ac:608) | tunnel accounting | (S1),(S2) | verbatim |
| `access:collection` (ac:674) | $\mathbb EG_n(L)\le CL+C_0$ | (S1),(S2),(S3) | verbatim |
| signed links, (`links:negative-moment`) (li:1–176) | $\mathbb E(X)^-\le C\beta$ | (S2),(S3) | verbatim |
| `links:extreme` (li:178), `links:halos` (li:238) | extreme-point modulus; halo removal | — (deterministic) | verbatim |
| extraction class and order of choices (li:337–372) | $c_0\le\beta\le C_sn^\alpha$; $\chi$, $L$, $m_*$ | (S5) | $\chi\to\chi_L$, $L$, $m_*$ of §7.3 |
| `links:extraction` (li:373) | selected link extraction from $0\to Na$ | edge event (li:474–496) | **Lemma 7.3**; rest verbatim |
| tail loss, capping, sparse flags (li:834–955) | (`links:tail-error`), (`links:master`), (`links:sparse-flags`) | (S1),(S3) | verbatim |
| `links:asymmetric` (li:964), `links:matched` (li:1026) | capped link means | via extraction | verbatim |
| interfaces (G),(L) (im:30–115) | summary | via above | verbatim |
| worlds, primary, transitions (im:120–460) | completed environments; slot costs | (S1)–(S3) | verbatim; on a tie at im:297 keep the baseline piece (§6.2) |
| `improvement:replacement` (im:477) | rare replacements, first moments | — | verbatim |
| locality, accounting (im:611–706) | tracking, actual cuts, integrability | (S2),(S3) | verbatim; im:653 per §6.2 |
| `improvement:contraction-proposition` (im:715) | $b(Dn)\le\rho b(n)$ | Props. 6.3, 6.4 | **Theorem 7.4** |

---

## 8. Conclusion

*Proof of Theorem 1.* By Lemma 3.1, $\mu$ is a norm. Suppose $\partial\mathcal B$ contains a nontrivial segment. It lies in a supporting line $\{h=1\}$ with $h\le\mu$; $F=\partial\mathcal B\cap\{h=1\}$ is a compact nontrivial segment $[a,b]$. Its endpoints are extreme points of $\mathcal B$: if $a=\frac12(x+y)$ with $x,y\in\mathcal B$, then $h(x)=h(y)=1$, so $x,y\in F$, and $a$ being an endpoint of $F$ forces $x=y=a$. They are linearly independent (distinct points of a line missing $0$), and $\mu=h$ on $\mathcal C=\operatorname{cone}(a,b)$ because $h\le\mu$ and $\mu(\lambda a+\lambda'b)\le\lambda+\lambda'$. Fix $v,w,s,D,\rho$ by Theorem 7.4. Let $q_0$ be an integer such that every $n\in q_0\mathbb N$ is admissible, satisfies $n\delta A,n\delta B\in\mathbb Z^2$, and meets the divisibility requirements of Theorem 7.4. By Propositions 6.3, 6.4 and Theorem 7.4 there is $n_1$ such that, for $n\in q_0\mathbb N$ with $n\ge n_1$,
$$0<c_0\le b(n)\le C_sn^{\alpha_0},\qquad b(Dn)\le\rho\,b(n).$$
Since $q_0\mid n$ implies $q_0\mid Dn$, the iterates $D^kn_0$ stay in $q_0\mathbb N$. For $n_0\in q_0\mathbb N$ with $n_0\ge n_1$, $c_0\le b(D^kn_0)\le\rho^kb(n_0)\to0$, a contradiction. So $\partial\mathcal B$ contains no nontrivial segment.

Now let $x\ne y$ in $\partial\mathcal B$, $t\in(0,1)$. Convexity gives $\mu((1-t)x+ty)\le1$. If equality held, a supporting functional $\ell\le\mu$ at $(1-t)x+ty$ would satisfy $1=(1-t)\ell(x)+t\ell(y)$ with $\ell(x),\ell(y)\le1$, so $\ell(x)=\ell(y)=1$ and $[x,y]\subset\partial\mathcal B\cap\{\ell=1\}$, a nontrivial segment. Hence $\mu((1-t)x+ty)<1$. $\square$

**Corollary 8.1.** The planar i.i.d. limit shape is strictly convex for: every law with $\mathbb E\tau^{1+\varepsilon}<\infty$ for some $\varepsilon>0$ and $\nu(\{\operatorname{ess\,inf}\nu\})=0$ (all Gamma laws; all continuous laws with a $(1+\varepsilon)$-moment, including purely singular ones such as R414's Cantor-mixture example); every finitely supported law whose smallest atom has mass $<1/2$; every law with $\nu(\{0\})\in(0,1/2)$ and a $(1+\varepsilon)$-moment.

*Proof.* Theorem 1. $\square$

(For context only, not used: for $\nu=p\delta_{a_0}+(1-p)\delta_{b}$, $0<a_0<b$, the shape has a flat edge when $p>\vec p_c$ (Durrett–Liggett, Marchand). Theorem 1 covers $p<1/2$; $[1/2,\vec p_c]$ is open here.)

---

## 9. Self-check record

Checks actually performed by the author (not an independent certification):

1. **Exponent arithmetic.** $2\chi_1-\frac32=\frac12-\frac{p-1}4\ge\frac14$ for $p\le2$ (entropy exponent, Lemma 3.5). $1-\frac{p-1}4<\chi_1$ (lifting below the deviation). Upper tail exponent $1-\frac{p-1}4-\chi_1=-\frac{p-1}8$. BK: $(16rC^{r^{-1/8}}e^{-cr^{1/8}})\le e^{-2}$ for large $r$. Nonrandom: $\gamma_0=\min\{1-\chi_1,\frac18\}=\frac{p-1}8$ since $p\le2$; $\chi=1/(1+\gamma_0)=8/(7+p)$; $\chi\ge\chi_1$ because $(9-p)(7+p)=64-(p-1)^2$. Initialization: $\frac{3-p}2<1$. Extraction: $L(1-\chi_L)\ge2$ gives $(L+1)\chi_L<L$. Selected cuts: $m_*\vartheta>2L+10$ by choice. For $p=2$: $\chi_1=\frac78$, $\chi=\frac89$, $\alpha_0=\frac89$, $\chi_L=\frac{17}{18}$, $L=36$ (and $37\cdot\frac{17}{18}<36$), $\alpha'=\frac{17}{18}$, $\vartheta=\frac1{18}$, $2L+10=82$, so $m_*>1476$.
2. **Lemma 2.1.** Bad-block dependence range $3$ (blocks with disjoint $\hat\Lambda$); $9$ cosets of $3\mathbb Z^2$; $16^j$ animals; each closed edge serves at most $9$ blocks; at most $9$ blocks whose $\hat\Lambda$ contains the endpoint; arithmetic $\frac{m'+1}{18K^2}-1\ge\frac{m'}{36K^2}$ for $m'\ge36K^2$. The good event $G_m$ is monotone in $m$, so one event controls all lengths $m'\ge m$.
3. **Lemma 3.3.** Monotonicity of inclusion in the clipped value of one edge, including ties resolved by the fixed order; independence of $\tau_e$ from $\mathcal G_e$; no conditioning on the selected path.
4. **Lemma 3.5.** The restricted class contains a coordinate path ($K\ge1$); $\mathbb Ee^{S_M/M}$ bound uses $e^x\le1+(e-1)x$ on $[0,1]$; the lower tail uses only $T\ge T_M$ and the lifting *mean*; only the upper tail uses Markov on $Z_M$.
5. **Lemma 3.7.** Only lower tails enter BK; full portions have $\ge r$ edges, so $m_N\le|\gamma|/r$; the incomplete last portion has $\ell^\infty$-displacement $<r$; Carathéodory residual $\le6r$ in $\ell^1$.
6. **Lemma 3.8 and (5.1).** Uniform integrability uses only $\mathbb E\ell_i^2<\infty$ (Cox–Durrett) and finite-range dependence of local costs.
7. **Prop. 3.9.** Short pairs are trivial; long pairs use the lower tail; metric-graph endpoints via endpoints of the two edges, no edge maximum.
8. **Prop. 6.3.** Local-cost paths stay in the restriction ball; $\delta$ chosen so that $rn/(4K_{\rm lat})\ge K_{\rm geo}|n\delta d|_1$; restriction loss $C_sn\cdot(C_sn^{1-p})^{1/2}$.
9. **Prop. 6.4.** The selected crossing is a function of the original inputs only; the coins are applied to a deterministic edge set; the transfer is through an event of the output field; $\mathcal K=\exp(2C_\nu C_VH^2)$ is independent of $n$ and of the road rules; $c_0$ is uniform in small $s$.
10. **Transfer.** Every R415 citation of `model:metric`, `metric:nonrandom`, `lem:fb-cheap-paths`, `law:*` is located (rg:39, 61, 204–206, 228–279, 281–440, 842–866; li:357, 476–496) and replaced (§§5, 6, 7.2, 7.3); the complete inventory of positivity uses is in §6.2, where nonnegative costs suffice, the interpolation parameter is repaired, and the slot tie rule is specified.
11. **What was not re-verified.** The law-free parts of R415 listed as "verbatim" in §7.5 were read for law use and for the interface quantities they consume; their internal correctness rests on R415's independent referee reports (`round2-critique.md`, `final-sol-review.md`) and, for the modules shared with R414, on R414's reports. This proof is complete relative to those written proofs.
