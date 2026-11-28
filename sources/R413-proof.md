# Differentiability with the shape-theorem moment

Author candidate, 6 November 2026. This document is a proof submission for independent criticism. Its theorem is not an accepted project result. The assertions concerning atoms at and above the threshold stated in Section 10 are deliberately separate from the theorem.

## 1. Statement and permitted inputs

Let $(t_e)$ be independent, identically distributed, finite nonnegative weights on the unoriented nearest-neighbour edges of $\mathbb Z^2$, with law $\nu$. Write $T(x,y)$ for the infimum of the sums of weights over finite paths from $x$ to $y$. Traversals are counted with multiplicity. Let

$$
a_0=\operatorname{ess\,inf}t_e,
\qquad p_c=p_c^{\mathrm{bond}}(\mathbb Z^2).
$$

**Theorem 1.** Suppose that

$$
\mathbb E\min(t_1,t_2,t_3,t_4)^2<\infty,
\qquad \nu(\{a_0\})<p_c,
\tag{1.1}
$$

where the four variables are independent copies. Then the time-constant norm $\mu$ is differentiable at every nonzero vector. Its unit sphere is a regular $C^1$ curve. In particular the conclusion holds for every continuous law satisfying AH A1, including purely singular laws and laws with infinite edge mean.

The assumption on the atom at the infimum implies $\nu(\{0\})<p_c$: if $a_0>0$ the latter atom is zero. Thus the norm is nondegenerate. The same theorem includes all laws with essential infimum zero and subcritical mass at zero, whether or not they have other atoms. A positive infimum atom at or above $p_c$ is outside the theorem.

We quote precisely two probabilistic inputs. The shape theorem is Auffinger–Damron–Hanson, *50 years of first passage percolation*, arXiv:1511.03262v2, Theorem 2.16, with conditions (2.6)–(2.7), specialized to dimension two. It applies to the original law by (1.1), and later to a bounded Bernoulli law whose mass at zero is explicitly below $p_c$. Its set inclusion formulation gives constants $0<\alpha\leq\beta<\infty$ such that

$$
\alpha|z|\leq\mu(z)\leq\beta|z|,
\qquad
\sup_{z\in\mathbb Z^2:\ |z|\geq R}
\frac{|T(0,z)-\mu(z)|}{|z|}\longrightarrow0
\quad\text{almost surely}.
\tag{1.2}
$$

Indeed the inner and outer inclusions applied at times just above and below $T(0,z)$ squeeze the ratio to the Minkowski functional; compactness and an interior ball give the two norm bounds. Norm equivalence changes the chosen Euclidean distance by constants. Symmetry of the iid lattice law gives the signed-coordinate symmetries of $\mu$.

The other input is the finite independent Bernoulli BK inequality for increasing events, in van den Berg–Kesten, *Inequalities with applications to percolation and reliability*, Theorem (3.3), equation (3.4). The application to strict weighted path inequalities is proved in Section 8. All other estimates below are proved here. The six Part I files and the t345 manuscript supply techniques, not theorem premises.

## 2. A bounded-weight network and its finite tests

The network will be used to remove expensive endpoints, not to change passage times. Choose a small fixed $\rho>0$ and then $M<\infty$ so large that

$$
4\mathbb P(t_e>M)\leq\rho,
\qquad 128\rho^{1/18}<e^{-4}.
\tag{2.1}
$$

Call a vertex bad if one of its four incident edges has weight above $M$. Good vertices have all incident edges of weight at most $M$. Badness has probability at most $\rho$. For every finite set $I$ of vertices,

$$
\mathbb P(I\text{ is all bad})\leq\rho^{|I|/9}.
\tag{2.2}
$$

To see this, partition the vertices by their two coordinates modulo three and choose a largest class in $I$. Incident-edge sets of its distinct vertices are disjoint, so its badness events are independent. Taking this one deterministic class proves (2.2).

A star step is a nonzero lattice step of sup norm at most one. A star animal is a finite star-connected vertex set. The number of star animals of size $m$ containing a specified vertex is at most $64^m$: a deterministically selected rooted spanning tree has a depth-first traversal of length $2m-2$, each step having at most eight choices, and that traversal determines its vertex set. Consequently

$$
\mathbb P(\text{the bad star-component of }v\text{ has size at least }h)
\leq C e^{-ch}.
\tag{2.3}
$$

Here and below constants in this section depend on the fixed choice of $M$, not on the location or scale. For an infinite component, or a component of size at least $h$, grow a connected subset of size exactly $h$ starting at $v$ and use (2.2) and the animal count. In particular every bad star-component is finite almost surely, simultaneously over all vertices.

For a finite bad star-component $B$, its filled set $\overline B$ is $B$ together with every finite nearest-neighbour component of $\mathbb Z^2\setminus B$. It lies in the coordinate bounding rectangle of $B$. Its sup diameter is at most $|B|-1$.

We record the planar facts used for detours, including their proofs. If $B$ is a finite star-connected set, put

$$
W(B)=\{z\notin\overline B: \operatorname{dist}_\infty(z,B)=1\}.
$$

Then $W(B)$ is nearest-neighbour connected and has at most $8|B|$ vertices. One way to verify the connectivity without making a simple-boundary assumption is to use the unit squares centred on $B$. Trace their boundary facing the unbounded complementary component and fill its bounded complementary components. At a corner where two occupied squares touch diagonally, pair the boundary half-edges around each complementary quadrant. This splices the two occupied-square boundaries, rather than jumping between the two complementary quadrants. Shared sides are deleted. Inductively adjoining squares along a star-connected ordering, these deletions and splicings give a closed outer boundary trail; filling a bounded complementary component deletes its inner trail. The outer trail visits every side facing the unbounded complement. Replace each such side by its adjacent exterior lattice vertex. Consecutive vertices are equal or nearest neighbours, except at an outward corner of one occupied square, where they are diagonal neighbours; insert the third exterior corner vertex there. That inserted vertex is within sup distance one of the occupied square. These replacements give a nearest-neighbour walk through all exterior side-neighbours. Every exterior diagonal neighbour either is one of the inserted corner vertices or is adjacent to an exterior side-neighbour. This proves the asserted connectivity. All the vertices so used belong to $W(B)$, and its cardinality bound follows by assigning each to one of the eight neighbours of a vertex of $B$. A spanning-tree traversal of $W(B)$ consequently joins any two of its vertices using at most $16|B|$ edges.

For distinct bad star-components their filled sets are disjoint or nested. Here is a discrete separation proof. Their mutual sup distance is at least two. Replace each diagonal step within $B'$ by two nearest-neighbour steps; either intermediate vertex avoids $B$, because it is within distance one of $B'$. Hence $B'$ lies entirely in one nearest-neighbour component of the complement of $B$. If that component is finite, $B'\subset\overline B$, and then $\overline{B'}\subset\overline B$: every vertex outside $\overline B$ has a path to infinity avoiding $B'$. The reverse case gives the opposite nesting. In the remaining case each bad component lies in the unbounded complement of the other's filled set. If a vertex belonged to both filled sets, it would lie in a finite complementary component of $B$. A path from it to the boundary $B$, followed by a path from that boundary vertex to infinity avoiding $B'$, would avoid $B'$ throughout, since $B'$ is outside $\overline B$. This contradicts membership in $\overline{B'}$. Thus the filled sets are disjoint. In this case they cannot be nearest-neighbour adjacent: a boundary vertex of a filled set belongs to its original bad component, so adjacency would join the two bad components by a star step. Also, $W(B)$ consists of good vertices when $B$ is a bad component, since a bad vertex at sup distance one would belong to $B$.

Define

$$
\mathcal C=\mathbb Z^2\setminus\bigcup_B\overline B.
\tag{2.4}
$$

Almost surely every vertex belongs to only finitely many filled sets. More quantitatively,

$$
\mathbb P\bigl(v\in\overline B\text{ for some bad }B, |B|\geq h\bigr)
\leq C e^{-ch}.
\tag{2.5}
$$

If $v\in\overline B$ and $|B|=m$, some vertex of $B$ is in the sup ball of radius $m$ about $v$, because $v$ lies in its bounding rectangle. Sum the bounds $64^m\rho^{m/9}$ over those at most $(2m+1)^2$ possible roots and over $m\geq h$. Equation (2.1) makes the sum exponentially small. This proves (2.5) and excludes infinite nesting. The maximal filled sets will be called holes. Each hole has a bad component as its boundary source, and its outer neighbours $W(B)$ belong to $\mathcal C$. To verify the latter assertion, suppose $W(B)$ met another filled set $\overline{B'}$. Its connected good-vertex paths cannot cross the bad boundary $B'$, so all of $W(B)$ would lie in $\overline{B'}$. Every nearest-neighbour path from $B$ to infinity meets $W(B)$. Since the complement of the filled set $\overline{B'}$ is connected to infinity, this forces $B\subset\overline{B'}$, and then $\overline B\subset\overline{B'}$. Maximality rules out that possibility. Boundary paths around distinct holes may share good vertices.

The set $\mathcal C$ is the unique infinite nearest-neighbour component of good vertices. To verify this, take two of its vertices and a finite coordinate path $\gamma$ between them. Every maximal filled set entered by $\gamma$ has its bad component intersecting $\gamma$: on entering the filled set from outside, the first vertex lies on its bad boundary. Replace the part between the first entrance and last exit by a path on $W(B)$. Every replacement lies outside all holes; exterior paths belonging to different holes may overlap, which does not affect this property. There are only finitely many holes meeting $\gamma$, and a replacement introduces no new hole, so these replacements give a path in $\mathcal C$. This set is unbounded. If there are finitely many maximal holes their union is bounded. If there are infinitely many, their exterior neighbours are unbounded: a bounded set of exterior vertices can be adjacent to only finitely many bad components. In both cases there are unboundedly many vertices in $\mathcal C$. A good vertex outside $\mathcal C$ cannot leave its finite hole by a good-vertex path, since the hole's boundary is bad. Thus it belongs to a finite good component. This proves uniqueness as well.

The same construction bounds the length of a detour. For a deterministic nearest-neighbour path $\gamma$, let $S(\gamma)$ be the sum of the sizes of all bad star-components intersecting its vertex set. If its endpoints lie in $\mathcal C$, then there is a path between them, entirely in $\mathcal C$, of length at most

$$
|\gamma|+16 S(\gamma),
\tag{2.6}
$$

within sup distance $S(\gamma)+1$ of $\gamma$. Only maximal holes actually entered need be detoured; their bad components intersect $\gamma$, so their total size is at most $S(\gamma)$. This accounts for enclosing holes as well as for directly encountered bad vertices. Boundary paths do not enter new holes, by the preceding maximality argument.

**Lemma 2 (local connections).** There are constants $C,c>0$ such that for every deterministic lattice square $Q$ of side at most $v$, $v\geq1$, except on an event of probability at most $C e^{-cv}$, every two vertices of $Q\cap\mathcal C$ can be joined by a path of cost at most $Cv$, all of whose vertices are within sup distance $Cv$ of $Q$. The bound is uniform in the location of $Q$. Moreover for a finite vertex set $V$,

$$
\mathbb P(\text{some hole meeting }V\text{ has diameter at least }h)
\leq C|V|e^{-ch}.
\tag{2.7}
$$

*Proof.* The latter estimate is (2.5) and a union bound. For the former we prove the needed sum estimate. If $\gamma$ has at most $d$ vertices, the union $A$ of $\gamma$ and all bad components meeting it is star-connected. All its vertices outside $\gamma$ are bad and

$$
S(\gamma)\leq |A|\leq d+S(\gamma).
$$

For a fixed animal of size $m$ containing the initial vertex of $\gamma$, at least $m-d$ specified vertices are bad if it is this union. When $m\geq2d$, (2.2) bounds that probability by $\rho^{m/18}$. Summing over at most $64^m$ animals gives, for $K\geq2d$,

$$
\mathbb P(S(\gamma)\geq K)
\leq \sum_{m\geq K}64^m\rho^{m/18}
\leq C e^{-cK}.
\tag{2.8}
$$

The union is finite almost surely because $\gamma$ is finite and its intersecting components are finite. For each pair in $Q$, choose the coordinate path that first moves horizontally and then vertically; it has at most $2v+3$ vertices. Take $K=10(v+1)$ in (2.8), use (2.6), and multiply the length bound by $M$, since all the detour's vertices are good. There are at most $(v+2)^4$ endpoint pairs. Their union bound is absorbed in $C e^{-cv}$ after changing $C,c$. The same calculation gives the stated localization. ∎

For independence arguments we must replace membership in $\mathcal C$ by a finite test which is identical in overlapping blocks. For an integer $h\geq1$, define $U_h$ to be the set of vertices $v$ that have a nearest-neighbour path of good vertices from $v$ to sup distance $h$, with all its vertices in $v+[-h,h]^2$. This predicate uses only edge weights incident to that finite box. Always $\mathcal C\subset U_h$. If every hole meeting a finite set $V$ has diameter less than $h$, then

$$
U_h\cap V=\mathcal C\cap V.
\tag{2.9}
$$

A good vertex in a hole has its whole good component confined to that hole, so cannot pass the defining escape test. This proves (2.9). In particular the failure probability in (2.9) is bounded by (2.7). No statement about $U_h$ depends on the boundary conventions of a surrounding block.

Finally, let $g$ be any fixed linear functional and let $P$ be a path in $V$. If every hole meeting $V$ has diameter below $h$, and $P$ contains vertices of $\mathcal C$, keep its subpath $P'$ from its first to its last such vertex. Each deleted end piece lies in one hole until its last step. Its endpoint displacement has sup norm at most $h+1$. By nonnegativity of costs,

$$
t(P')-g(\Delta P')
\leq t(P)-g(\Delta P)+2\|g\|_1(h+1).
\tag{2.10}
$$

If $P$ contains no vertex of $\mathcal C$, it is confined to a single hole, so its defect is at least $-\|g\|_1h$. These statements require no bound on the cost, length, or edge weights of the discarded pieces.

## 3. Local near-optimal travel

**Lemma 3.** Fix $D,\eta,\delta>0$. Uniformly in deterministic vertices $p,q$ with $|q-p|\leq Ds$, with probability tending to one there is a path from $p$ to $q$ of cost at most $\mu(q-p)+\eta s$ within Euclidean distance $\delta s$ of $[p,q]$.

*Proof.* Equation (1.2) implies

$$
s^{-1}\max_{|z|\leq Cs}|T(0,z)-\mu(z)|\to0,
\qquad
\mathbb P\left(\inf_{|z|\geq\delta s/3}T(0,z)\geq\alpha\delta s/6\right)\to1.
\tag{3.1}
$$

For the first limit, separate a fixed ball from its complement and apply (1.2); the finitely many costs in the fixed ball are finite. The second follows directly from the lower bound in (1.2). Translation invariance makes the probabilities the same at every deterministic origin. Divide $[p,q]$ into a fixed number $B$ of equal pieces and round the subdivision points to lattice vertices, keeping the endpoints. Take $B$ large enough that $\beta D/B<\alpha\delta/24$. At each subdivision point apply (3.1). With probability $1-o(1)$ every successive passage time is at most $\mu(q-p)/B+\min(\eta/(4B),\alpha\delta/48)s+O(1)$, and escape to distance $\delta s/3$ costs at least $\alpha\delta s/6$. A path of cost at most this passage time plus one cannot escape, for all large $s$. Concatenating these $B$ paths proves the cost bound and the tube bound. The finite number of translated estimates gives uniformity. ∎

**Lemma 4 (all usable endpoints).** Fix $D,\eta,\delta>0$. Let $V_s$ be any deterministic vertex set of Euclidean diameter at most $Ds$. With probability tending to one, simultaneously every $p,q\in V_s\cap\mathcal C$ have a connection as in Lemma 3. If $h=\lceil s^{1/2}\rceil$, the same assertion with $U_h$ in place of $\mathcal C$ holds with probability tending to one. The latter event is a function of finitely many edge weights, in the Euclidean $\delta s+2h+2$ neighbourhood of the convex hull of $V_s$.

*Proof.* Cover a bounding square of $V_s$ by a deterministic net of mesh $\gamma s$, where $\gamma>0$ will be small and fixed. Its size is bounded in terms of $D,\gamma$. For a net vertex $z$, let $g(z)$ be a nearest vertex of $\mathcal C$, choosing ties by a fixed order of offsets. It exists almost surely. A fixed coordinate path from $z$ to $g(z)$ has a finite random length and finite random cost. These two random variables have distributions independent of the translate $z$. For the bounded number of net vertices, with probability $1-o(1)$ all these paths have length at most $\gamma s$ and cost at most $\eta s/16$.

Apply Lemma 2 in fixed multiples of the $\gamma s$ boxes about every net vertex. On an event of probability $1-o(1)$, every vertex $p\in\mathcal C$ assigned to $z$ can be connected to $g(z)$ with cost at most $C\gamma s$ within distance $C\gamma s$ of $z$. Join next from $g(z)$ to $z$ by the coordinate path just chosen. Apply Lemma 3 to all pairs of net vertices with error $\eta s/4$ and tube radius $\delta s/2$. For arbitrary $p,q\in V_s\cap\mathcal C$, concatenate these two attachments and the net connection. Endpoint changes alter $\mu(q-p)$ by at most $C\beta\gamma s$, and alter the joining segment by Hausdorff distance at most $C\gamma s$. Choose $\gamma$ so small that the sum of all these cost terms and $2C\gamma s$ is at most $3\eta s/4$, and the attachment and segment displacement bounds fit in the remaining $\delta s/2$ tube. This proves the first assertion. None of the choices of $g(z)$ are claimed independent; the bounded union of their finite-cost tail probabilities suffices.

The set $V_s$ has at most $C_D(s+1)^2$ vertices. Equations (2.7)–(2.9) replace $\mathcal C$ by $U_h$ with probability $1-o(1)$. The event being asserted with $U_h$ can itself be tested using the local escape predicates and paths inside the stated tubes. They use only the indicated finite edge neighbourhood. This proves locality independently of the auxiliary global-network proof of its probability. ∎

## 4. Fast crossings in a polynomial window

Fix an arbitrary deterministic $b\in[-1,1]$. Put

$$
u=(1,b),\quad x(z)=z_1,\quad r(z)=z_2-bz_1,\quad m_0=\mu(u).
$$

Let $a_-$ and $a_+$ be the left and right derivatives at zero of the convex function $t\mapsto\mu(u+te_2)$. Define

$$
f_\pm(z)=m_0x(z)+a_\pm r(z),\quad
a=(a_-+a_+)/2,\quad c=(a_+-a_-)/2,\quad f=(f_-+f_+)/2.
\tag{4.1}
$$

These are supporting functionals: the subgradient inequality and positive homogeneity first show $f_\pm\leq\mu$ when $x>0$; a convex combination with $u$ rules out failure at any other point. Averaging proves the claim for $f$. The definitions of the one-sided derivatives give

$$
\mu(u+te_2)-f_\sigma(u+te_2)=o(|t|)
\quad(t\to0,\ \sigma t>0).
\tag{4.2}
$$

For a path write $H=t(P)-f(\Delta P)$ and $H_\sigma=t(P)-f_\sigma(\Delta P)$. These defects are additive and

$$
\min_\sigma H_\sigma(P)=H(P)-c|r(\Delta P)|.
\tag{4.3}
$$

We will use the following elementary finite-range percolation estimate. If events $(G_v)_{v\in\mathbb Z^2}$ are jointly independent on every finite collection with pairwise sup distance greater than a fixed $k_0$, then there is $\zeta(k_0)>0$ such that $\sup_v\mathbb P(G_v^c)\leq\zeta$ implies positive probability of an infinite good path from zero with steps $(1,0),(0,1)$. Here is the proof. Let $S$ consist of sites reached by oriented paths whose sites other than possibly their last are good. If $S$ is infinite, its finitely branching path tree has an infinite branch, all good. If $S$ is finite, orient the boundaries of its unit squares counterclockwise and cancel common sides. The remaining balanced graph decomposes into closed edge-simple trails. Their winding numbers about zero sum to one, so one has nonzero winding. For a trail of length $m$, half the steps point up or left. On each, the site on the left must be bad: its east or north neighbour is outside $S$. At least $m/8$ different sites are forced bad. A greedy selection keeps at least $m/[8(2k_0+1)^2]$ mutually separated sites, with independent badness. A length-$m$ trail winding about zero has at most $C(m+1)^2 4^m$ choices, since it lies within distance $O(m)$ of zero. Thus failure probability is at most

$$
\sum_{m\geq4}C(m+1)^2
\left(4\zeta^{1/[8(2k_0+1)^2]}\right)^m<1
$$

for small enough $\zeta$. Repeated vertices of the contour cause no problem, since its edges are distinct.

**Lemma 5.** Fix $A,R,\varepsilon>0$, a sign $\sigma$, and $C_0<\infty$. As $s\to\infty$ and integers $n$ satisfy $n/s\to\infty$ and $n\leq s^{C_0}$, the probability of a path $P$ from $x=0$ to $x=n$ with

$$
H_\sigma(P)<-\varepsilon s,
\qquad
P\subset\{-An\leq x\leq(1+A)n,\ |r|\leq Rs\}
\tag{4.4}
$$

tends to zero. The same probabilities hold at exact lattice translates.

*Proof.* Suppose they stay above $p_0>0$ along such a sequence. We construct local site events for the preceding oriented-path estimate. First fix

$$
k_0=\lceil 10(A+10)+40\rceil,
$$

choose its $\zeta$, and choose an integer $N$ such that $(1-p_0)^N<\zeta/4$. Put $S=100N(R+1)\lceil s\rceil$, $d=\lceil Ds\rceil$, and $h=\lceil\sqrt{s}\rceil$, where the fixed $D$ is chosen below. At site $v=(v_1,v_2)$ write

$$
i=v_1+v_2,\quad X_i=i(n+d),\quad Y_v=\sigma(i+v_2)S.
$$

Try $N$ exact translates of (4.4), with initial column $X_i$ and vertical translations nearest to

$$
bX_i+Y_v+(2j-N-1)3(R+1)\lceil s\rceil,
\qquad 1\leq j\leq N.
$$

The translated strips are disjoint and lie in $|r-Y_v|\leq S/4$. The original crossing trials are independent, so their probability of all failing is at most $(1-p_0)^N$.

Require instead, for the actual site event, that at least one of these strips contain a path with defect less than $-3\varepsilon s/4$, whose two endpoints belong to $U_h$, and whose first and last longitudinal coordinates lie within $h+1$ of $X_i$ and $X_i+n$, respectively. The common start and end windows are defined by these longitudinal inequalities and $|r-Y_v|\leq S/4+2h+2$. This is a finite event: $U_h$ is a finite predicate. Except on an event of probability $o(1)$, every hole meeting the trial regions has diameter below $h$. This follows from (2.7), since the union has at most $Cns$ vertices and $n$ is polynomial in $s$. On this event, any original successful trial can be trimmed by (2.10). For large $s$ its defect becomes less than $-3\varepsilon s/4$; it cannot have been confined to a single hole. Its new endpoints have exactly the prescribed displacements and belong to $\mathcal C\subset U_h$. Thus failure of the actual trial requirement has probability at most $(1-p_0)^N+o(1)$. We have used independence only for the original deterministic-strip trials, without conditioning on the network event.

For each forward neighbour $v'$ of $v$, impose a second local test: every pair of $U_h$ vertices in the end window at $v$ and the start window at $v'$ can be connected with defect $H_\sigma$ at most $\varepsilon s/4$. Require the path to stay within a fixed small multiple of $s$ of the segment joining its endpoints. Every such displacement $z$ satisfies

$$
x(z)=d+O(h),\qquad S/2-O(h)\leq\sigma r(z)\leq5S/2+O(h).
$$

Choose $D$ large after $N$. Equation (4.2), homogeneity, and $h/s\to0$ then give $\mu(z)-f_\sigma(z)\leq\varepsilon s/8$ for every such pair, for all large $s$. More explicitly, with $S/s\leq C_N$, choose a one-sided contact interval on which the error in (4.2) is at most $\varepsilon|t|/(48C_N)$, and take $D$ so large that $|r(z)/x(z)|$ lies in it. The endpoint union has diameter at most a fixed multiple of $s$. Lemma 4 supplies the remaining error $\varepsilon s/8$ simultaneously for all these pairs, with probability $1-o(1)$, using a tube of radius at most $s/2$. The connector test, including its endpoint eligibility predicates, is finite.

Call a site good if its trial requirement and both connector tests hold. Its failure probability is at most $(1-p_0)^N+o(1)\leq\zeta$ for a sufficiently large member of the sequence. All its tested edges lie, for that member, in

$$
|x-X_i|\leq(A+5)n,\qquad |r-Y_v|\leq5S.
$$

This includes the $U_h$ queries, the trimmed trial windows, and the connector tubes; use $n\geq d+3s$ eventually. If two such regions share a vertex, their indices $i$ and $j=i+v_2$ differ by at most $2(A+5)$ and $10$. Since $v_2=j-i$ and $v_1=2i-j$, the originally chosen $k_0$ bounds their sup distance. Thus separated site tests use disjoint edge sets, jointly. The dependence radius was fixed before $N$ and $D$.

Fix this one scale. With positive probability there is an infinite good oriented path. At each visited site choose a successful trimmed trial and its tested connector to the next selected trial. Both endpoints are eligible for the very same predicate $U_h$, so this concatenation is valid on the good-site event itself; no global event about $\mathcal C$ is required along the infinite path. Prepend any finite path from zero. After $t+1$ trials its defect is at most

$$
C-(t+1)3\varepsilon s/4+t\varepsilon s/4
\leq C-(t+1)\varepsilon s/2.
$$

Its endpoint has $x=t(n+d)+n+O(h)$ and $|r|\leq2tS+O(S)$, hence tends to infinity and has norm $O(t)$ at this fixed scale. The origin shape theorem gives $T(0,z_t)\geq\mu(z_t)-o(t)\geq f_\sigma(z_t)-o(t)$, contradicting the displayed negative linear defect. This proves the lemma. ∎

The polynomial restriction in Lemma 5 is intentional. Every application below has longitudinal span at most a fixed constant times $s^3$, hence at most $s^4$ for all large $s$. No argument uses the unrestricted joint limit for superpolynomial spans.

## 5. Random lowering and characteristic scales

Choose $a_0\leq a_{\rm lo}<b_{\rm hi}<\infty$ such that

$$
p_L:=\nu([0,a_{\rm lo}])>0,
\qquad \nu([0,b_{\rm hi}])<p_c,
\qquad p_H:=\nu((b_{\rm hi},\infty))>0.
\tag{5.1}
$$

Such choices follow from continuity from above at $a_0$ and the definition of essential infimum; $b_{\rm hi}$ can first be chosen above $a_0$ with the stated distribution-function bound, and $a_{\rm lo}$ between them with positive mass below it. This works whether the law is singular, atomic, or absolutely continuous.

For $0<\epsilon<1$, independently for each edge, with probability $\epsilon$ replace its weight if it is greater than $b_{\rm hi}$ by an independent sample from $\nu(\cdot\mid[0,a_{\rm lo}])$. Otherwise retain it. The new weight never exceeds the old weight. Its law has density, with respect to $\nu$,

$$
L_\epsilon(t)=1+\epsilon\left(\frac{p_H}{p_L}\mathbf1_{[0,a_{\rm lo}]}(t)-\mathbf1_{(b_{\rm hi},\infty)}(t)\right),
$$

and direct integration gives

$$
\int L_\epsilon^2\,d\nu
=1+\epsilon^2\left(p_H+\frac{p_H^2}{p_L}\right).
\tag{5.2}
$$

Thus changing a deterministic set of $N$ edges produces a product marginal $Q$ with

$$
\mathbb E\left(\frac{dQ}{d\mathbb P}\right)^2
\leq\exp(CN\epsilon^2).
\tag{5.3}
$$

The product assertion concerns the output marginal on weights; the auxiliary random replacements are independent across edges. It is not an assertion about changing a witness-dependent set of edges.

There is a constant $\theta>0$ such that, as $n/s\to\infty$ and $s\to\infty$, with probability tending to one every path from $x=0$, $|r|\leq8s$ to $x=n$, $|r|\leq8s$ has at least $\theta n$ traversals of edges with $t_e>b_{\rm hi}$. For a simple path these are distinct edges. To prove this, apply (1.2) to $\xi_e=\mathbf1_{\{t_e>b_{\rm hi}\}}$. These weights are iid, bounded, and have zero mass $\nu([0,b_{\rm hi}])<p_c$, so all shape-theorem hypotheses hold. Its norm $\mu_\xi$ has a lower bound $\alpha_\xi|z|$. With probability tending to one,

$$
T_\xi(0,q)\geq\alpha_\xi n/2
\quad\text{for every }q=(n,q_2),\ |r(q)|\leq8s.
$$

Every possible left endpoint $p=(0,p_2)$ satisfies $T_\xi(0,p)\leq |p_2|\leq8s$, by the direct vertical path and the bound $\xi_e\leq1$. Hence

$$
\sum_{e\in P}\xi_e\geq T_\xi(p,q)
\geq T_\xi(0,q)-T_\xi(0,p)
\geq\alpha_\xi n/4
\tag{5.4}
$$

for all such paths on the same event, for all sufficiently large scales. Set $\theta=\alpha_\xi/4$. This is a count proportional to horizontal displacement, not a fraction of the length of every simple path. It uses one deterministic origin and the radial uniformity of its shape theorem, not a growing union over origins.

Set $K=100(1+|a_-|+|a_+|)$. Let $E(s,n)$ be the event that a path from column zero to column $n$ has cost strictly below $m_0n+Ks$ and is confined to

$$
D(s,n)=\{-n\leq x\leq2n,\ |r|\leq8s\}\cap\mathbb Z^2.
\tag{5.5}
$$

**Lemma 6.** For dyadic integers $s\to\infty$, $\mathbb P(E(s,s^3))\to0$.

*Proof.* Put $n=s^3$, and choose a fixed $H$ such that

$$
(b_{\rm hi}-a_{\rm lo})\theta H/2>K+16|a_+|+1.
$$

On every internal edge of $D(s,n)$ perform the preceding random replacement with $\epsilon=Hs/n$. There are at most $144ns$ such edges. On $E(s,n)$ choose the first simple witness in a fixed enumeration of simple paths in this finite graph. Loop erasure ensures existence, and this selection is measurable in the original weights only. Except on an event of probability $o(1)$, (5.4) gives at least $\theta n$ high edges on this witness. Conditional on the original field, the number replaced is binomial with success parameter $\epsilon$. For a binomial $Z$ with mean $v$, exponential Markov gives

$$
\mathbb P(Z<v/2)\leq e^{v/2}\mathbb E e^{-Z}
\leq\exp\{(1/2-(1-e^{-1}))v\}\leq e^{-v/8}.
$$

Thus except with conditional probability at most $e^{-\theta Hs/8}$, the saving on this witness is at least $(b_{\rm hi}-a_{\rm lo})\theta Hs/2$. Its new defect $H_+$ is below $-s$, since its transverse displacement has absolute value at most $16s$.

Let $F_s$ be the event of a path in the same region from column zero to column $n$ with $H_+<-s$. The output marginal $Q$ and (5.3) give

$$
\mathbb P(E(s,n))
\leq o(1)+e^{-\theta Hs/8}+Q(F_s)
\leq o(1)+e^{-\theta Hs/8}
 +e^{72CH^2s^3/n}\mathbb P(F_s)^{1/2}.
$$

The exponent is constant at $n=s^3$, and Lemma 5 makes the last probability tend to zero. The supports and $\mu$ in $F_s$ are those of the original law. No shape theorem for $Q$ has been invoked. ∎

For every fixed $C>0$, $\mathbb P(E(s,n))\to1$ jointly for $s\to\infty$ and $1\leq n\leq Cs$. If $n\to\infty$, use Lemma 3 between zero and $(n,\lfloor bn\rfloor)$ at scale $n$, with error $Kn/(4C)$ and tube radius $\delta n$, where $\delta\leq\min(1/4,1/(2C))$. The tube fits inside (5.5) for large $s$, and its cost is below $m_0n+Ks$. If $n$ is bounded, a coordinate path uses a bounded number of finite weights, has cost bounded in probability, and fits in (5.5) for large $s$. These two cases give the joint assertion by the subsequence criterion.

Fix a threshold $q_0\in(0,1)$, to be chosen in Section 8. For $s_k=2^k$, let $L_k$ be the first dyadic integer $n$ with $\mathbb P(E(s_k,n))\leq q_0$. For all sufficiently large $k$, Lemma 6 and the preceding short-crossing assertion give

$$
L_k\leq2^{3k},\qquad L_k/2^k\to\infty,
\qquad \mathbb P(E(2^k,l))>q_0\quad\text{for every dyadic }l<L_k.
\tag{5.6}
$$

No monotonicity of $E(s,n)$ in $n$ is asserted. The sequence $L_k2^{-4k}\leq2^{-k}$ has infinitely many strict record minima. Let $\mathcal K$ be their indices. For $k\in\mathcal K$ and every earlier existing index $k-j$,

$$
L_{k-j}\geq2^{-4j}L_k.
\tag{5.7}
$$

From now on $k\to\infty$ through $\mathcal K$, and $s=2^k$, $L=L_k=2^m$. Thus $m\leq3k$ and $m-k\to\infty$.

## 6. Grid connections for usable vertices

The grids will reach every integer column. Their endpoints need not be arbitrary vertices on those columns: they will be chosen in $\mathcal C$, within a displacement of order $k^2$ of the desired endpoint. This displacement, unlike an arbitrary endpoint's escape cost, is negligible compared with $s$.

Fix $A,R>0$ and an integer $J\geq1$. Put

$$
h_k=k^2,\qquad
j_* =\left\lceil\frac{m-1}{4}\right\rceil,\qquad
l_j=2^{\max(0,m-4j-1)},\qquad w_j=2^{k-j},
\quad J\leq j\leq j_*.
\tag{6.1}
$$

For fixed $J$ and large $k$, these are integer meshes, each dividing the preceding one, their successive ratios are at most 16, and the last is one. Also

$$
w_j\geq2^{k/4-1}\gg h_k,
\qquad l_j<L_{k-j},
\qquad \mathbb P(E(w_j,l_j))>q_0.
\tag{6.2}
$$

For $l_j>1$ the middle inequality follows from (5.7) with the extra factor $1/2$ in (6.1). For $l_j=1$, use $k-j\geq k/4-1\to\infty$ and (5.6).

**Lemma 7.** There is a fixed constant $C_1$, depending only on the law and the support parameters, with the following property. For fixed $A,R,J$ there is an event of probability at least $1-\beta_J-o_k(1)$, where $\beta_J\to0$, on which all the following assertions hold simultaneously. For every level in (6.1), every aligned grid interval $[X,X+l_j]\subset[-(A+4)L,(A+4)L]$, every real $|r_0|\leq Rs$, and every pair $p,q\in\mathcal C$ on its endpoint columns with $|r(p)-r_0|,|r(q)-r_0|\leq2h_k$, there is a connecting path of cost at most

$$
m_0l_j+C_1j^2w_j,
\tag{6.3}
$$

confined to

$$
X-l_j-C_1j^2w_j\leq x\leq X+2l_j+C_1j^2w_j,
\qquad |r-r_0|\leq C_1j^2w_j.
\tag{6.4}
$$

The same event can require that every hole meeting any fixed enlargement of $\{|x|\leq(A+4)L,|r|\leq Rs\}$ has diameter below $h_k$.

*Proof.* Bin $r_0$ in intervals $[zw,(z+1)w]$, where $w=w_j$. At each fixed level, grid interval, and bin, make $j^2$ trials of $E(w,l)$, $l=l_j$, translated by

$$
(X,\lfloor bX\rfloor+(z+30t)w),\qquad1\leq t\leq j^2.
$$

Their internal edge sets are disjoint, because their transverse centres differ by $30w$ and their strip half-widths are $8w$. Thus all fail with probability at most $(1-q_0)^{j^2}\leq e^{-q_0j^2}$.

Require that all holes meeting the trial regions and a fixed enlarged working rectangle have diameter below $h_k$. All these trial regions lie in a rectangle of longitudinal size $O_A(L)$ and transverse size $O_R(s)$: use $l\leq L$, $|z|w\leq Rs+w$, and $\sup_{j\geq1}j^22^{-j}<2$. Include any desired fixed enlargement by increasing its two fixed constants. It has $O_{A,R}(Ls)\leq O_{A,R}(s^4)$ vertices. Equation (2.7) shows that the hole requirement fails with probability at most $C_{A,R}s^4e^{-ck^2}=o_k(1)$.

Suppose a trial succeeds and $l>h_k+1$. A witnessing path cannot lie in one hole because it spans $l$. Keep its subpath between its first and last $\mathcal C$ vertices. Its cost is no greater than the original cost $m_0l+Kw$. Its two endpoints are within sup distance $h_k+1$ of the original endpoint columns, and their transverse coordinates lie within $Cj^2w$ of every target in the bin. Every desired $p$ on the first column and the trimmed initial endpoint lie in a deterministic square of side $Cj^2w$ about that column. The same is true at the other column. By Lemma 2, except with probability at most $Ce^{-cj^2w}$, all the relevant pairs of $\mathcal C$ vertices can be connected with cost at most $Cj^2w$ and with the localization in (6.4), after enlarging $C$. This is a simultaneous square test; it does not condition on the selected trial or its endpoints. Attach to the trimmed trial using these connections. The resulting cost is bounded by (6.3).

If $l\leq h_k+1$, the two desired endpoints themselves lie in a square of side $C h_k\leq Cw$. Lemma 2 directly supplies a connection costing at most $Cj^2w$. This proves (6.3)–(6.4) in the small-span case without retaining any part of a trial. The same deterministic endpoint squares, enlarged by a fixed factor, handle this case. There is no attempt to leave a trapped original trial endpoint.

At level $j$ the number of grid-interval/bin pairs is at most $C_{A,R}2^{5j}$: $L/l_j\leq2^{4j+1}$, also at the last mesh, and $s/w_j=2^j$. A union bound therefore gives total failure at most

$$
o_k(1)+C_{A,R}\sum_{j\geq J}2^{5j}
\left(e^{-q_0j^2}+Ce^{-cj^2}\right)
=o_k(1)+\beta_J.
\tag{6.5}
$$

This series converges, and its tail tends to zero. Only the raw parallel trials used independence; the attachment estimates and the hole condition were combined by union bounds. ∎

## 7. Negative defects with arbitrary endpoints

**Lemma 8.** For fixed $A,R,\varepsilon>0$, the probability that a path contained in

$$
\{|x|\leq AL,\ |r|\leq Rs\}
$$

has $H_+<-\varepsilon s$ or $H_-<-\varepsilon s$ tends to zero along $\mathcal K$. The endpoints are unrestricted. The convergence is unchanged by exact lattice translations.

*Proof.* Fix $J$ for now and work on the event of Lemma 7, with its hole requirement on a sufficiently large fixed enlargement. Put $l=l_J$. For every $p\in\mathcal C$ in the displayed region choose coarse columns

$$
X_p^-=(\lfloor x(p)/l\rfloor-1)l,
\qquad X_p^+=(\lceil x(p)/l\rceil+1)l.
$$

Their distances to $p$ lie in $[l,2l)$. At every integer column $X$ used below choose a vertex $z_p(X)\in\mathcal C$ with

$$
|r(z_p(X))-r(p)|\leq h_k+1\leq2h_k,
\qquad z_p(x(p))=p.
\tag{7.1}
$$

Such a vertex exists: start at $(X,\lfloor bX+r(p)\rfloor)$ and, if necessary, move vertically until leaving its hole. The hole diameter bound forces this within $h_k+1$ steps; distinct maximal holes are not nearest-neighbour adjacent, so its first exit is in $\mathcal C$. The chosen working enlargement covers every queried point. The special choice at $x(p)$ is permitted by $p\in\mathcal C$.

Decompose $[X_p^-,x(p)]$ into one full interval of mesh $l_J$ followed by a greedy decomposition using finer meshes. There are at most 16 intervals per level, and mesh one reaches the endpoint exactly. Apply Lemma 7 to consecutive vertices (7.1), always with the common target $r_0=r(p)$. This yields an entrance from $X_p^-$ to $p$. Decomposing from the right endpoint similarly gives an exit from $p$ to $X_p^+$. For either support their defects are at most

$$
16C_1s\sum_{j\geq J}j^22^{-j}+2|a_\sigma|h_k.
\tag{7.2}
$$

Only the total transverse displacement enters the support term, so no rounding error is accumulated per level. All these paths lie, for sufficiently large $k$ at fixed $J$, in

$$
|x|\leq(A+4)L,\qquad |r|\leq(R+C_2)s
\tag{7.3}
$$

for a fixed $C_2$. Indeed the total longitudinal excursion from the attached vertex is at most $4l_J+2C_1s$, and $L/s\to\infty$; the transverse excursion is bounded by $2C_1s$, apart from the $o(s)$ displacement in (7.1). These conclusions hold simultaneously for every usable endpoint.

Now let $P$ be an arbitrary path of defect $H_\sigma(P)<-\varepsilon s$ in the original region. For large $k$ it cannot remain in a single hole. Trim it to its first and last $\mathcal C$ vertices, denoted $p,z$. By (2.10),

$$
H_\sigma(P')< -\varepsilon s+2\|f_\sigma\|_1(h_k+1).
\tag{7.4}
$$

Thus $H_\sigma(P')<-3\varepsilon s/4$ for large $k$. The endpoints still belong to the original region. Nonnegative cost implies

$$
x(z)-x(p)\geq-C_3s,
\qquad C_3=2R\max(|a_-|,|a_+|)/m_0.
\tag{7.5}
$$

Choose $J$ large enough that $32C_1\sum_{j\geq J}j^22^{-j}\leq\varepsilon/8$. Next take $k$ large enough that all terms proportional to $h_k$ in (7.2) and (7.4), including both extensions, are together at most $\varepsilon s/8$. Prepend the entrance at $p$ and append the exit at $z$. The new path has defect below $-\varepsilon s/2$, stays in (7.3), and has positive span

$$
n'=X_z^+-X_p^-\geq2l_J-C_3s\geq l_J,
\qquad l_J=2^{-4J-1}L,\quad l_J/s\to\infty.
\tag{7.6}
$$

Its endpoint columns are multiples of $l_J$ in $[-(A+2)L,(A+2)L]$, so there are only boundedly many ordered pairs at fixed $A,J$. Translating the first column by $(X_p^-,\lfloor bX_p^-\rfloor)$ changes transverse phase by at most one. Since $L/n'\leq2^{4J+1}$, the translated region (7.3) fits in

$$
-A_Jn'\leq x\leq(1+A_J)n',\qquad |r|\leq(R+C_2+1)s
$$

for a fixed $A_J$. Moreover $n'\leq C_A L\leq C_A s^3\leq s^4$ eventually. Lemma 5 applies to each pair, uniformly over the bounded list: a sequence violating uniform convergence would contradict its stated joint limit. A union over both signs still has probability $o_k(1)$. Consequently, for every sufficiently large fixed $J$,

$$
\limsup_{k\in\mathcal K}\mathbb P(\text{the event of Lemma 8})\leq\beta_J.
$$

Now let $J\to\infty$. This order of limits fixes every coarse-pair constant before the crossing lemma is used. Translation invariance proves the last assertion. ∎

## 8. Disjoint witnesses exclude a corner

We first establish the exact BK form used here. Suppose $A_1,\ldots,A_q$ are events, each the existence of a path in a prescribed family in a finite edge set satisfying a strict inequality $t(P)<b_i(P)$, with a deterministic bound. The probability that there are witnesses with pairwise disjoint edge sets is at most $\prod_i\mathbb P(A_i)$. The events may repeat, and their test regions may overlap.

To prove this from finite Bernoulli BK, represent $t_e=\Phi(U_e)$ using the increasing quantile and independent uniform variables. Expand each uniform in independent fair binary bits and round it up at precision $r$ by $U_e^{(r)}=2^{-r}+\sum_{j=1}^r2^{-j}B_{e,j}$. Set $\Phi(1)=+\infty$. Then $\Phi(U_e^{(r)})\downarrow\Phi(U_e)$ almost surely on the finite union of relevant edge sets: a monotone function has at most countably many discontinuities, which a uniform variable avoids. At each precision the path inequalities are decreasing events of finitely many independent bits. A path witness fixes the bits on its edges. Complementing bits gives increasing events and disjoint bit certificates. An increasing event certified by some realized bits is also certified by the one-bits among them: set every other coordinate to zero, keep the certified coordinates fixed, and then use monotonicity. Thus finite Bernoulli BK, iterated by grouping disjoint certificates, gives the product bound. At finer precisions the rounded disjoint-witness events increase. Every finite collection of original strict witnesses eventually satisfies all its rounded inequalities, since its finitely many path costs converge. Conversely rounded witnesses are original witnesses. Continuity of probability from below gives the asserted weighted version. Atomlessness is not used.

Suppose now, towards a contradiction, that $c>0$ in (4.1). Put $\eta=\min(1,c/4)$ and choose $q_0>0$ so small that

$$
400(2q_0)^{1/16}<1/2.
\tag{8.1}
$$

Use this threshold in Sections 5–7. For $(i,z)\in\mathbb Z^2$ put

$$
v_{i,z}=(iL,\lfloor biL\rfloor+zs),\qquad
B_{i,z}=v_{i,z}+\{|x|\leq4L,\ |r|\leq4s\}.
$$

Let $A_{i,z}$ be the union of (i) the existence in $B_{i,z}$ of a path with $H_+<-\eta s$ or $H_-<-\eta s$, and (ii) $E(s,L)$ at the translate $v_{i+1,z}$. These are decreasing finite-edge path events of the BK form just proved; they do not include the network or local eligibility tests. By Lemma 8 and the definition of $L$, one sufficiently large record index gives

$$
\sup_{i,z}\mathbb P(A_{i,z})\leq2q_0.
\tag{8.2}
$$

Choose this same index to have $s\geq2$ and

$$
C_f:=\max(|m_0-ab|,|a|)\leq\eta s,
\quad 2m_0L-|a|(s+1)>\eta s,
\quad 3\eta s+2|a|(s+1)<Ks.
\tag{8.3}
$$

The first two hold as $s,L/s\to\infty$, and the last follows from the fixed definition of $K$. Fix $s,L$ permanently after making these choices.

Take a finite simple path from zero. Starting at $(x_0,r_0)$, end a full piece at the first vertex with $|x-x_0|\geq2L$ or $|r-r_0|\geq s$, and repeat; retain a final remainder. Call these pieces chunks and give each the index $(i,z)=(\lfloor x_0/L\rfloor,\lfloor r_0/s\rfloor)$. A nearest-neighbour step changes each of $x,r$ by at most one. Hence every chunk, and every subpath in it, lies in its $B_{i,z}$: longitudinal offsets lie in $[-2L,3L)$ and transverse offsets have magnitude at most $2s+2\leq4s$.

A full chunk $Q$ with $H(Q)<\eta s$ contains a witness for $A_{i,z}$. If its transverse displacement has magnitude at least $s$, (4.3) gives $\min H_\sigma(Q)<(\eta-c)s\leq-3\eta s$. If it exits backwards by $2L$, nonnegativity and (8.3) instead give $H(Q)>\eta s$, which is impossible. For a forward exit, let $y$ be its first visit to column $(i+2)L$ and $x$ its last preceding visit to $(i+1)L$. Their intervening subpath $Q'$ stays between these columns and inside the translated strip for $E(s,L)$ at $v_{i+1,z}$. Write $Q=Q_{\mathrm{in}}Q'Q_{\mathrm{out}}$. If either outer piece has $H<-\eta s$, it is a witness of type (i), since $\min H_\sigma\leq H$. Otherwise $H(Q')<3\eta s$, and its transverse displacement is at most $2(s+1)$. Equation (8.3) then gives

$$
t(Q')<m_0L+3\eta s+2|a|(s+1)<m_0L+Ks,
$$

so it is a witness of type (ii).

For a chunk $Q$ let $M_Q$ be the largest number of edge-disjoint witnesses for its event using only its edges. Every witness uses an edge, so this maximum is finite and attained. Every oriented edge has defect at least $-C_f\geq-\eta s$. Split off the first prefix of $Q$ whose defect is below $-\eta s$ and repeat on the remainder. Each removed prefix has defect at least $-2\eta s$, because its last edge decreases a previous value at least $-\eta s$ by at most $C_f$. Each is a type (i) witness. Simplicity makes their edges disjoint. The unsplit remainder has defect at least $-\eta s$. Therefore

$$
H(Q)\geq-\eta s-2\eta sM_Q.
\tag{8.4}
$$

For a full chunk with $M_Q=0$ the preceding cheap-chunk argument gives $H(Q)\geq\eta s$. If $M_Q\geq1$, (8.4) implies $H(Q)\geq\eta s-4\eta sM_Q$. Summing over the $N$ full chunks and final remainder gives

$$
H(P)\geq(N-1)\eta s-4\eta sM_{\mathrm{tot}},
\tag{8.5}
$$

where $M_{\mathrm{tot}}$ is their total witness multiplicity. Witness families from different chunks are edge-disjoint because the original path is simple, even if its coarse indices repeat.

If a simple path with $N$ full chunks has $H(P)<N\eta s/2$, (8.5) gives $M_{\mathrm{tot}}>N/8-1/4$. For all large $N$ select exactly $t_N=\lfloor N/16\rfloor$ witnesses. The initial chunk index is $(0,0)$; both coordinates of consecutive indices differ by at most three. There are at most $49^N$ itineraries of the $N+1$ chunk positions. For each itinerary, the allocations of $t_N$ witnesses to these positions number

$$
\binom{N+t_N}{t_N}\leq2^{N+t_N}\leq4^N.
$$

Each allocation specifies a deterministic list of $t_N$ events, with repetitions allowed. Weighted BK and (8.2) bound its disjoint occurrence probability by $(2q_0)^{t_N}$. This already includes every possible choice of the microscopic witness paths. Consequently

$$
\mathbb P\left(\exists\text{ simple }P\text{ from }0\text{ with }N
\text{ full chunks and }H(P)<N\eta s/2\right)
\leq196^N(2q_0)^{\lfloor N/16\rfloor}.
\tag{8.6}
$$

Equation (8.1) makes the bound summable in $N$. Borel–Cantelli shows that almost surely every sufficiently long simple path, simultaneously, has $H(P)\geq N\eta s/2$.

Now take $z_t=(t,\lfloor bt\rfloor)$ and a path of cost at most $T(0,z_t)+1$, erasing its loops. The result $P_t$ is simple and still has cost between $T(0,z_t)$ and $T(0,z_t)+1$. The shape theorem and $f(z_t)=m_0t+O(1)$ give $H(P_t)/t\to0$. Each of its chunks changes $x$ by at most $2L$, so $N_t+1\geq t/(2L)$. The almost-sure simultaneous bound from (8.6) instead gives

$$
\liminf_{t\to\infty}\frac{H(P_t)}t
\geq\frac{\eta s}{4L}>0.
$$

This is a contradiction at the single fixed scale $s,L$. Thus $c=0$ for the arbitrary deterministic direction $b$.

## 9. Conclusion of Theorem 1

At $u=(1,b)$ the two transverse derivatives agree, say with value $a$. Writing a nearby vector as $xu+re_2$, with $x\to1$, homogeneity gives

$$
\mu(xu+re_2)=x\mu(u+(r/x)e_2)
=xm_0+ar+o(|r|).
$$

For $r=0$ the equality is exact; otherwise $|r|$ is bounded by a constant times the distance to $u$. This is the Fréchet expansion. Homogeneity and signed-coordinate permutations cover every nonzero vector. The norm is deterministic, so excluding a corner for each arbitrary deterministic $b$ proves the conclusion for all $b$ without an uncountable intersection of probability-one events.

Any supporting functional at $u$ must have its value on $e_2$ between the two one-sided derivatives, by testing $u+te_2$ for positive and negative $t$. It is consequently unique. At a unit-ball boundary point, normalizing a supporting line to value one identifies it with this functional, since zero is interior to the ball. The functionals vary continuously off zero: they belong to a fixed compact dual ball, and any subsequential limit of supports at $u_n\to u\ne0$ supports the norm at $u$, hence equals its unique support. Finally

$$
\theta\longmapsto\frac{(\cos\theta,\sin\theta)}{\mu(\cos\theta,\sin\theta)}
$$

is a $C^1$ parametrization of the unit sphere; the determinant of its position and derivative is $1/\mu(\cos\theta,\sin\theta)^2>0$. It is regular. This proves Theorem 1.

## 10. Exact scope with atoms

The proof has two distinct threshold checks. Nondegeneracy of the original norm uses its zero atom below $p_c$, as in the quoted shape theorem. The lowering argument uses a stronger requirement only when the essential infimum is positive: it needs a threshold $b_{\rm hi}>a_0$ with $\nu([0,b_{\rm hi}])<p_c$. Such a threshold exists exactly when $\nu(\{a_0\})<p_c$. No atomlessness, absolute continuity, or edge mean is used elsewhere.

Under the same moment condition, when $\nu(\{0\})\geq p_c$, the degenerate shape-theorem conclusion in Auffinger–Damron–Hanson, Remark 2.17, gives zero time constant. This is not a nondegenerate norm or a compact limit ball; its boundary regularity is a different question from Theorem 1.

For an explicit law covered by the theorem despite infinite edge mean, take $\mathbb P(t_e>t)=(1+t)^{-3/5}$. It is atomless,

$$
\mathbb E\min(t_1,t_2,t_3,t_4)^2
=2\int_0^\infty t(1+t)^{-12/5}\,dt=25/7,
\qquad \mathbb E t_e=\infty.
$$

There are also purely singular examples with infinite mean. Let $N$ be a positive integer with $\mathbb P(N\geq n)=n^{-3/5}$ for $n\geq1$, and let $C$ be an independent atomless Cantor-distributed variable on $[0,1/2]$. The law of $N+C$ is atomless and is carried by a countable union of null sets, hence is singular. Its tail is comparable to $t^{-3/5}$ for large $t$, by $N\leq N+C\leq N+1/2$. Therefore its edge mean diverges and its four-fold minimum has finite second moment. Its atom at the infimum is zero, so it too is covered by Theorem 1.

For a norm, every point in the relative interior of a nontrivial straight boundary segment has a unique supporting line. Indeed if $z=(1-t)x+ty$, $0<t<1$, and a normalized support $g$ has $g(z)=1$ and $g\leq1$ on the ball, then $g(x)=g(y)=1$. Its line must be the line through the two distinct endpoints. The same one-sided-derivative argument in Section 9 proves differentiability at $z$. This elementary fact gives no conclusion about the endpoints.

An unrestricted atomic differentiability theorem is false. For the deterministic law $t_e=a_0>0$, $T(x,y)=a_0|x-y|_1$ because every path has at least the coordinate distance in edges and a coordinate path attains it. Hence $\mu(z)=a_0|z|_1$. At $(1/a_0,0)$ the transverse one-sided derivatives are $-a_0$ and $a_0$, so the endpoint of each incident flat edge is not differentiable. This example satisfies the moment assumption and has a nondegenerate norm.

The present proof does **not** determine the endpoints of flat edges for nonconstant laws with a positive infimum atom at or above $p_c$. It also does not assert that the condition on that atom is necessary for differentiability. Bernoulli marking ceases to have a positive norm when its zero atom reaches the threshold, so (5.4) is unavailable; this is an exact limitation of this mechanism. Endpoint differentiability in the larger-atom cases remains **OPEN in this packet**, and no external theorem about such endpoints has been used. Likewise no assertion of strict convexity has been made.
