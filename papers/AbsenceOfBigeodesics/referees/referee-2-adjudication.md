# Adjudication of the second referee report on PDF 2 (frozen-v1)

Editor: the PDF 2 orchestrator (Claude Opus 5.5), 2026-11-21, under `REPAIR-2-BRIEF.md`.
Report adjudicated: `referee-2/REPORT.md` (copy of
`team/t345/release-referees-2026-11-20/pdf2-referee-2/REPORT.md`, sha256 in `SOURCE-SHA256SUMS`; verdict
"ACCEPT AFTER REPAIRS"; 12 findings: 3 INCOMPLETE, 8 MINOR, 1 EXPOSITION with five parts).
Verdicts: ACCEPT (apply as proposed), ACCEPT-MODIFIED (apply the corrected change stated here), DECLINE (with reason).

## Sources consulted

- The frozen text `frozen-v1/src/*.tex` (= `paper/src/` before this round; checked identical, SHA256SUMS 20 OK).
  Line numbers below refer to it.
- The sealed Lean route at the pin `lean/`@0cdc7781 (read only, no builds): `work/lean-route-A1.md`,
  `work/lean-route-A2.md`, and the declarations named under "Lean facts".
- PDF 1 (`release-pdf1/frozen-v4/src/`, the cited [CG]) for (I1)–(I11) and Lemma 9.5 (planar circular order:
  the cyclic order of finitely many ends is the exit order of their disjoint tails from a large box), and its
  Appendix A (errata of [AH]).
- [AH] (`referee-1/ah.txt`: Section 4.6 is the proof of Proposition 4.5; Lemma 6.7 contains (18)); [OpenAI]
  source (`neon-a2-bigeo/sources/openai-no-bigeodesics/`: Sections 3–8 are the final argument, Theorem 2.3 the
  structural input citing [AH, Theorems 2.5–2.6, 10.8–10.11, Proposition 4.5], Appendix A the boundary comparison).
- The released repository `nitromannitol/FPP-Geodesics` (via `gh api`, read only): commit 55f6095, PDF 1's
  updated Appendix B (`papers/CoalescingGeodesics/src/appB-lean.tex`), and CI run 44817630963.
- Kechris, Classical Descriptive Set Theory, Theorems 18.1, 21.10, 28.8 as quoted in (T4) of Section 2.

## Lean facts the verdicts rely on

- **L1 (finding 1).** F616 `oneSided_Gp_eq_of_lowering` (`AhlbergHoffman/A2/PartF/Obligations/Selector.lean:296`)
  proves (S2). Its proof plan is the printed one, with two inputs the text does not state: F220
  (`G_{ρ+}(x;ω′) = min_⪯ 𝓘_ρ(x;ω′)` in the order of ω′) and F634 `coalesce_canonical_of_lowering`
  (`Obligations/AnchoredExcessRedraw.lean:66`: for every r ∈ Q and x, `G_r(x;ω′)` coalesces with `G_r(x;ω)` when ω′
  lowers one edge of ω), used with r = r⋆ ∈ Q to identify the cut ends, so that the orders of ω and ω′ agree.
- **L2 (finding 2, Section 10).** F109 `integral_midDisp_inner_level` (`Obligations/OneCornerCrossing.lean:308`)
  proves `∫ d_mid dM = −Rot(E A(e₁), E A(e₂))` in three written steps: (a) `d_mid = z₁ + m∘S − m` with bounded
  midpoint offsets, a coboundary of integral 0 since S preserves the finite measure M; (b) coarea over the pieces
  and the two triangles of the reference cell, each triangle contributing `−Rot g_Δ · Area(Δ)`; (c) stationarity,
  `E[g_{Δ₁}+g_{Δ₂}] = 2(E A(e₁), E A(e₂))`. The Lean uses the cell form (diagonal crossings skipped); by R2(c) the
  paper keeps the triangulation 𝒯_tri, for which the same three steps hold verbatim.
- **L3 (finding 2, Section 15).** F812 `integral_markedVelocity_e2` (`Obligations/MarkedCrossing.lean:556`) proves
  the drift display of the proof of Theorem 1.2: `∫ v dM_var = ∫ z₁ dM_var` (F810, Birkhoff), the per-cell flux,
  the identity `∫_0^𝔏 (a_{ρ,t}(y) − a_{ρ,t}(x)) dt = (B_{ρ−} − B_{ρ+})(x,y)` of Lemma 14.4(c), the measure
  preservation of Lemma 14.4(d), and θ_{e₂}-invariance; positivity from F659.
- **L4 (finding 3).** The Lean forms of Propositions 5.5 and 6.4 (`P1.ae_opposite_coalescence`,
  `P2.ae_no_forks`) are almost-sure statements; the correspondence table already marks both PARTIAL (R3). The Lean
  neither needs nor states invariance of the events.
- **L5 (R7, axioms).** Public commit 55f6095 contains all 3,680 `.lean` files of `lean/`@0cdc7781 byte-identical
  (paths without the `lean/` prefix; 4 added files: the BigeodesicsA2 comparator and `scripts/Axioms.lean`). CI run
  44817630963 ("Build and verify", same `.lean` files) prints "check-axioms: PASS (53 theorems checked)", with
  `AhlbergHoffman.Bigeo.no_bigeodesic` and `AhlbergHoffman.A2.no_bigeodesic_a2` both depending only on
  `Classical.choice`, `Quot.sound`, `propext`. (No Lean build was run here.)

## Verdict table

| # | Severity | Verdict | Reason | Where to edit |
|---|---|---|---|---|
| 1 | INCOMPLETE | ACCEPT | True: (S2) compares g′ (minimal in ω′'s order) with g (minimal in ω's order) without showing that the two orders agree; F616 uses F634 for exactly this (L1). The referee's argument is the Lean's. | 14-a2-final.tex l.58 (S2) |
| 2 | INCOMPLETE | ACCEPT | True: the displays identify the integral of the midpoint displacement with the integral of the triangle chords, and the drift with the expected flux, in one sentence each; the coboundary step, the bijection of pieces and the stationarity step are not written. F109 and F812 prove both displays with the referee's steps (L2, L3). | 10-a2-corners.tex l.22–26; 15-a2-var.tex l.98–101 |
| 3 | INCOMPLETE | ACCEPT-MODIFIED | The construction is correct and is applied as proposed. The diagnosis is not borne out: no statement of the paper asserts invariance of Ω_opp or Ω_nofork, and no later step uses it (§6 l.58 uses Ω_opp pathwise; Cor. 6.5 is pathwise; §7 l.98 and l.136 reach Ω_nofork through laws absolutely continuous with respect to P; §8 uses Ω₀). Severity MINOR. Applied so that every full event of the paper is translation-invariant, as in Part II and the convention of (I1); the statements gain "translation-invariant". | 05-a1-opposite.tex l.72–76; 06-a1-budget.tex l.54, l.64 |
| 4 | MINOR | ACCEPT | True: y_I(x) is finite only almost surely on B_I(x), while the conclusion is stated for every x with ω ∈ B_I(x); "Λ∩(x,∞)e₁" is unclear notation. | 11-a2-chart.tex l.76–84, l.102–110 |
| 5 | MINOR | ACCEPT | True: the two projections of E₁, E₂ do not show universal measurability of A_M^raw when the supremum is attained only in the limit; the threshold test does. The modification events of the single-edge couplings are intersected over the countably many edges. | 12-a2-detour.tex l.24–30 |
| 6 | MINOR | ACCEPT | True: w_n is chosen for a given M, so "w_n → ∞" needs one sequence. The last meeting of G_{q_n}(z) with g₂ along g₂ is one (the intersection is finite: distinct ends and unique finite geodesics). | 12-a2-detour.tex l.90 |
| 7 | MINOR | ACCEPT-MODIFIED | The attribution is not wrong: (T4) cites [Kechris, Theorem 21.10] (Lusin: analytic sets are universally measurable), which gives the stated 𝓕-measurability. The proposed route is also correct and gives more (a Borel section count): every section of 𝒳 is finite on Ω₂ (Corollary 12.2 via Proposition 11.2(ii)) and empty off Ω₂ ∩ A_{H₀}(0), so each F ∩ (Ω × c) has finite, hence compact, sections and a Borel projection by Arsenin–Kunugui (T4). Apply the Borel route. | 13-a2-palm.tex l.15 |
| 8 | MINOR | ACCEPT-MODIFIED | "A much larger class of stationary laws" is Scott's binding R15 wording and stays (RULINGS R19); the text already says that (A1) is not contained in A2. Add the exact comparison with the referee's three examples to §1.4 (verified below). | 01-intro.tex l.99–101 (and l.7 unchanged) |
| 9 | MINOR | ACCEPT-MODIFIED | Accept the attribution of the architecture of Part I and the precise description of the preprint's dependence; keep "unconditionally" (R15). Abstract and §1.4 reworded as below; cite [OpenAI, Theorem 2.3], [OpenAI, Sections 3–8], [OpenAI, Appendix A] and the incomplete steps [AH, Section 4.6] and [AH, Lemma 6.7, (18)]. | 00-abstract.tex; 01-intro.tex l.7, l.92–96 |
| 10 | MINOR | ACCEPT-MODIFIED | True: the §1.3 sentence drops the definition of the family and the restriction to finite detour costs. Replace by the referee's narrowing, in the paper's terms (no "conditional redraw" jargon beyond the text's own). | 01-intro.tex l.85 |
| 11 | MINOR | ACCEPT-MODIFIED | True for the inputs row: [CG, Appendix B] states the scope of its formal counterparts and omits some inputs. Change both rows that say "formalized there" (Theorem 3.1 row and (I1)–(I11) row). | appA-lean.tex l.60, l.88 |
| 12a | EXPOSITION | ACCEPT | True: 𝒮⁺ need not be open (rounded square), and openness is not used (proof l.35). | 04-a1-charts.tex l.27 |
| 12b | EXPOSITION | ACCEPT | Keep the jump test within the pairs satisfying the separation condition; say that the maps σ_{x,y,q} do not depend on m. | 05-a1-opposite.tex l.28–32 |
| 12c | EXPOSITION | ACCEPT | "condition (i)" → "clause (i) of the definition of E_J(ω) in Section 5". | 06-a1-budget.tex l.60 |
| 12d | EXPOSITION | ACCEPT | Say that each triple has the product of its marginals and the triples are independent across edges. | 07-a1-perturb.tex l.7 (and the parallel sentence of Lemma 7.2, if any) |
| 12e | EXPOSITION | ACCEPT | The connector β runs from q⁺ to q⁻ with its interior in int Q_R; the tails are taken after the last exit from Q_R. | 10-a2-corners.tex l.6 |

Counts: 12 findings (16 rows). ACCEPT 9 rows (1, 2, 4, 5, 6, 12a–e count as one finding: 12), ACCEPT-MODIFIED 6
findings (3, 7, 8, 9, 10, 11), DECLINE 0. By finding: ACCEPT 6 (1, 2, 4, 5, 6, 12), ACCEPT-MODIFIED 6, DECLINE 0.
The three INCOMPLETE findings are repaired in the text.

## Exact edits

### Finding 1 — (S2), 14-a2-final.tex l.58

Replace the order argument of (S2) by the following, keeping the last sentence ("Moreover, its segment …") as is.
Write ⪯ for the order of ω and ⪯′ for that of ω′, until they are shown to agree.

1. *The two orders agree on the rays involved.* Apply (S1′) with q = r⋆ ∈ Q (r⋆ = Rot⁻¹ρ_ℓ ∈ Q, Section 11): for
   every u, G_{r⋆}(u;ω′) and G_{r⋆}(u;ω) share a tail, so the cut end Γ⋆ is the same for ω and ω′. Every
   ω′-geodesic ray has a tail that avoids e and is therefore an ω-geodesic ray (a path avoiding e has the same
   passage time in ω and ω′, and T_{ω′} ≤ T_ω). By (I2) ([CG, Lemma 9.5]) the circular order of finitely many
   distinct ends is the order in which disjoint tails of representatives leave a large box, which depends only on
   the tails; so for rays of ω and ω′ alike, end(h) ⪯′ end(h′) iff end(h) ⪯ end(h′).
2. g := G_{ρ+}(x₁;ω) is an ω′-geodesic ray of slope ρ (as now), so g ∈ 𝓘_ρ(x₁;ω′) and g′ ⪯ g (minimality of
   g′ = G_{ρ+}(x₁;ω′) in ω′'s order and step 1).
3. If e ∉ E(g′): g′ is an ω-geodesic ray of slope ρ, g ⪯ g′, so end(g) = end(g′); distinct rays from one vertex
   have distinct ends (A2(iv), (I1)), so g′ = g ∋ e, a contradiction.
4. If e ∈ E(g′): as now, u₁ = p and g′[x₁,q] = g[x₁,q]; the tail g′[q,∞) avoids e, so it is an ω-geodesic ray
   from q of slope ρ, and compatibility of G_{ρ+}(·;ω) gives g[q,∞) = G_{ρ+}(q;ω) ⪯ g′[q,∞). Ends: end(g) ⪯
   end(g′) ⪯ end(g), so end(g) = end(g′), and g′ = g as two ω′-geodesic rays from x₁ with the same end (A2(iv),
   (I1) in ω′).

On an isolated side (ρ ∈ Q, G_{ρ+} = G_ρ) the same argument applies; no separate case is needed, but the writer
may add the one-line remark that G_ρ is then the unique ray of slope ρ (I7).

### Finding 2 — the drift displays

**Section 10 (10-a2-corners.tex, the paragraph at l.22 and the display l.23–25).** Replace the one-sentence
identification by three labelled steps, keeping the display and the sentence after it.

- *(a) Coboundary.* For χ = (ω,s,e⃗) ∈ Σ_cross let p₀(χ) be the point where the level curve crosses e⃗ and
  m(χ) the midpoint of e⃗ (both in [0,1]²). Then the crossing point on ẽ₁ is z₁ + p₀∘S and its midpoint is
  z₁ + m∘S, so d_mid = z₁ + m∘S − m and the chord p₁ − p₀ = z₁ + p₀∘S − p₀. Since M is finite, S preserves M and
  m, p₀ are bounded, ∫ (m∘S − m) dM = ∫ (p₀∘S − p₀) dM = 0, hence ∫ d_mid dM = ∫ z₁ dM = ∫ (p₁ − p₀) dM.
- *(b) One triangle.* For an affine function with gradient g on a triangle Δ and a level s meeting the interior
  of Δ, the level chord oriented with the larger values on its left is ℓ(s)·(−Rot g/|g|), ℓ(s) its length, and
  ∫ ℓ(s) ds = |g|·Area(Δ) by slicing perpendicular to g; so ∫ c_Δ(s) ds = −Rot g · Area(Δ), also when g = 0.
- *(c) Pieces and stationarity.* Each of the six oriented edges e⃗ ∈ E⃗⁰_tri has exactly one triangle of 𝒯_tri
  on its left, a translate z(e⃗) + Δ_i of Δ₁ or Δ₂; this is a bijection between E⃗⁰_tri and the six pairs
  (Δ_i, side of Δ_i), the side oriented with Δ_i on its left. For χ with edge e⃗, p₁ − p₀ is the level-s chord of
  the triangle on the left of e⃗, and a level s meets that triangle entering through e⃗ exactly when
  A(x⁻) > s > A(x⁺). The skew map (ω,s) ↦ (θ_{z(e⃗)}ω, s − A(z(e⃗))) preserves P ⊗ ds and moves the chord to the
  same chord of Δ_i (translated). Summing the six pieces gives ∫ (p₁ − p₀) dM = E[∫ (c_{Δ₁} + c_{Δ₂})(s) ds] =
  −½ Rot E[g_{Δ₁} + g_{Δ₂}], and the existing stationarity computation gives the display.

**Section 15 (15-a2-var.tex l.98–101).** Replace the sentence "Summing the triangle flux … yields, by Proposition
14.3(ii)," by the same three steps for M_var: (a) ∫ v dM_var = ∫ z₁ dM_var by Birkhoff (T1) (z₁ bounded,
M_var finite), and z₁ = (p₁ − p₀) − (p₀∘S − p₀) as in Section 10, the level rescaling in S not moving the
crossing point; (b) per triangle as in Section 10; (c) the six pieces moved to the reference cell by the map of
Lemma 14.4(d) with z = z(e⃗), which preserves P(dω)Σ_ρ 1{0<t<𝔏_ρ}dt ds and maps the level-s chord of
a_{ρ,t} in z + Δ_i to the corresponding chord in Δ_i; so ∫ z₁ dM_var = E Σ_ρ ∫₀^𝔏 −½ Rot (g_{Δ₁} + g_{Δ₂}) dt.
The e₂-component of −Rot g is −g₁, and (g_{Δ₁})₁ = a(e₁) − a(0), (g_{Δ₂})₁ = a(e₁+e₂) − a(e₂). Lemma 14.4(c)
(the identity in (a2:eq:multi-var-bound)) integrates t: the result is
½ E Σ_ρ [(B_{ρ+} − B_{ρ−})(0,e₁) + (B_{ρ+} − B_{ρ−})(e₂,e₁+e₂)]; covariance of B_{ρ±} (Section 13 display),
invariance 𝒥⁺_int(θ_{e₂}ω) = 𝒥⁺_int(ω) (Proposition 14.3) and θ_{e₂}-invariance of P give the display; the
first inequality of (a2:eq:multi-var-bound) gives integrability (Fubini, T3). Positivity is Proposition 14.3(ii)
as now.

### Finding 3 — 05-a1-opposite.tex, 06-a1-budget.tex

- Prop. 5.5 statement: "There is a translation-invariant Borel event Ω_opp ∈ 𝓕₀ with P(Ω_opp) = 1 (contained in
  Ω₀) …". Proof, last sentence: call the countable intersection A; set Ω_opp := ⋂_{v∈Z²} θ_v⁻¹A. It is Borel,
  has probability 1 (stationarity, countable intersection), is translation-invariant, and lies in A ⊂ Ω₀, so the
  coalescence property holds on it.
- Prop. 6.4 statement: "There is a translation-invariant Borel event Ω_nofork …". Proof, last sentence: the union
  of the fork events over x ∈ Z² and the countably many charts is translation-invariant (F^up_{J,x} =
  θ_x⁻¹F^up_{J,0}, l.51, and likewise for lower forks), so Ω_nofork := Ω_opp minus that union is
  translation-invariant.

### Finding 4 — 11-a2-chart.tex

Define y_I(x) := min{y ∈ Λ : y₁ > x₁, ω ∈ B_I(y)}, with y_I(x) := +∞ if there is none; Poincaré recurrence (T1)
gives y_I(x) < ∞ for almost every ω ∈ B_I(x). State the crossing conclusion "for every x ∈ Λ with ω ∈ B_I(x)
and y_I(x) < ∞", and set X_I(x) := 0 when ω ∉ B_I(x) or y_I(x) = ∞. Where the proof (l.102–110) uses the
estimates, note that the countable intersection over x ∈ Λ of the events {ω ∉ B_I(x) or y_I(x) < ∞} is a
θ_{ℓe₁}-invariant Borel full event. No other change of the statement.

### Finding 5 — 12-a2-detour.tex l.24–30

After the definition of A_M^raw: for every rational c, {D_max^{+,k₀} > c} is the projection of the Borel set
{(ω,q): q ∈ Qbi_{0,I₀,P_*}(ω), c < Δ_∞^{+,k₀}(q;ω) < ∞}, hence universally measurable (T4); so D_max^{+,k₀} (with
values in [−∞, ∞], as defined) and A_M^raw are universally measurable. Keep E₁, E₂ for the selectors. Where the
modification event Ω_mod enters the single-edge couplings, say that in each coupling the output has law P, so
it lies in Ω_mod with conditional probability one for almost every exterior, and intersect over the countably
many edges. Check that the theorem's probability statements for the raw event are read under the completion of
P (the text already works with 𝓕-measurable events; say so in one clause if it does not).

### Finding 6 — 12-a2-detour.tex l.90

Replace "meets g₂[M,∞) at a vertex w_n …; since M ≥ 1 was arbitrary, w_n → ∞" by: for each n such that
G_{q_n}(z) meets g₂, let w_n be the last vertex of g₂ (in the order of g₂) lying on G_{q_n}(z); the intersection
is finite because the two rays have distinct ends (distinct slopes) and finite geodesics are unique, so w_n is
well defined. For every M ≥ 1 the Jordan argument shows that G_{q_n}(z) meets g₂[M,∞) for all large n, so
w_n ∈ g₂[M,∞) for all large n; hence w_n → ∞ along g₂.

### Finding 7 — 13-a2-palm.tex l.15

Replace "is universally measurable (𝓕-measurable) by Lusin's theorem (T4). Hence |F_ω| is 𝓕-measurable" by: the
section of F ∩ (Ω × c) at ω is a subset of the finite set Sbi^heavy(0;ω) ∩ int(J) for ω ∈ Ω₂ (Corollary 12.2)
and empty otherwise, hence compact, so its projection is Borel by Arsenin–Kunugui (T4); hence |F_ω| is Borel.
Keep the rest of the sentence ("and Monotone Convergence …").

### Finding 8 — 01-intro.tex §1.4 (l.99–101)

Keep "a much larger class of stationary laws" (R15). Replace "The class (A1) is not contained in A2." by an exact
comparison, in plain sentences:

- the classes overlap: i.i.d. weights uniform on [1,2] satisfy (A1) and A2 (bounded weights; (vi) with L = 8;
  (vii)(a) with t = 1 + η, δ = η/4; (vii)(b) with γ = 1/2 by a union bound over paths, for small η > 0);
- (A1) ⊄ A2: i.i.d. weights with P(ω_e > t) = t⁻¹ for t ≥ 1 satisfy (A1) (the minimum of four copies has tail
  t⁻⁴) but not A2(ii) (E ω_e = ∞);
- A2 ⊄ (A1): A2 contains dependent laws, for example: independent uniform marks V_x (vertices), U_e (edges) and
  fair coins c_e, and ω_e := 1 + U_e if c_e = 1, ω_e := 1 + U_e/2 + (V_x + V_y)/4 if c_e = 0 (e = {x,y}); adjacent
  edges are positively correlated, and A2 holds (the branch c_e = 1 is independent of the other weights and gives
  (v) and (vii)(a) with t = 1 + η, δ = η/4; given the vertex marks the weights are independent with densities at
  most 3/2, which gives (iv) and, by the union bound, (vii)(b)).

(Editor's check of the example: all weights in [1,2]; (i) by symmetry of V_x + V_y; (ii), (iii), (vi) as for
uniform weights; (iv): an edge in the symmetric difference of the edge sets has a nonzero coefficient and a
conditional density; (v): P(ω_e > s | rest) ≥ (2 − s)/2 > 0 for s < 2; (vii)(a): ≥ ½·(3η/4) = 3η/8 > η/4;
(vii)(b): P(ω_e ≤ 1 + η | V) ≤ 3η/2 and paths of length m ≥ n from ∂K_n number ≤ 8n·4·3^{m−1}, subsets ≤ 2^m, so
the sum ≤ C n Σ_{m≥n} (6·(3η/2)^{1/2})^m → 0 for 3η/2 < 1/36; covariance of ω_e, ω_f with a common vertex x is
Var(V_x)/64 > 0; ergodic as a factor of an i.i.d. field.)

### Finding 9 — abstract and §1.4

- Abstract: replace "and our final step adapts the preprint's label bound on horizontal lines, half-plane cut
  transfer, fork exclusion and widening perturbations" by "and the proof under (A1) follows the architecture of
  the preprint's proof: half-plane cut transfer, a horizontal label bound, fork exclusion and widening
  perturbations with shared samples". Keep "reproves unconditionally" (R15).
- §1 opening (l.7): "Part I adapts the final argument of the preprint" → "Part I follows the architecture of the
  preprint's proof~\cite[Sections~3--8]{OpenAI}".
- §1.4 (l.94–96): replace "Accordingly, the preprint proves the absence of bigeodesics conditionally on these
  statements." by "The preprint states the absence of bigeodesics under (A1); its proof takes these structure
  results as inputs, collected in~\cite[Theorem~2.3]{OpenAI}, and its Appendix~A replaces the boundary-expectation
  step of~\cite[Lemma~4.6]{AH} used in the proof of~\cite[Proposition~4.4]{AH}." Keep "our proof is
  unconditional". In the sentence on the incomplete proofs, name examples: "(for instance the proof
  of~\cite[Proposition~4.5]{AH} in~\cite[Section~4.6]{AH} and the limit exchange after~\cite[(18)]{AH} in the
  proof of~\cite[Lemma~6.7]{AH}; see~\cite[Appendix~A]{CG})", checking the [CG] Appendix A numbering in
  `release-pdf1/frozen-v4/src/appA-errata.tex`.

### Finding 10 — §1.3 (01-intro.tex l.85)

Replace the two sentences from "On a narrow chart of such slopes, telescoping …" to "… in both horizontal
directions (Section 12)." by: "On a narrow chart, horizontal telescoping and the lowering of single edges bound
the expected number of slopes of bigeodesics through a heavy edge when the local cone height is bounded; this
gives finite slope multiplicity at every vertex (Section 11). For each rooted rational bin of slopes and each
prescribed initial segment, a single-edge redraw shows that the supremum of the finite limiting detour costs is
not finite; this gives, for each such slope at a site with bounded cone height, sites carrying it infinitely far
in both horizontal directions (Section 12)." The writer checks each noun against Sections 11–12 and uses the
paper's names.

### Finding 11 — Appendix A table (appA-lean.tex l.60, l.88)

- l.60: "Results of~\cite{CG} and~\cite{Diff}, formalized there" → "Results of~\cite{CG} and~\cite{Diff};
  \cite[Appendix~B]{CG} and the Lean appendix of~\cite{Diff} list their formal counterparts and scope".
- l.88: "Results of~\cite{CG}, formalized there" → "Results of~\cite{CG}; \cite[Appendix~B]{CG} lists their
  formal counterparts and scope".
(Check that [CG]'s Lean appendix is Appendix B in PDF 1 frozen-v4 and that [Diff] has a Lean appendix in the
repository: `papers/LimitShapeDifferentiability/src/appA-lean.tex` — it is Appendix A there.)

### Finding 12 — exposition

- (a) 04 l.27: "on the entire open upper arc 𝒮⁺ := …" → "on the set 𝒮⁺ := {ρ ∈ 𝒮 : ∃ d ∈ S_ρ, d₂ > 0} ⊃ J of
  supporting functionals having a contact direction with positive second coordinate".
- (b) 05 l.28–32: in the proof of Proposition 5.2 state the Busemann jump test only for pairs satisfying the
  displayed separation condition, and add that the maps σ_{x,y,q} do not depend on m.
- (c) 06 l.60: "by condition~(i)" → "by clause~(i) of the definition of $E_J(\omega)$ in Section~\ref{a1:sec:opposite}".
- (d) 07 l.7: "independent triples (X_e,U_e,Z_e)_{e∈𝓔} with …" → "triples (X_e,U_e,Z_e)_{e∈𝓔}, independent across
  edges, each with independent components X_e ∼ ν, U_e ∼ Unif[0,1] and Z_e ∼ ν(·|[b₀,∞))"; same in Lemma 7.2
  if it repeats the construction.
- (e) 10 l.6: "a simple arc β ⊂ int(Q_R) from q⁺ to q⁻" → "a simple arc β from q⁺ to q⁻ whose interior lies in
  int(Q_R)"; "their post-K_R tails (which meet Q_R solely at their exit points …)" → "their tails after their last
  exit from Q_R (which meet Q_R solely at these exit points …)".

## R7 — the Lean repository (not a referee finding)

- appA-lean.tex l.3: replace "in a Lean development to be released with this paper" by PDF 1's released wording:
  "in the Lean development at \url{https://github.com/nitromannitol/FPP-Geodesics}, commit
  \texttt{55f60950334bf5d90f25191a41d087fb75328205}" (exact match of `papers/CoalescingGeodesics/src/appB-lean.tex`
  at 55f6095), and say once that file paths are relative to the repository root (no `lean/` prefix) if the
  appendix prints paths.
- §1 (01-intro.tex): §1.5 has no placeholder; PDF 1's §1 does not cite the repository; no change needed beyond
  matching wording if §1.5 says "to be released" (it does not).
- bib.tex: CG and Diff entries gain "\url{https://github.com/nitromannitol/FPP-Geodesics}, directory
  \texttt{papers/CoalescingGeodesics}" (resp. `papers/LimitShapeDifferentiability`); titles unchanged, no authors.
- Also (open note N1 of round 1): Appendix A (c) lists Corollary~\ref{a2:cor:two-sided} (covariance of
  (G_q,B_{G_q})_{q∈Q}, taken from (I6), not stated in Lean) among the statements proved in part.
- Axioms (L5): the appendix's sentence that both formal proofs use only the standard axioms is now confirmed at
  the release commit by its CI; the paper needs no change. LEAN-CORRESPONDENCE.md records the release commit, the
  path change and the CI run.

## Interactions

- Finding 1 uses (S1′) unchanged; no numbering moves. Finding 2 adds text but no numbered statement. Finding 3
  strengthens the statements of Propositions 5.5 and 6.4 (translation invariance, proved in the text); Appendix A
  rows stay "(part)", LEAN-CORRESPONDENCE notes updated. Findings 4–7 change no statement number. Findings 8–11
  and R7 touch only §1, the abstract, Appendix A and the bibliography.
- R15 (binding) governs findings 8 and 9: the phrases "unconditional(ly)" and "a much larger class of stationary
  laws" are kept; RULINGS R19 records the declined part of 8 for Scott.
