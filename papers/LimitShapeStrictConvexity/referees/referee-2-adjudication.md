# Adjudication of the second referee report on PDF 4 (frozen-v1)

- **Report:** `referee-2/REPORT.md` (copied from
  `team/t345/release-referees-2026-11-20/pdf4-referee-2/REPORT.md`, SHA-256 `0236d333…0eab`; byte-identical), with
  `final.md`, `notes.md`, `brief.md`. Referee: Codex gpt-6.2-sol, reasoning xhigh, run on Ahmed's side on
  2026-11-20, reading `frozen-v1` only. Verdict ACCEPT AFTER REPAIRS; FATAL 0, INCOMPLETE 4, MINOR 2, EXPOSITION 3.
- **Object:** `frozen-v1/` (21 files; `sha256sum -c SHA256SUMS` inside `frozen-v1/`: 21 OK). `paper/` was identical
  to `frozen-v1/` when this adjudication was written.
- **Adjudicator:** the editor of PDF 4 (Claude Opus 5.5), 2026-11-21, under `REPAIR-2-BRIEF.md`. Verdicts are ACCEPT,
  ACCEPT MODIFIED (diagnosis right, the change as stated below) and DECLINE (with the reason). The brief's
  "ACCEPT-MODIFIED" is written "ACCEPT MODIFIED" so that `adjudication_summary.py` reads it.

## Sources consulted

1. The frozen text, by file and line: `07-roads.tex` 1–160; `08-contraction.tex` (all); `09-gauges.tex` (all);
   `10-phases.tex` (all); `12-access.tex` 1–400 and 560–800; `13-links.tex` 330–445, 520–540, 630–660, 900–1170;
   `14-improvement.tex` (all); `04-metric.tex` 255–340; `00-abstract.tex`, `01-intro.tex` 1–64, `02-prelim.tex` 118,
   `A-lean.tex` 1–60.
2. The sealed Lean development, read in `lean/` at HEAD 7b56faeb (no build). Its files are byte-identical to the
   release commit 55f6095 of `nitromannitol/FPP-Geodesics` (fact L0 below), so every citation below is also a citation
   of the release.
3. The release repository through `gh api` (read only): the tree of commit
   `55f60950334bf5d90f25191a41d087fb75328205`, the compare view 55f6095…3266c65, the workflow runs, `build.yml` and
   `scripts/Axioms.lean` at 3266c65, and PDF 1's `papers/CoalescingGeodesics/src/{appB-lean,00-abstract,01-intro}.tex`.
4. Not consulted: the strict dependency graph's `used = 1` flags were not queried for the declarations named below.
   They are cited as evidence of how the formal proof handles a point, not as rows of the correspondence table.

## Lean facts the verdicts rely on

Paths relative to `lean/AhlbergHoffman/Strict/` (in the release: `AhlbergHoffman/Strict/`).

- **L0 (release identity).** At commit 55f6095 the release tree has 1099 files under `AhlbergHoffman/Strict/`, all
  with the same git blob SHA as `lean/AhlbergHoffman/Strict/` here; the 4 files of
  `AhlbergHoffmanAudit/StrictConvexity/` and all 1194 files of the import closure of the main theorem, the comparator
  and the uniqueness theorem (`work/corr/import-closure-files.txt`) are identical too. No `.lean` file changes between
  55f6095 and 3266c65, where the release CI "Build and verify" (build of `AhlbergHoffman` and `AhlbergHoffmanAudit`,
  frozen-statement check, `#print axioms` audit of every sealed root including
  `AhlbergHoffman.Strict.strictConvex_shapeNorm`, `scripts/Axioms.lean:99`) and "Comparators" report success
  (runs 44817630963 and 44819129115, as reported by the GitHub API; not re-run here).
- **L1 (pointwise kernel versions).** `R415/Integrator/ProductKernel.lean:190` defines
  `signedKernel Q A f x = ∫ f (merge A x y) dQ(y)`: keep the coordinates in `A` from `x`, integrate the others; the
  docstring says it is "a pointwise function, including nonintegrable sections, with the standard Bochner integral
  convention" (the Bochner integral of a non-integrable function is 0). `measurable_signedKernel` (:194) gives
  measurability for the retained coordinates, `signedKernel_dependsOn` (:203) exact dependence on the retained
  coordinates at every input ("unlike a.e. uniqueness, this can be evaluated at every deterministic phase template"),
  and `signedKernel_ae_condExp` (:254) that it is a version of the conditional expectation.
- **L2 (gauges built from L1, phases as parameters).** `R415/Recipes/Gauges.lean:396` (`gauge`) and
  `R415/Closure/Improvement/PhasedGauge.lean:99` (`phasedGauge`) define every gauge as the offset average of
  `K_Φ(V_l) + K_{Q_R(z) ∪ Φ}(V_l − V_ref) − K_Φ(V_l − V_ref)` with `K = signedKernel` and `Φ` the phase coordinates,
  which every kernel keeps: the anchor mean and the centering are taken at the fixed phases.
- **L3 (localized output layer).** `R415/Closure/Improvement/Localized.lean` (header 12–45): every cost read by the
  output rule reads its world's environment only on a deterministic box (`maskedEnvironment`, :69); every meeting is
  `localMeetPair` (:118), the canonical meeting of its window or, if the window has no common vertex, the occurrences
  at the window centres; `localPrimaryMinimum` (:259) and `localTransition` (:337) are the slot and transition
  quantities of Section 14 computed this way, so they are exactly local at every sample.
- **L4 (private primitives and phase keys).** `R415/World.lean:51–80`: one product space whose primitives are edges
  (actual, or of a world's exterior), road seeds indexed by a road copy (world key, mesh offset, road kind, origin
  modulo the road period) and a private index, and phases indexed by (world key, site) (`World.phases`, :146); a
  world key is a world kind with its translated start. `R415/Recipes/Primary/Worlds.lean:232`: the relative phase of
  wall `j` of world `w` is the phase coordinate of `w` at the site `j • A` (the wall's nominal origin), "stored at a
  site of that world … no phase is shared by all slots".
- **L5 (output locality through window inputs).** `R415/Closure/Output/WindowData.lean` (header 10–35;
  `WallInputsAgree` :70, `PrimaryInputsAgree` :80): the localized layer reads each wall only in a clock window
  `[−3,3]` about its origin, each road only on clock windows, each environment only on deterministic boxes; output
  agreement for any slot window `[s₀,s₁]` factors through these window inputs, up to occurrence renumbering.
- **L6 (order of choices; both directions in one world).** `R415/Integrator/Data.lean:16–23,36–111`: "structural
  constants, then D/s/epsilon, then the finite menu and geometry, then C/c0 and thresholds, then the input road pair.
  Both output directions use the SAME world." `Schedule.plan` (:91) depends on the face and the request (D, η, s, ε)
  only; `Schedule.threshold` (:92) takes in addition the input constants `C, c₀`; a `Run` (:97) admits an input pair
  with `c₀ ≤ β ≤ 2C n^{…}` (`upper`, :110). `Statements/ContractionProperty.lean:27–37`: one geometry `g = (v,w,s)`,
  one `D, q, N, ρ` for both roads; `roadInfimum` (`Statements/Roads/RoadInfimum.lean`) takes both roads with one
  private field.
- **L7 (one menu for both orientations).** `R415/Recipes/Integrator/Assembly.lean:36,47`: the link templates are
  indexed by `Fin links` and contain the primary link of each orientation `o : Fin 2`; the matched-cap moment input
  sums the negative link moments over all templates and the positive primary parts over both orientations.
- **L8 (metric-graph measurability).** `MI/MetricGraph/Measurable.lean:38–86`: for fixed points the metric-graph
  passage time is an infimum of walk costs that are continuous in the configuration, hence upper semicontinuous
  (`upperSemicontinuous_passageTime`); the positive deficit is lower semicontinuous
  (`lowerSemicontinuous_pairDeficit`); its supremum over the uncountable pair domain (`allPairsLowerDeficit`,
  `Interfaces/MI.lean:134`, a `⨆`) is lower semicontinuous and measurable (`measurable_allPairsLowerDeficit`).
- **L9 (formal road class).** `Statements/Roads/AdmissibleRoad.lean:31–64`: locality is required for every
  interval `[a,b]`, `a ≤ b` (including a single point), as measurability of the window record in the inputs of the
  radius-10 tube; tracking and covariance are required almost surely only.
- **L10 (access).** `R415/Recipes/Access/Collection/Corridors.lean` (header 12–30) assembles the corridor routes
  from a corridor grid, the test attachments of Lemma 12.2 (entry before the incoming window, exit after the outgoing
  window, attachment cost bounded by the two envelopes) and corridor estimates whose terms read no observed input;
  the access data are plan data fixed before the scale and the input roads (`Plan`, `Integrator/Data.lean:63–86`).

## Verdicts

| # | Verdict | Reason | Where to edit |
|---|---|---|---|
| 1 | ACCEPT | True: the gauges are conditional expectations realized "by integrating the coordinates outside the specified window" (09:231–233, 588) with no convention where that integral diverges, yet the output rule reads gauge values at every sample (flags F_i = 1{Z_i > M} through g_i, tests U_j^± through C_j^±), and Definition 7.1 asks locality and covariance at every sample. The Lean route settles it (L1–L3): every projection is the product integral with value 0 on nonintegrable sections, exactly local and covariant at every input, and a version of the conditional expectation; meetings and crossings have local fallbacks. Repair as the referee proposes, in that form. | 09 (proof of Lemma 9.2 at 231–239; Lemma 9.6 at 585–610); 10 (proof of Lemma 10.1 at 124–132); 14 (new paragraph in 14.2 or 14.6; 14.6 integrability) |
| 2 | ACCEPT | True: Section 10 gives no spatial key to a wall phase φ_j (10:24–34), 14:223–226 stores "its seed … at the corresponding primary slot" without the key or world copy, and 14:705–713 asserts R_out without the argument for an arbitrary queried interval (a point, a cut, a pause). The Lean route settles the indexing (L4) and the window argument (L5); the formal class requires locality on every interval (L9). Repair as proposed. | 10 (paragraph "Spatial private inputs and wall phases", 10–37; Lemma 10.1 proof, 150–169); 14 (14.2 at 211–250; "Input locality" at 705–713) |
| 3 | ACCEPT MODIFIED | True: the proof fixes tolerances, menu and directions for the A-output (14:757–762) and then says "the same construction in the other direction" (14:780), so the B-construction's requirements are not imposed before v, w are chosen. Follow the Lean's order (L6, L7): one D, s, ε, δ, K_δ, mesh, menu, v, w, q for both constructions; the menu from Proposition 13.6 applied to the templates of both constructions with both primary positive parts as additional variables. Modified: the referee's uniform patch length in Proposition 7.4 is not adopted; as in the Lean (C, c₀ enter only `Schedule.threshold`), the proof states that c₀ and the prefactor 2C_s enter only the thresholds for n, the tolerances, menus and caps being independent of them. Adopt the referee's C_0 ≥ 1 (drop the C_0 = 0 branch). | 14 (14.1 (G), (L) at 47–100; proof of Theorem 8.1 at 715–813); 13 (13.3 order of choices at 345–386: the class and choices cover the templates of both constructions) |
| 4 | ACCEPT | True: "enlarging the fixed local envelopes if necessary" (12:245–246) and "Shift a corridor or extend a short access by a fixed extra period whenever necessary" (12:665–668) leave the order of the access radii implicit, while K and the separated-candidate estimate (12:362–375) need the final charged support fixed before K. The Lean (L10) keeps the access data as plan data before the scale. Repair: state the order as the referee proposes and remove the "if necessary" adjustments. | 12 (Section 12.1 at 106–111; Lemma 12.2 and its proof at 234–286; Lemma 12.3 proof at 362–376; corridors at 616–680; collection proof at 734–748) |
| 5 | ACCEPT | True: 07:141 bounds the distance of the patch inputs from the whole nominal patch, while Definition 7.1 asks the bound for each interval I. The formal class asks locality for every interval (L9). One-sentence repair as proposed. | 07 (proof of Proposition 7.4, 141) |
| 6 | ACCEPT MODIFIED | True: Proposition 4.9 takes the expectation of a maximum over uncountably many pairs (04:299, 317–321; 4.10(2) at 332) without measurability. Follow the Lean's shorter argument (L8) instead of the edge-pair continuity argument: semicontinuity in the configuration. Write "supremum" for the maximum, as the Lean does. | 04 (statement and proof of Proposition 4.9, 294–322; Proposition 4.10(2), 332) |
| 7 | ACCEPT | True as exposition: Lemma 12.3 (12:312–337) states a finite-range field without "at fixed phases", and 13:530–535, 979–987 and 1137–1140 leave the template evaluation and the random-phase column independence implicit. With the kernels of item 1 (L1: exact dependence at every phase template) the matching template reproduces the original value at every sample. Wording repair as proposed. | 12 (Section 12.1 at 50–56; Lemma 12.3; 12.x templates at 587–614); 13 (525–535, 635–654, 969–1019, 1137–1144); 10 (172–182) |
| 8 | ACCEPT | True: 01:31 says rescaling "fails for laws with atoms" (it fails for some, e.g. 0.9 times 0.4δ_1+0.6δ_2, not for 1/4δ_0+3/4Exp(1)); 01:25 "Some condition … is necessary" should say what the examples show; 01:44 and 02:118 state "zero asymptotic defect" without a mode of convergence. Repair as proposed (convergence in mean at deterministic endpoints). | 01 (25, 31, 44); 02 (118) |
| 9 | ACCEPT MODIFIED | Partly true. (a) The kernel check concerns the formal statements, not the prose: add PDF 1's sentence "so the kernel check concerns the formal statements, not the text" and one sentence in §1.5 that the formal proof uses the larger almost-sure road class (Appendix A already says so). (b) The opening sentence of §1.5 is kept: it is the release-wide wording, still used by PDF 1 in the release repository (`papers/CoalescingGeodesics/src/01-intro.tex:177`) and by PDF 3 (ruling R15); the next sentences separate the three checks. (c) DECLINE the request to withhold "we prove": the abstract's last sentences qualify it, the repairs of this round are in the text, and the draft marker and the disclosure wording are Scott's (R14). (d) The reproducible identifier is the repository and commit (R7 below). | 00 (abstract, only if (a) needs it: no change); 01 (§1.5, 52–58); A (3, 9, 13) |
| R7 | ACCEPT (Scott's instruction) | Appendix A says "a Lean development to be released with this paper" (A:3). Cite the release as PDF 1's Appendix B does: `\url{https://github.com/nitromannitol/FPP-Geodesics}`, commit `\texttt{55f60950334bf5d90f25191a41d087fb75328205}`. §1 has no placeholder and PDF 1's §1 cites no URL, so §1.5 keeps "in the form described in Appendix A". Companion papers stay uncited (R10). | A (3) |

Counts: ACCEPT 6 (1, 2, 4, 5, 7, 8), ACCEPT MODIFIED 3 (3, 6, 9), DECLINE 0 whole findings (one declined sub-item,
9(c)); all four INCOMPLETE findings accepted.

## Exact edits

The writers apply these as specified; no new numbered environment (theorems, remarks, conventions and definitions
share one counter), no label change, no statement change other than those named here.

**Item 1 (product-integral versions; totality of the rule).**
- *Lemma 9.2, proof (09:231–239).* Replace "Conditional expectations may be realized by integrating the coordinates
  outside the specified window in the product space" by an explicit definition used throughout the paper: for an
  integrable F of the cell inputs and a cell set I, the version E[F | F_I] at ω is ∫ F(ω_I, ω'_{I^c}) P(dω') when
  ∫ |F(ω_I, ω'_{I^c})| P(dω') < ∞, and 0 otherwise. State: the test set is F_I-measurable and the version is
  F_I-measurable (Tonelli and Fubini); it is a version of the conditional expectation (Fubini); it depends only on
  the inputs in I at every ω; and, the product law being shift invariant, it commutes with the shifts at every ω
  (the convergence test is shift invariant). Hence g_{z,λ} is finite, local and covariant at every sample. Phases,
  when present, are kept as parameters (Section 10).
- *Lemma 9.6 (09:585–610).* g_x^in uses the same version of E[Q_{y,x} | F_x^in], so it too is defined and local at
  every sample.
- *Lemma 10.1, proof (10:124–132).* Say that the projections are these product-integral versions with the phases
  kept fixed, so their phase dependence is exactly the stated finite list at every sample.
- *Section 14 (new unnumbered paragraph, e.g. "Versions and totality of the rule" at the end of 14.2).* All gauges,
  charges and corrected costs read by the slot rule are the product-integral versions of Lemma 9.2, so they are
  finite, local and covariant at every sample. The cut intersections, crossings and transitions exist at every sample
  for every pair of input roads of Definition 7.1 once n is large, by the every-sample tracking and the strict
  geometric margins; to make the rule a total function anyway, a slot with no admissible crossing keeps its baseline
  piece, and a transition with no candidate has U = 0 (failed). The flags, tests and cluster rule then read only
  these values, every assembled piece has finitely many edge occurrences and lies in its tracking band, and the
  estimates of Sections 14.3–14.6, proved for conditional expectations, hold because the versions agree with them
  almost surely (integrability and the mean accounting of 14.6 on the original probability-one set). No exceptional
  event switches the whole output.

**Item 2 (private keys and the output radius).**
- *Section 10, first paragraph.* Each private primitive has a structural type, a spatial key and a copy label: a road
  copy is indexed by its origin modulo its longitudinal unit translation, a world by its translated start (a primary
  or spare world by its origin modulo the road period, a transition world by its signed type and launch site). The
  relative phase φ_j of wall j of a world with origin o is the private coordinate of that world at the physical
  location o + jA (o + jB for the A-walls of the B-construction). Distinct keys carry independent coordinates; a
  lattice shift translates spatial keys and origin keys together and preserves the product law, which is the action
  required by Definition 7.1. For a fixed world the translation by A shifts j and its relative phase keys
  (equation (14.2)); the row-law covariance of Lemma 10.1 uses addition in the finite phase group, separately.
- *14.2 (211–250).* Align "its seed is stored at the corresponding primary slot" with this key (location o + jA, one
  coordinate per world copy).
- *14.6 "Input locality" (705–713).* Replace the assertion by the argument: for a queried parameter interval I of
  the output (possibly a point, a cut or a pause), list the old slots whose closed nominal intervals meet I,
  including both slots at an integer endpoint level; an accepted cluster covers at most H_* slots, and the decision
  for a slot reads flags within 13B_* and tests within 10B_*; the assembly reads only this bounded set of slots and
  transitions with the fixed input supports of their records (R_g of (G), the link supports of (L), the tubes);
  all wall heights queried for one slot or its transitions lie within O(T_*+1) of its nominal position; every phase
  key read by a gauge is within a fixed number of columns (Lemma 10.1), including the reference anchors; edge
  midpoint keys add one edge length. So the output restricted to I is a function of inputs within one fixed radius
  R_out of {tA : t ∈ I}, independent of caps, offsets and the phase group; take R_out the maximum of this radius and
  its counterpart for the B-construction.

**Item 3 (common choices for both outputs).**
- *14.1 (G) and (L).* Add that the tolerances, caps and menus in (G) and (L) do not depend on c₀ or on the prefactor
  in the upper bound on β, which enter only the lower thresholds for n.
- *Proof of Theorem 8.1 (715–813).* Make the order explicit and common to both constructions: the structural constants
  (C_tr, R_out, C_1, R, B_*, …, C_0, C_V, C_X) are maxima over the two constructions; enlarge C_0 so C_0 ≥ 1 and drop
  the C_0 = 0 branch; choose D, then s and ε, then a rational row mesh containing the offsets and transition rows of
  both constructions, then δ, K_δ (with the link upper threshold from the negative-moment bound for the finite family
  of transition templates of both constructions), A_*, M_0, η_1; apply Proposition 13.6 once to the primary and
  transition templates of both constructions, with Z^{(A)+} and Z^{(B)+} as the additional variables; impose all
  tolerances of (L) for this finite family (the more stringent of the two endpoint-direction requirements); choose
  v, w once; then q (clearing every offset, the mesh and the progression of Proposition 7.4 for these v, w, s); then
  C_s of Proposition 7.4 for these v, w, s and n_1 above every threshold, including those of (G) and (L) for the input
  class c_0 ≤ β ≤ 2C_s n^{α_0}. For each input pair and each n take a deterministic good cap of the common menu (it
  may depend on the pair and on n), run both constructions on that pair, and conclude with near-minimizers.
- *13.3 (345–386).* Say that the class 𝔯 ∈ ℜ_n and the choices listed there are made for the finite family of link
  templates of both output constructions.

**Item 4 (order of the access radii).** In 12.1/12.2/12.3 and the corridor paragraphs, fix in this order: the
cut-window gauges and road support padding; b_obs, the h-padding of the observation stencil (𝒟 lies between
h(c_−) − b_obs and h(c_+) + b_obs; b_obs comes from b_0 and the fixed-width stencil additions and does not depend on
K); the entry and exit transverse lines with a margin beyond b_obs larger than the h-variation across the full
ordinary road and switch support radius (they lie within a bounded nominal distance of the endpoint windows,
uniformly in K); U_c defined to dominate all such short attachments and exterior label switches, with its final
support used in W_c and Lemma 12.3; the annulus and horizontal spacings larger than twice that final support radius
plus the cell rounding; then K; then S after K, large enough that the observations, the exterior attachments and
their supports lie in the inner S/10 squares. Describe the approach from the southwest portal (left or bottom
boundary, then a forward transverse segment ending on the chosen exterior line, whose support misses its own
observation by the h-margin and the others by the separation of squares) and the departure to the northeast portal
symmetrically; every charged envelope meets only its own observation, which gives the two conditioning identities
used in the collection proof, also for a chain chosen using observations at unused sites. Delete "enlarging the
fixed local envelopes if necessary" and "Shift a corridor or extend a short access … whenever necessary".

**Item 5.** Proposition 7.4, proof (07:141): if I meets [kδ,(k+1)δ], pick t ∈ I in that patch interval; every input
edge of patch k is within ‖·‖_*-distance r/4 + K_lat δ|d|_1 (plus one scaled edge length) < r < 10 of td; use both
patches at a boundary; finitely many patches meet a bounded interval. So the restriction to I depends on inputs within
distance 10 of {td : t ∈ I}.

**Item 6.** Proposition 4.9 and 4.10(2): write sup for the maximum over metric-graph pairs and add the measurability
step of L8: for fixed metric-graph points T(x,y) is an infimum of countably many costs of finite routes, each a
continuous function of finitely many weights, hence upper semicontinuous on [0,∞)^E with the product topology; the
deficit (μ(y−x) − T(x,y))_+ is lower semicontinuous, so is its supremum over any family of pairs, and lower
semicontinuous functions are Borel; since E is countable the Borel σ-field of [0,∞)^E is the product σ-field. Hence
the supremum and the event in (4.x) are measurable; the same holds for the metric-graph event of Lemma 13.3, which
cites Proposition 4.9.

**Item 7.** Lemma 12.3: "at fixed phases" in the finite-range claim and the product estimate; name the original
selected-cut field E_z(η,Φ) and note that its tail bound follows by integrating the uniform conditional bound over
the phases, which suffices for the union bound defining Ω_{n,𝔯}. For the template fields (12.x, 13.4, 13.5): E_z^t,
Y_z^t and Φ_z^{J,t} are the product-kernel evaluations at exactly that deterministic phase assignment; the matching
template reproduces the original local value at every sample (item 1); then the finite-sum overcount and the
threshold comparison at T/r_0. In Proposition 13.6's proof, say that the row estimate keeps the original
random-phase law and that whole-column independence holds by Lemma 10.1.

**Item 8.** 01:31: "Rescaling weights need not preserve absolute continuity when ν has atoms: for instance 0.9 times
a weight with law 0.4δ_1+0.6δ_2 has a law singular to ν." 01:25: say that the examples show that strict convexity
fails for some laws (so no statement without a hypothesis on the atom at a_0 is possible). 01:44 and 02:118: for a
deterministic lattice vector z ≠ 0 in 𝒞, the defect of the geodesic from 0 to kz divided by k tends to 0 in mean (it
is nonnegative with expectation g(kz)/k − h(z) → 0), and the same holds for nearest lattice approximations of kv,
v ∈ 𝒞, by Lemma 4.7, linearity of h on 𝒞 and Lipschitz continuity of μ.

**Item 9.** §1.5 Lean bullet: after the kernel sentence add "The formal proofs were also written by AI agents. The
formal proof follows the route of this paper, but its intermediate statements are its own, and it uses a larger
class of roads than Definition 7.1 (tracking and covariance almost surely); so the kernel check concerns the formal
statements, not the text." (merge with the present sentence, no repetition). Appendix A paragraph 1: add "so the
kernel check concerns the formal statements, not the text" after the sentence on AI-written formal proofs.

**R7.** A:3: "… in the Lean development at \url{https://github.com/nitromannitol/FPP-Geodesics}, commit
\texttt{55f60950334bf5d90f25191a41d087fb75328205}, for every law …" in place of "in a Lean development to be released
with this paper".

## Interactions and writer split

- Items 1, 2 and 3 meet in Section 14; items 1, 2 and 7 meet in Section 10. One writer per file: r2-gauges
  (09, 10: items 1, 2, 7), r2-output (14: items 1, 2, 3), r2-access (12, 13: items 3, 4, 7, 6's pointer if needed),
  r2-front (00, 01, 02, 04, 07, A: items 5, 6, 8, 9, R7). The names fixed above ("product-integral version",
  "spatial key", "copy label", R_out over both constructions, C_0 ≥ 1) are shared.
- Numbering must not move; if it does, Appendix A, `LEAN-CORRESPONDENCE.md` and `work/corr/statements.tsv` follow.
- Statement changes: Proposition 4.9 and 4.10(2) (max → sup), Lemma 12.3 ("at fixed phases"). Their correspondence
  rows stay PARTIAL; the Lean's forms are a supremum (L8) and fixed phase templates (Appendix A, paragraph 4).
