VERDICT: ACCEPT

I accept the complete Theorems 1.1 and 1.2, including their product-Borel measurability conclusions, **given the statements explicitly cited from the supplied [CG] and [Diff] companions**, as the brief permits. I found no mathematical or citation defect requiring repair in the frozen paper. This is an independent AI referee report, not a human referee report or a new kernel verification.

## Version and scope

The object checked is `../frozen-v1/paper.pdf`, the draft dated 20 November 2026, together with `paper.tex` and all 18 files in `src/`. All **20** entries in `../frozen-v1/SHA256SUMS` passed before inspection and again at closeout. In particular:

| Object | SHA-256 |
| --- | --- |
| `paper.pdf` | `d489bc059f5798a6c534ec171596c312d9a18e1cde87af6f37a4ca8c5b03bfff` |
| `paper.tex` | `59fe289abd8235a1cb9ea74af5f268dabded6d417974c8239db32f561c4308b4` |

The sources actually inspected are pinned in `input-hashes.json`. The companion [CG] is `release-pdf1/frozen-v4`, not a later working version. [Diff] is the PDF named in the brief; [OpenAI] is the supplied local TeX; [AH] is the supplied v2 PDF. I did not write the paper, consult the prohibited author plans or revision reports, edit the manuscripts, use the internet, or delegate work.

## Numbered findings

**None.** Counts: **FATAL 0; INCOMPLETE 0; MINOR 0; EXPOSITION 0.** No repair or counterexample is asserted. The limits of this review are recorded below and are not findings that a theorem is false or incomplete.

## Results checked and certified

All 45 numbered theorem, lemma, proposition and corollary environments were inspected. `statements.md` lists each number, printed page, frozen source file and starting line; `statements.json` is the corresponding mechanical inventory. The following are proved within the review's stated input scope.

1. **Borel measurability without hypotheses.** Lemmas 2.1 and 2.2, pp. 11–12, `src/02-common.tex:74` and `:110`, prove the assertion for the uncompleted product sigma-algebra. The finite-word test compares a finite path with every finite competitor; it does not presume continuity of a selected geodesic or project an arbitrary Borel relation. Prefix closure, finite branching and countable root union give exactly the claimed event, including configurations with zero weights.

2. **Theorem 1.1 under A1 exactly.** The chain in Sections 3–8 closes. Lemmas 3.2–3.5 supply the finite-change, shape, usable-edge and Borel interfaces without an individual-edge mean. The charts and confinement in Section 4 hold for all relevant rays on the stated event. Section 5 treats exceptional *random* labels by a countable Borel covering and independent half-plane transfer; it does not substitute a random label into a fixed-label probability-one assertion. Section 6's tree count and edge–label estimate exclude forks and establish the common Busemann pair. In Section 7 the selected path is measurable in its own output environment, so the posterior Bernoulli calculation is applicable. Shared samples preserve both paths in the union environment, and reverting one strictly raised edge gives the strict contradiction used for distinct labels. In Section 8 the constants defining the grid spacing and base cone cutoff are chosen before the gain (M); only the finite perturbation radius and the subsequent thinning distance depend on (M). Partition refinement is taken for fixed (M), and the final estimate is (p/8\le lW_J/M) with (l) fixed. No strict convexity or stronger moment hypothesis is introduced.

3. **Theorem 1.2 under the displayed A2 exactly.** Sections 9–14, including `src/15-a2-var.tex` as part of Section 14, close the proof with full-group ergodicity only. In particular:

   - Theorem 10.1's contour system has finite crossing measure and an integrable recurrence cocycle. Its signed flux selects positive velocity, and the recurrent bounded-defect intersections contradict finite ancestry for the specified deterministic canonical families. Countability of the corners then makes the exceptional slope set deterministic and countable. Corollary 10.2 excludes those slopes from every bigeodesic on one event and obtains opposite smooth slopes.
   - Lemma 11.1 and Proposition 11.2 provide the cone crossings, nonnegative horizontal increments, telescoping estimate and finite vertex multiplicity. The single-edge coupling uses A2(vii)(a), not independence. Birkhoff averages retain their conditional invariant sigma-fields.
   - Theorem 12.1 handles the supremum over **finite** detour costs, with the empty supremum equal to (-\infty). A successful lowering increases a finite witness cost, while a fixed output selector charges the lowered edge. Corollary 12.2 uses shrinking bins and finite multiplicity before constructing the Palm system. Proposition 12.3 supplies the deterministic bound needed for the extremal case.
   - The finite Palm measure, its invertible point shift, Theorem 13.1 and the jump-flux estimate are justified. No finite mean return spacing on the horizontal lattice is assumed. Lemma 13.2 uses conditional Birkhoff limits and an integrable truncated observable to obtain its expectation inequality.
   - In Section 14, the selected jump is recoverable from a bounded list of output candidates after lowering: the jump-sum bound fixes the list size independently of the spatial scale. The proof separately treats positive, small-positive and zero limiting defect. Cylinder supremum divergence gives the stated single-exception conclusions; global coalescence follows from the separate non-coalescence estimate and resampling argument.
   - Lemma 14.4 treats closure parameters and affine gaps separately. Tight graphs are recovered at parameters in (K_\rho); the contour uses the two endpoints (t^-,t^+) of a gap, so recovery of an arbitrary convex combination is not assumed. The change of parameter has the compensating (dt\,ds) Jacobians. The divergence dichotomy follows from the preceding cylinder and single-exception statements.
   - The final contour proof has an integrable finite measure, zero **conditional** drift for Atkinson recurrence, and a justified covariant bigeodesic obtained from recurrent backward hits. Record returns advance along this bigeodesic. Kac's bound supplies the required finite ratio of contour return time to induced time; Birkhoff then forces the nonnegative reference defects to vanish. Global coalescence of the reference field and finite-geodesic uniqueness identify its forward end, contradicting the strict cyclic order. This yields the full absence event, not merely exclusion at each fixed slope or direction.

These conclusions are complete within the permitted companion-input scope. They are not conditional on R199, R200, the original AH Lemma 6.7, an unrestricted AH Proposition 7.2, directional ergodicity, or an unproved regularity assumption under A2. Historical registry verdicts were not used as mathematical premises.

## Companion citations and previous work

The 123 citation occurrences are inventoried in `citations.json`. The substantive companion locators match the printed numbering and statements of the copies supplied:

| Use in this paper | Supplied statement checked | Match |
| --- | --- | --- |
| A1 metric, Busemann and geometric inputs | [CG] Lemmas 3.1, 3.3, 4.2, 4.3; Theorems 1.1(iv), 6.3 | Yes; in particular 6.3 includes all-root fixed-functional uniqueness, direction-sector identification and finite ancestry. |
| A1 shape regularity | [Diff] Theorem A, p. 2 | Yes; the minimum-of-four moment and zero mass at the essential infimum meet its hypotheses. Flat faces remain permitted. |
| A2 metric, order and compactness, I1–I5 | [CG] Lemmas 9.1, 9.5–9.7, 17.1 | Yes; the Borel convention and cut-avoiding qualifications are retained. |
| A2 canonical families and all-ray slope identification, I6–I7 | [CG] Theorems 1.2(iv),(v), 1.3(i)–(v), 11.1(i), 13.1; Lemma 9.4 | Yes; the uniform estimate over rays and roots is actually stated in [CG], rather than inferred from pointwise linearity. |
| A2 resampling, defect, packing and recurrence, I8–I11 | [CG] Lemmas 12.1, 17.2(ii), 15.3, 18.4 | Yes; output-only charging, fixed-parameter events, expectation bounds and zero-conditional-drift hypotheses are used in the required forms. |

For the abstract and Section 1, I also checked the following against the named local sources:

- **[OpenAI]'s hypotheses and inputs:** its Theorem 1.1 has exactly the A1 atomless i.i.d. minimum-of-four moment hypothesis. Section 2.2 explicitly imports AH's all-ray linearity, deterministic realized set and fixed-functional coalescence/backward-finiteness statements. Its Appendix A replaces the boundary-expectation use, without replacing the dense-ray classification input. The present paper describes that dependency accurately.
- **The description “printed proofs are incomplete”:** the AH v2 proof of Lemma 6.7 makes the claimed uniform two-index estimate from iterated convergence; the diagonal array discussed in [CG] Appendix A refutes that inference. I checked the quoted passage in AH and the dependence of its later classification statements. The present paper distinguishes incompleteness of the printed argument from falsity of its main statements and records that the error checks were by AI agents. Its wording is factual and courteous.
- **Credit for Part I:** the supplied [OpenAI] Sections 3–8 contain the chart reduction, horizontal budget, half-plane transfer, fork argument, posterior perturbations and union-metric comparison. The sentence crediting the design and final contradiction to that preprint is accurate.
- **A1 versus A2:** the A2 clauses agree with the displayed AH assumption. A1 does not imply A2(ii); for example an atomless tail proportional to (t^{-1}) has a square-integrable fourfold minimum and infinite edge mean. The text expressly avoids claiming containment. A2 imposes no independence and is not treated as a consequence of A1. The statement about AH's fixed differentiability-direction exclusion matches its Theorem 2.2; it is not described as simultaneous exclusion of all random directions.
- **[CG] and [Diff]:** the claimed roles of the two companions agree with their stated conclusions. Part II does not use [Diff]. No AH lemma or theorem enters either proof as an input.

No inaccurate sentence requiring replacement was established in these comparisons.

## Disclosure, exposition and verification limits

Section 1.5 and Appendix A distinguish the English argument, formal statements, kernel checks, and AI statement comparisons. They disclose completed-measurability and partial auxiliary correspondences and the different contour implementation. At the level of what the appendix **describes**, these passages do not claim that the prose proofs or every auxiliary Borel assertion were machine-checked. The injectivity qualification matches the word “simple” in the main statements; restricting the formal no-tie hypothesis to simple paths goes in the stated implication direction.

I did **not** inspect or rebuild the Lean development, validate its actual declaration types or axiom reports, or independently certify every row of the Lean correspondence table. Thus this report does not verify the historical execution claims about that development. I checked companion statements at their uses, not the complete proofs of the two companions. I did not re-referee the entire [OpenAI] preprint or every AH argument, check the public 6 October release timestamp independently of the local sources, or independently check the original Kesten/Newman/Licea–Newman historical references or textbook theorem-number locators. These limitations do not remove a premise used by the prose proofs: the cited standard facts were checked in the mathematical forms stated in Section 2.

A fresh `latexmk -pdf -interaction=nonstopmode -halt-on-error -no-shell-escape paper.tex` build of a copy inside this folder succeeded. Its 83-page PDF has byte-identical layout text to the frozen PDF. There are no undefined or multiply defined references. The log has one small overfull display (5.141 pt, Section 12's heavy-slope definition) and one underfull section-heading line; these do not obscure text or alter the statements. Rendered-page inspection was sampled, not an exhaustive typography audit.

The target files were not changed. `notes.md` records the separate adversarial checks and the explicit deviation from the skill's extra-agent QC procedure required by the brief's prohibition on subagents. No new result id or shared registry edit is made by this referee; registration belongs to the assigned maintainer.

**Closeout:** all 45 numbered statements classified; all substantive companion inputs matched; no unresolved mathematical finding; no repair applied; main certification limited precisely to the companion-input scope above.
