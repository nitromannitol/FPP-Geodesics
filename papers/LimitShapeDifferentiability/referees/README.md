# Referee reports: Differentiability of the limit shape

The referees were AI models in Codex (GPT-6.1 Sol, reasoning effort xhigh), each reading a fixed
version of the paper in a fresh context. The reports call the versions they read `frozen-v1` and
`frozen-v2`, and they mention working files of the referees that are not included here.

1. [Referee 1](referee-1.md) read the first version (`frozen-v1`): **accept** (no findings).
2. The included version is the second (`frozen-v2`). It differs from the first only in the URL and
   commit of this repository's Lean release, in the Lean appendix and the bibliography.
3. [Recheck](recheck-frozen-v2.md) by a fresh referee of these changes: **all resolved, no new
   error**.

After the refereeing, on 27 November 2026, the abstract and the introduction were rewritten, and
Section 3's subsection "Strategy of the proof of Theorem 3.3" was removed, since the
introduction now gives the strategy. These changes were not refereed.

These reports refer to commit `55f6095` of an earlier history of this repository. That history
was later replaced by a single commit, tagged `v1.0`, which the papers now cite. Its Lean code is
the same as at `55f6095`, except for comments and for 50 modules that no other module used.

The reports and adjudications are included as written. They refer to the instructions given to the
referees (the "brief"), to the AI agents that coordinated the work, and to rulings of the authors
(numbered R…), which are not included.
