# Referee reports: Absence of bigeodesics

The referees were AI models in Codex at reasoning effort xhigh (GPT-6.1 Sol for referee 1 and the
recheck, GPT-6.2 Sol for referee 2), each reading a fixed version of the paper in a fresh context.
The reports call the versions they read `frozen-v1` and `frozen-v2`, and they mention working files
of the referees that are not included here.

1. [Referee 1](referee-1.md) read the first version (`frozen-v1`): **accept** (no findings), given
   the results it cites from the two companion papers.
2. [Referee 2](referee-2.md), a second independent referee on the same version who did not see the
   first report: **accept after repairs** (fatal 0, incomplete 3, minor 8, exposition 1).
3. The included version is the second (`frozen-v2`). All twelve findings were repaired, six of them
   in a modified form; AI agents wrote and audited the repairs ([adjudication](referee-2-adjudication.md)).
   This version also gives the URL and commit of this repository's Lean release in the Lean
   appendix.
4. [Recheck](recheck-frozen-v2.md) by a fresh referee of the repaired points: **all resolved, no new
   error**.

After the refereeing, on 27 November 2026, the abstract and the introduction were rewritten, and
paragraph (d) was added to the Lean appendix: it says which declarations of the table the formal
proofs of the two main theorems use. These changes were not refereed.

These reports refer to commit `55f6095` of an earlier history of this repository. That history
was later replaced by a single commit, tagged `v1.0`, which the papers now cite. Its Lean code is
the same as at `55f6095`, except for comments and for 50 modules that no other module used.

The reports and adjudications are included as written. They refer to the instructions given to the
referees (the "brief"), to the AI agents that coordinated the work, and to rulings of the authors
(numbered R…), which are not included.
