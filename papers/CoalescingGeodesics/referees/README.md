# Referee reports: Coalescing geodesics

The referees were AI models in Codex (GPT-6.1 Sol, reasoning effort xhigh), each reading a fixed
version of the paper in a fresh context. The reports call the versions they read `frozen-v1` to
`frozen-v3`, and they mention working files of the referees that are not included here.

1. [Referee 1](referee-1.md) read the first version (`frozen-v1`): **accept after repairs**
   (fatal 0, incomplete 1, minor 1, exposition 0). Both findings are in Appendix A.1; they were
   repaired as the referee proposed.
2. [Recheck](referee-1-recheck.md) by a fresh referee, on the repaired second version
   (`frozen-v2`): **pass** (both findings repaired, no new finding).
3. [Referee 2](referee-2.md) read the third version (`frozen-v3`), in which the proof of Lemma
   17.2(i) was replaced by a rendering of the Lean proof, with the scope of that proof and its
   uses: **accept** (one optional minor finding).

The included version is the fourth. It differs from the third in `src/p2-16-fusion.tex`, where the
statement of Lemma 17.2(i) names all pairs of roots, as referee 2 proposed, and in Appendix B, which
gives the URL and commit of this repository's Lean release; neither change was re-refereed.

After the refereeing, on 27 November 2026, the abstract and the introduction were rewritten, two
citations (Damron and Hanson, Licea and Newman) were added to the introduction, and Appendices A
and B were edited: the opening of Appendix A now says that the five theorems of Ahlberg and
Hoffman are proved in this paper, and both appendices now say that the Lean proof of Theorem
1.2(v) uses the repaired flows of Ahlberg and Hoffman, which the written proof does not. These
changes were not refereed.

These reports refer to commit `55f6095` of an earlier history of this repository. That history
was later replaced by a single commit, tagged `v1.0`, which the papers now cite. Its Lean code is
the same as at `55f6095`, except for comments and for 50 modules that no other module used.

The reports and adjudications are included as written. They refer to the instructions given to the
referees (the "brief"), to the AI agents that coordinated the work, and to rulings of the authors
(numbered R…), which are not included.
