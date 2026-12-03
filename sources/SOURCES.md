# Pinned sources

The statements fixed in advance (the hash files `frozen-anchors*.json` at the root) each formalize
given lines of one source. This index lists those sources, the labels by which the docstrings of the
Lean statement files cite them, and their SHA-256 hashes. Line numbers in the docstrings and in the
`source.range` fields of the hash files refer to these exact files.

| Label in the docstrings | File | SHA-256 | Content | Hash file |
|---|---|---|---|---|
| AH-tex | not included: `coalesing_geodesics_2019-07-16.tex`, the TeX source of Ahlberg and Hoffman, arXiv:1609.02447v2 (cited as `paper/source/coalesing_geodesics_2019-07-16.tex`) | `81ffb8f9ee01f4972acc7e7d3f7284eee049d177b00782693cf157136b0f5dd1` | the paper whose theorems are formalized under A1 | `frozen-anchors.json` |
| R418 | [R418-proof.tex](R418-proof.tex) | `551982cd643e5966e3adcb637019eba3eb4ba07c8f935bb1ab3a22f8335787bc` | the proof of the five theorems under A1 from the differentiability of the limit shape | `frozen-anchors.json` |
| R413 | [R413-proof.md](R413-proof.md) | `f49f9764f8bca36cbac37c1289e2e77499d5e58a7f9536a96fb0c485a60e8f67` | the proof of differentiability of the limit shape under A1 | `frozen-anchors.json` |
| | [independent-weights/paper.tex](independent-weights/paper.tex) | `a5dc4b82c3373a1fc07d68aae8255ca4844b917bc78d59e72c9c18c4447b5036` | an earlier version of Part I of the paper, which the three statements for laws with an atom formalize | `frozen-anchors.json` |
| proof.md, report.md | [strict/proof.md](strict/proof.md), [strict/report.md](strict/report.md) | see below | strict convexity of the limit shape | `frozen-anchors-strict.json` |
| R415 | [strict/R415/roads-and-gauges.tex](strict/R415/roads-and-gauges.tex), [strict/R415/improvement.tex](strict/R415/improvement.tex) | see below | the roads, gauges and improvement step of the strict-convexity proof | `frozen-anchors-strict.json` |
| BIGEO-final | [bigeo/proof.tex](bigeo/proof.tex) | see below | no bigeodesics under A1 | `frozen-anchors-bigeo.json` |
| A2-final, A2-tex | [a2/combined.tex](a2/combined.tex) | see below | midpoint decay and the structure of $D$ under A2 | `frozen-anchors-a2.json` |
| A2E-final | [a2e/proof.tex](a2e/proof.tex) | see below | the realized slopes and the ray count under A2 | `frozen-anchors-a2.json` |
| A2T-final | [a2t/proof.tex](a2t/proof.tex) | see below | Theorem 2.5 under A2 | `frozen-anchors-a2.json` |
| A2B-final | [a2b/proof.tex](a2b/proof.tex) | see below | no bigeodesics under A2 | `frozen-anchors-a2.json` |

SHA-256 of the files in this directory:

```
f49f9764f8bca36cbac37c1289e2e77499d5e58a7f9536a96fb0c485a60e8f67  R413-proof.md
551982cd643e5966e3adcb637019eba3eb4ba07c8f935bb1ab3a22f8335787bc  R418-proof.tex
6bbfe35b63db5d2e0ae6a630dc792e7cf46cf1095ab131c863a16921ff8152c4  a2/combined.tex
d5b96d34eb5a4410bfa9915bd21d7952962b7761fd62bf9687d95b1c3015f3b7  a2b/proof.tex
2e0d3d454372474ead7c67b8d4f2fbc2a49b27079b57ebb24798a0d4d49f2b7a  a2e/proof.tex
35208fece70c6de15e4fd163a0a6ce7040521f3eb4a828d9ba0dcb14f74249fb  a2t/proof.tex
f32030f71a3bb844deb1e69274ecb545f42adfdfa2241c0361a0f48648c77308  bigeo/proof.tex
a5dc4b82c3373a1fc07d68aae8255ca4844b917bc78d59e72c9c18c4447b5036  independent-weights/paper.tex
a26cb6533cede35004089e0ed5017b31ae42e13ca6b0e36a95295b78268dc04f  strict/R415/improvement.tex
bd01a0e3b9625d1e32a0f02dd703f1bc22fabbd944df0c396299b9a14ffb2632  strict/R415/roads-and-gauges.tex
970f2e27b49be011762e5e156e141039711dccefa47dfd60af4abe2b636b0c29  strict/proof.md
efd66509c1f3be5b8858bcfd09f99ac3e361c8dbf40eb1629e8f9330d37cb31a  strict/report.md
```

To check them, save the lines above to a file and run `sha256sum -c` on it in this directory.
