/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Ergodic.MaximalLemma
public import AhlbergHoffman.Infra.Ergodic.Birkhoff
public import AhlbergHoffman.Infra.Ergodic.Invariant
public import AhlbergHoffman.Infra.Ergodic.KingmanCovering
public import AhlbergHoffman.Infra.Ergodic.KingmanUpper
public import AhlbergHoffman.Infra.Ergodic.KingmanNonpos
public import AhlbergHoffman.Infra.Ergodic.Kingman
public import AhlbergHoffman.Infra.Ergodic.TwoSided
public import AhlbergHoffman.Infra.Ergodic.Square
public import AhlbergHoffman.Infra.Ergodic.IIDPermutation
public import AhlbergHoffman.Infra.Ergodic.IIDPermutationEquiv

/-!
# Ergodic theorems

* Garsia's maximal ergodic lemma (`Ergodic/MaximalLemma`) and Birkhoff's pointwise and `L¹`
  ergodic theorems (`Ergodic/Birkhoff`);
* Kingman's subadditive ergodic theorem, by Steele's proof (`Ergodic/Kingman`, with the
  supporting files `Ergodic/Invariant`, `Ergodic/KingmanCovering`, `Ergodic/KingmanUpper` and
  `Ergodic/KingmanNonpos`);
* further ingredients: two-sided Birkhoff averages of a measurable equivalence
  (`Ergodic/TwoSided`), the square ergodic theorem for two measurable equivalences
  (`Ergodic/Square`), and the ergodicity of coordinate permutations of independent identically
  distributed fields (`Ergodic/IIDPermutation`).
-/
