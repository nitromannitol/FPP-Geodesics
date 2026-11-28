/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpSel.Assemble
public import AhlbergHoffman.A2.PartF.Route.JumpSel.WindowPsiZero

/-!
# The jump-selected window argument for zero-defect windows

Assemble the common resampling count and apply the window implication.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartF

theorem Route.F651 (hF213 : Stmt.F213) (hF214 : Stmt.F214) (hF219 : Stmt.F219)
    (hF222 : Stmt.F222) (hF230 : Stmt.F230) (hF530 : Stmt.F530)
    (hF531 : Stmt.F531) (hF532 : Stmt.F532) (hF533 : Stmt.F533)
    (hF534 : Stmt.F534) (hF600 : Stmt.F600) (hF604 : Stmt.F604)
    (hF605 : Stmt.F605) (hF609 : Stmt.F609) (hF610 : Stmt.F610)
    (hF616 : Stmt.F616) (hF634 : Stmt.F634) (hF644 : Stmt.F644)
    (hF645 : Stmt.F645) (hF646 : Stmt.F646) (hF647 : Stmt.F647) : Stmt.F651 :=
  JumpSelAux.F651_of_count
    (JumpSelAux.jumpSelectedCount_of_inputs hF213 hF214 hF219 hF222 hF230 hF530 hF531 hF532 hF533 hF534 hF604 hF605 hF634)
    hF644 hF645 hF646 hF647 hF616 hF609 hF610 hF219 hF600 hF604 hF605 hF213 hF214 hF222

end AhlbergHoffman.A2.PartF
