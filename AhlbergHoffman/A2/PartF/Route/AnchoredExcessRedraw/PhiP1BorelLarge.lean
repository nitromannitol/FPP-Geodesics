/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpSel.Assemble
public import AhlbergHoffman.A2.PartF.Route.JumpSel.WindowPhi

/-!
# The jump-selected window argument for large windows

Assemble the common resampling count and apply the window implication.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartF

theorem Route.F638 (hF213 : Stmt.F213) (hF214 : Stmt.F214) (hF219 : Stmt.F219)
    (hF222 : Stmt.F222) (hF230 : Stmt.F230) (hF530 : Stmt.F530)
    (hF531 : Stmt.F531) (hF532 : Stmt.F532) (hF533 : Stmt.F533)
    (hF534 : Stmt.F534) (hF604 : Stmt.F604) (hF605 : Stmt.F605)
    (hF609 : Stmt.F609) (hF610 : Stmt.F610) (hF616 : Stmt.F616)
    (hF634 : Stmt.F634) (hF636 : Stmt.F636) (hF637 : Stmt.F637) : Stmt.F638 :=
  JumpSelAux.F638_of_count
    (JumpSelAux.jumpSelectedCount_of_inputs hF213 hF214 hF219 hF222 hF230 hF530 hF531 hF532 hF533 hF534 hF604 hF605 hF634)
    hF636 hF637 hF616 hF609 hF610 hF219 hF604 hF605 hF213 hF214 hF222

end AhlbergHoffman.A2.PartF
