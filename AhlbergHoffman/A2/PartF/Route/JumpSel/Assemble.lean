/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpSel.Count
public import AhlbergHoffman.A2.PartF.Route.JumpSel.Lowered
public import AhlbergHoffman.A2.PartF.Route.JumpSel.Isolation
public import AhlbergHoffman.A2.PartF.Route.JumpSel.BorelOutput

/-!
# Assemble the jump-selected count from the stated inputs

The count uses the lowered bound, jump isolation, and the two Borel facts.
It does not require slope preservation under lowering.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartF
namespace JumpSelAux

/-- Assemble the common count from the exact inputs of its four auxiliary facts. -/
theorem jumpSelectedCount_of_inputs (hF213 : Stmt.F213) (hF214 : Stmt.F214) (hF219 : Stmt.F219)
    (hF222 : Stmt.F222) (hF230 : Stmt.F230) (hF530 : Stmt.F530)
    (hF531 : Stmt.F531) (hF532 : Stmt.F532) (hF533 : Stmt.F533)
    (hF534 : Stmt.F534) (hF604 : Stmt.F604) (hF605 : Stmt.F605)
    (hF634 : Stmt.F634) : JumpSelectedCount := by
  have hiso := jumpIsolation hF531 hF532 hF219 hF230
  exact jumpSelectedCount (loweredOneSidedBound hF634) hiso
    (jumpOutputBorel hiso hF534 hF222) (selectedJumpBorel hF213 hF214 hF222)
    hF530 hF533 hF604 hF605

end JumpSelAux
end AhlbergHoffman.A2.PartF
