/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.VarParam

/-!
# Endpoints of the marked parameter interval

Recover the real length from its nonnegative
extended-real value and use the endpoints to witness both side domains.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF

theorem Route.F708 (hF707 : Stmt.F707) : Stmt.F708 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint D hD
  filter_upwards [hF707 P hP hμ hQ hC hJ hO Ms Xint, hD.length] with ω hn hl
  intro ρ hρ
  obtain ⟨-, hsub, hzero, hend⟩ := hn ρ hρ
  obtain ⟨hpos, heq⟩ := hl ρ hρ
  have hlen : D.L ω ρ = (varLength C J O ω ρ).toReal := by
    rw [← heq, ENNReal.toReal_ofReal hpos]
  rw [← hlen] at hsub hend
  refine ⟨hlen, hsub, hzero, hend, ?_⟩
  intro t ht
  exact ⟨⟨0, hzero, le_rfl, ht.1⟩, ⟨D.L ω ρ, hend, ht.2, le_rfl⟩⟩

end AhlbergHoffman.A2.PartF
