/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Anchoring
public import AhlbergHoffman.A2.PartF.Stmt.JumpFlux

/-!
# Anchored slopes are jump slopes

* `Route.F600`: the defining inequality of left (resp. right) anchoring shows that `B_{ρ+}` and `B_{ρ-}` differ at the
  pair `(w₀, x)` (resp. `(x, w₀)`) because `2 Ms ≥ 0`, so `ρ ∈ 𝒥(ω)`; the jump set `𝒥(ω)` lies in
  `D_sm ∩ int(J) ∩ D_acc^- ∩ D_acc^+`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace AnchoringAux

/-- An anchored slope (on either side) is a jump slope when `0 ≤ Ms`. -/
theorem mem_jumpSet_of_anchored {P : Measure Config} {μ : PlaneNorm} {J : Chart} {O : OneSided} {Ms : ℝ}
    (hMs : 0 ≤ Ms) {ω : Config} {x : Vertex} {ρ : Slope}
    (h : IsAnchoredLeft P μ J O Ms ω x ρ ∨ IsAnchoredRight P μ J O Ms ω x ρ) :
    ρ ∈ jumpSet P μ J O ω := by
  rcases h with ⟨hD, hJ, w, -, hw⟩ | ⟨hD, hJ, w, -, hw⟩
  · refine ⟨hD, hJ, fun heq => ?_⟩
    rw [heq] at hw
    linarith
  · refine ⟨hD, hJ, fun heq => ?_⟩
    rw [heq] at hw
    linarith

end AnchoringAux

/-- **Anchored slopes are jump slopes.** -/
theorem Route.F600 (hF530 : Stmt.F530) : Stmt.F600 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms hMs
  filter_upwards [hF530 P hP hμ hQ hC hJ hO] with ω h530 x ρ hanch
  have hj := AnchoringAux.mem_jumpSet_of_anchored hMs hanch
  obtain ⟨⟨⟨hsm, hint⟩, hl⟩, hr⟩ := h530 hj
  exact ⟨hj, hsm, hint, hl, hr⟩

end AhlbergHoffman.A2.PartF
