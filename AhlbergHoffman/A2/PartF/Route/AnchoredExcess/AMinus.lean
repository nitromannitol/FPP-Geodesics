/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.AnchoredExcess
public import AhlbergHoffman.A2.PartF.Route.AnchoredExcess.AMinusMonotone
public import AhlbergHoffman.A2.PartF.Route.AnchoredExcess.AMinusFourEnd
public import AhlbergHoffman.A2.PartF.Route.AnchoredExcess.AMinusSuccessor
public import AhlbergHoffman.A2.PartF.Route.AnchoredExcess.AMinusCylinderShift
public import AhlbergHoffman.A2.PartF.Route.AnchoredExcess.AMinusCylinderRight

/-!
# Anchored excess: monotonicity and divergence at the minus ray

This module collects the results on the anchored excess and proves the
monotonicity of the canonical excess: combine the two monotonicities with
cylinder supremum divergence. All inputs from the rest of the proof remain explicit hypotheses.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

theorem Route.F624 (hF622 : Stmt.F622) (hF623 : Stmt.F623)
    (hF631 : Stmt.F631) (hF632 : Stmt.F632) : Stmt.F624 := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
  filter_upwards [hF622 P hP hμ hQ hC hJ hO, hF623 P hP hμ hQ hC hJ hO,
    hF631 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀,
    hF632 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀] with ω hp hm hl hr
  intro ρ hρ hρJ x
  refine ⟨fun g g' hg hg' hle => ⟨hp ρ hρ hρJ x g g' hg hg' hle,
    hm ρ hρ hρJ x g g' hg hg' hle⟩, ?_⟩
  intro P₁ hAdm
  constructor
  · intro ha g hg hgRay
    apply top_unique
    rw [← hl x ρ ha P₁ hAdm]
    exact iSup_le fun g' => iSup_le fun hg' =>
      hp ρ hρ hρJ x g' g (hAdm.2.2.1 hg') (hAdm.2.2.1 hg.1) (hg.2 g' hg')
  · intro ha g hg hgRay
    apply top_unique
    rw [← hr x ρ ha P₁ hAdm]
    exact iSup_le fun g' => iSup_le fun hg' =>
      hm ρ hρ hρJ x g g' (hAdm.2.2.1 hg.1) (hAdm.2.2.1 hg') (hg.2 g' hg')

end AhlbergHoffman.A2.PartF
