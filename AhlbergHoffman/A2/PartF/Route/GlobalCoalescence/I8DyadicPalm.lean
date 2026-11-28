/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.GlobalCoalescence

public import AhlbergHoffman.A2.PartF.Stmt.Anchoring
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem

/-!
# Palm membership in the anchored coalescent family

Absolute continuity of the environment marginal
transfers the simultaneous full events to Palm points.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

/-- Almost every recurrent Palm point belongs to the jump family. -/
theorem Route.F655 (hF601 : Stmt.F601) (hF654 : Stmt.F654)
    (hF600 : Stmt.F600) (hF506 : Stmt.F506) : Stmt.F655 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
    H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xint hXint Y hY
  have hMsnonneg : 0 ≤ Ms := by
    rw [hMs, Mstar]
    linarith only [le_max_left t₀ (4 * A₀ / γ), hc.1]
  have hac : Measure.map Prod.fst Q₀ ≪ P :=
    (hF506 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀).2.2.2.2.2.2
  have transfer : ∀ {Ψ : Config → Prop}, (∀ᵐ ω ∂P, Ψ ω) → ∀ᵐ z ∂Q₀, Ψ z.1 := fun h =>
    ae_of_ae_map measurable_fst.aemeasurable (hac.ae_le h)
  filter_upwards [hF601 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ Xint hXint hY Ms,
    transfer (hF654 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀),
    transfer (hF600 P hP hμ hQ hC hJ hO Ms hMsnonneg)] with z ha hg hj hz
  have hanchor := ha hz
  have hleft := (hanchor 0).left
  have hcoal := hg z.2 hleft.1 hleft.2.1
  refine ⟨(hj 0 z.2 (Or.inl hleft)).1, ⟨0, ?_⟩, hanchor,
    hcoal.1 (fun x => (hanchor x).left), hcoal.2 (fun x => (hanchor x).right)⟩
  simpa only [latticeShift_zero, Prod.mk.eta] using hz

end AhlbergHoffman.A2.PartF
