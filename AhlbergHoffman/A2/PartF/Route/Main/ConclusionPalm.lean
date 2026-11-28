/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Main
public import AhlbergHoffman.A2.PartF.Stmt.GlobalCoalescence
public import AhlbergHoffman.A2.PartF.Stmt.JumpDiverge
public import AhlbergHoffman.A2.PartF.Stmt.VarParam
public import AhlbergHoffman.A2.PartF.Stmt.VarParamGraph
public import AhlbergHoffman.A2.PartF.Stmt.MarkedCrossing
public import AhlbergHoffman.A2.PartF.Stmt.MarkedDrift
public import AhlbergHoffman.A2.PartF.Stmt.MarkedRecord

/-!
# The positive Palm mass contradiction

This constructs the Borel jump family, variation data, graph and current, then
chooses the probability split. Almost every state lies in one of
two sets, while both sets are null. All substantive results from the rest of the proof remain explicit statement hypotheses.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

/-- The two null sides cannot cover a probability split almost everywhere. -/
theorem Route.F868 (hF656 : Stmt.F656) (hF545 : Stmt.F545) (hF800 : Stmt.F800)
    (hF836 : Stmt.F836) (hF850 : Stmt.F850) (hF867 : Stmt.F867)
    (hF710 : Stmt.F710) (hF746 : Stmt.F746) : Stmt.F868 := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ hA X hX R hR Q₀ hQ₀ hpos
  let A₀ : ℝ := 6 * μ.1 (toPlane (1, 0)) + 1
  let Ms : ℝ := Mstar A₀ t₀ γ hc.2.2.1
  have hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1 := rfl
  have hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀ := by dsimp [A₀]; linarith
  let Xint := palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R
  obtain ⟨Y, hY⟩ := hF545 P hP hμ hQ hC hJ hc H₀ hH₀ Xint
  obtain ⟨Xb, Ω', hXb_meas, hXb_sub, hXb_null, hΩ'_meas, hΩ'_one, hΩ'_inv, hfamily, heq⟩ :=
    hF656 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xint rfl hY
  have hXb : MeasurableSet Xb ∧ Xb ⊆ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ∧
      Q₀ (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R \ Xb) = 0 ∧
      (∀ᵐ ω ∂P, jumpSetIntPlus P μ J O Ms Xb ω =
        jumpSetIntPlus P μ J O Ms (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) ω) ∧
      ∃ Ω' : Set Config, MeasurableSet Ω' ∧ P Ω' = 1 ∧
        (∀ (z : Vertex) (ω : Config), latticeShift z ω ∈ Ω' ↔ ω ∈ Ω') ∧
        IsJumpSubfamily P μ J O
          (fun ω => {ρ | ω ∈ Ω' ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω}) :=
    ⟨hXb_meas, hXb_sub, hXb_null, heq, Ω', hΩ'_meas, hΩ'_one, hΩ'_inv, hfamily⟩
  obtain ⟨D, hD⟩ := hF710 P hP hμ hQ hC hJ hO Ms Xb
  obtain ⟨G, hG⟩ := hF746 P hP hμ hQ hC hJ hO Ms Xb D hD
  obtain ⟨M, hM⟩ :=
    hF800 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD
  obtain ⟨ι, -, hprob, -⟩ :=
    hF836 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hpos hD hG hM
  let := hprob
  have hcover :=
    hF850 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι
  have hnull :=
    hF867 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι
  have hfalse : ∀ᵐ ξ ∂(markedSplitMeasure P μ C J O Ms Xb D G M ι), False := by
    filter_upwards [hcover, measure_eq_zero_iff_ae_notMem.mp (hnull false),
      measure_eq_zero_iff_ae_notMem.mp (hnull true)] with ξ hside hm hp
    exact hside.elim hm hp
  exact hfalse.exists.elim fun _ h => h

end AhlbergHoffman.A2.PartF
