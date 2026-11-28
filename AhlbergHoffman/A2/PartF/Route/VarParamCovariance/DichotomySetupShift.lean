/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import AhlbergHoffman.A2.PartF.Route.VarParamCovariance.DichotomySetupParam

/-!
# Translation of the marked slope domain

Pointwise one-sided covariance transports the saturated, anchored coalescent
slope domain. No sign assumption on the anchoring threshold is required.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamCovarianceAux
/-- Translate the anchored coalescent family using pointwise covariance of the one-sided data. -/
theorem mem_jumpSetIntPlus_shift_of_covariance {P : Measure Config} {μ : PlaneNorm} {J : Chart} {O : OneSided}
    {Ms : ℝ} {S : Set (Config × Slope)} {ω : Config} {z : Vertex}
    (hGp : ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x,
      O.Gp ρ (latticeShift z ω) x = fun n => O.Gp ρ ω (x + z) n - z)
    (hGm : ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x,
      O.Gm ρ (latticeShift z ω) x = fun n => O.Gm ρ ω (x + z) n - z)
    (hBp : ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x y,
      O.Bp ρ (latticeShift z ω) x y = O.Bp ρ ω (x + z) (y + z))
    (hBm : ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x y,
      O.Bm ρ (latticeShift z ω) x y = O.Bm ρ ω (x + z) (y + z))
    {ρ : Slope} (h : ρ ∈ jumpSetIntPlus P μ J O Ms S ω) :
    ρ ∈ jumpSetIntPlus P μ J O Ms S (latticeShift z ω) := by
  have hρ : ρ ∈ slopeSet P ∩ J.int μ := ⟨h.1.1, h.1.2.1⟩
  have hne (w : Vertex) (hw : O.Gp ρ ω w ≠ O.Gm ρ ω w) :
      O.Gp ρ (latticeShift z ω) (w - z) ≠ O.Gm ρ (latticeShift z ω) (w - z) := by
    rw [hGp ρ hρ, hGm ρ hρ, sub_add_cancel]
    intro he
    apply hw
    funext n
    have ht := congrArg (fun v : Vertex => v + z) (congrFun he n)
    simpa only [sub_add_cancel] using ht
  have hanchor : ∀ x, IsAnchoredTwoSided P μ J O Ms (latticeShift z ω) x ρ := by
    intro x
    obtain ⟨_, _, w, hw, hgap⟩ := (h.2.2.1 (x + z)).left
    obtain ⟨_, _, v, hv, hgap'⟩ := (h.2.2.1 (x + z)).right
    constructor
    · refine ⟨hρ.1, hρ.2, w - z, hne w hw, ?_⟩
      simpa only [hBp ρ hρ, hBm ρ hρ, sub_add_cancel] using hgap
    · refine ⟨hρ.1, hρ.2, v - z, hne v hv, ?_⟩
      simpa only [hBp ρ hρ, hBm ρ hρ, sub_add_cancel] using hgap'
  have hjump : ρ ∈ jumpSet P μ J O (latticeShift z ω) := by
    refine ⟨hρ.1, hρ.2, ?_⟩
    intro heq
    apply h.1.2.2
    funext x y
    have hh := congrFun (congrFun heq (x - z)) (y - z)
    rw [hBp ρ hρ, hBm ρ hρ, sub_add_cancel, sub_add_cancel] at hh
    exact hh
  refine ⟨hjump, ?_, hanchor, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := h.2.1
    refine ⟨v - z, ?_⟩
    rw [latticeShift_latticeShift, add_comm z (v - z), sub_add_cancel]
    exact hv
  · intro x y
    obtain ⟨i, j, ht⟩ := h.2.2.2.1 (x + z) (y + z)
    rw [hGp ρ hρ, hGp ρ hρ]
    exact ⟨i, j, fun k => congrArg (fun v : Vertex => v - z) (ht k)⟩
  · intro x y
    obtain ⟨i, j, ht⟩ := h.2.2.2.2 (x + z) (y + z)
    rw [hGm ρ hρ, hGm ρ hρ]
    exact ⟨i, j, fun k => congrArg (fun v : Vertex => v - z) (ht k)⟩

end VarParamCovarianceAux
end AhlbergHoffman.A2.PartF
