/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpSel.Interface
public import AhlbergHoffman.A2.PartF.Stmt.AnchoredExcessRedraw
public import AhlbergHoffman.A2.PartD.Route.FusionLowering
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.LimitsExistCalibration
public import AhlbergHoffman.R418.Rayb.Cocycle

/-!
# Lowered one-sided Busemann bound

Passage-time comparison on coalescing canonical tails, followed by the
one-sided limits on the countable slope net. The only further input is the canonical-tail statement under lowering.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF.JumpSelAux

open PartB.CornerFlux

/-- Lowering one edge changes Busemann values on coalescing rays by at most the saving. -/
theorem lowered_busemann_abs_le {ω : Config} {e : Edge} {s : ℝ≥0}
    (hs : s ≤ ω e) {g h : Ray} {B B' : Vertex → Vertex → ℝ}
    (hB : IsBusemann ω g B) (hB' : IsBusemann (PartD.lowerEdge ω e s) h B')
    (hc : Coalesce h g) (a b : Vertex) :
    |B' a b - B a b| ≤ (ω e : ℝ) - s := by
  have hcommon := R418.IsBusemann.of_coalesce hB' hc
  apply le_of_tendsto (((hcommon a b).sub (hB a b)).abs)
  exact Eventually.of_forall fun k => by
    have ha : (passageTime (PartD.lowerEdge ω e s) a (g k) : ℝ) ≤
        passageTime ω a (g k) := by exact_mod_cast PartD.fusLow_T_le hs a (g k)
    have hb : (passageTime (PartD.lowerEdge ω e s) b (g k) : ℝ) ≤
        passageTime ω b (g k) := by exact_mod_cast PartD.fusLow_T_le hs b (g k)
    have ha' := PartD.fusLow_T_ge hs a (g k)
    have hb' := PartD.fusLow_T_ge hs b (g k)
    rw [abs_le]
    constructor <;> linarith

/-- The lowered one-sided Busemann bound, conditional only on the canonical coalescence statement under lowering. -/
theorem loweredOneSidedBound (hF634 : Stmt.F634) : LoweredOneSidedBound := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  obtain ⟨Ω, hΩ, hPΩ, hcoal⟩ := hF634 P hP hμ hQ hC hJ hO
  have hnet : ∀ᵐ ω ∂P, ∀ q ∈ Q, ∀ x : Vertex,
      IsBusemann ω (C.G q ω x) (C.B q ω) := by
    rw [ae_ball_iff hQ.2.1]
    intro q hq
    exact (hC q (hQ.1 hq)).2
  have hgood : ∀ᵐ ω ∂P, ω ∈ Ω := (mem_ae_iff_prob_eq_one hΩ).2 hPΩ
  obtain ⟨E, hE, hPE, hspec⟩ := AnchoredExcessRedrawAux.exists_borel_full_predicate
    (hgood.and (hnet.and hO))
  refine ⟨E, hE, hPE, ?_⟩
  intro ω hω ω' hω' e s heq hs σ hσ a b
  obtain ⟨hωΩ, hωnet, hωO⟩ := hspec ω hω
  obtain ⟨hω'Ω, hω'net, hω'O⟩ := hspec ω' hω'
  have hbound (q : Slope) (hq : q ∈ Q) :
      |C.B q ω' a b - C.B q ω a b| ≤ (ω e : ℝ) - s := by
    have hc := hcoal ω hωΩ ω' hω'Ω e s heq hs q hq 0
    have hb' := hω'net q hq 0
    rw [heq] at hb' hc ⊢
    exact lowered_busemann_abs_le hs (hωnet q hq 0) hb' hc a b
  constructor
  · intro hacc
    have := OneSidedLimitsAux.rightFilter_neBot_of_acc hacc
    have hlim := (((hω'O σ hσ a b).1.1 hacc).2.1).sub
      (((hωO σ hσ a b).1.1 hacc).2.1)
    apply le_of_tendsto hlim.abs
    have hmem : ∀ᶠ q in rightFilter μ Q J σ, q ∈ Q ∩ J.arc μ :=
      Filter.eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
    filter_upwards [hmem] with q hq
    exact hbound q hq.1
  · intro hacc
    have := OneSidedLimitsAux.leftFilter_neBot_of_acc hacc
    have hlim := (((hω'O σ hσ a b).2.1 hacc).2.1).sub
      (((hωO σ hσ a b).2.1 hacc).2.1)
    apply le_of_tendsto hlim.abs
    have hmem : ∀ᶠ q in leftFilter μ Q J σ, q ∈ Q ∩ J.arc μ :=
      Filter.eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
    filter_upwards [hmem] with q hq
    exact hbound q hq.1

end AhlbergHoffman.A2.PartF.JumpSelAux
