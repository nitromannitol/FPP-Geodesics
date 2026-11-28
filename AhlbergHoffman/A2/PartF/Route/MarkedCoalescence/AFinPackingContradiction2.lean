/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedCoalescence
public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.SigmaVarConstructionFibre
public import AhlbergHoffman.A2.PartE.Route.FusionPacking

/-!
# Exclusion of finite marked classes

Positive density of distinct classes contradicts the
sublinear ray packing bound. Absolute continuity transfers the null event.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

namespace MarkedCoalescenceAux

/-- Transfer environmental almost-sure facts through an absolutely continuous projection. -/
theorem ae_marked_environment {D : MarkedVarData} {ν : Measure (MarkedState D)}
    {P : Measure Config} (hac : Measure.map (fun ξ : MarkedState D => ξ.ω) ν ≪ P)
    {p : Config → Prop} (hp : ∀ᵐ ω ∂P, p ω) : ∀ᵐ ξ ∂ν, p ξ.ω :=
  ae_of_ae_map (MarkedCrossingAux.measurable_marked_env D).aemeasurable (hac.ae_le hp)

end MarkedCoalescenceAux
open MarkedCoalescenceAux

theorem Route.F820 (hF818 : Stmt.F818) (hF819 : Stmt.F819)
    (hF802 : Stmt.F802) (hF801 : Stmt.F801) : Stmt.F820 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM σ
  have hbound := (hF802 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM).1
  have hac₀ : Measure.map (fun ξ : MarkedState D => ξ.ω) (markedMeasure P μ J O Ms Xb D M) ≪ P :=
    (Measure.absolutelyContinuous_of_le hbound).trans (withDensity_absolutelyContinuous _ _)
  have hac : Measure.map (fun ξ : MarkedState D => ξ.ω) (markedPlusMeasure P μ J O Ms Xb D M) ≪ P :=
    ((cond_absolutelyContinuous (μ := markedMeasure P μ J O Ms Xb D M)
      (s := markedSigmaPlus P μ J O Ms Xb D)).map (MarkedCrossingAux.measurable_marked_env D)).trans hac₀
  have hsigma := (hF801 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM).1
  have hs : ∀ᵐ ξ ∂markedPlusMeasure P μ J O Ms Xb D M, ξ ∈ markedSigma P μ J O Ms Xb D :=
    cond_absolutelyContinuous.ae_le (ae_restrict_mem₀ hsigma)
  have hp := ae_marked_environment hac
    (hF819 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG)
  by_contra hne
  obtain ⟨δ, hδ, B, E, hE, hEpos, hEprop⟩ :=
    hF818 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM σ (pos_iff_ne_zero.2 hne)
  let ε : ℝ := δ / ((B : ℝ) + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hlim : Tendsto (fun N : ℕ => P {ω | ε ≤ (PartC.rayPacking ω ((B + 1) * N) : ℝ) /
      (((B + 1) * N : ℕ) : ℝ)}) atTop (𝓝 0) :=
    (PartE.rayPacking_div_tendsto_zero_in_probability P hP ε hε).comp
      (tendsto_atTop_atTop.2 fun b => ⟨b, fun N hN =>
        le_trans hN (Nat.le_mul_of_pos_left N (Nat.succ_pos B))⟩)
  let W : Set Config := ⋃ N₀ : ℕ, ⋂ N : ℕ, ⋂ (_ : N₀ ≤ N),
    {ω | ε ≤ (PartC.rayPacking ω ((B + 1) * N) : ℝ) / (((B + 1) * N : ℕ) : ℝ)}
  have hWnull : P W = 0 := by
    refine measure_iUnion_null fun N₀ => le_antisymm ?_ zero_le
    refine ge_of_tendsto hlim ?_
    exact Filter.eventually_atTop.2 ⟨N₀, fun N hN => measure_mono (iInter₂_subset N hN)⟩
  have hW : ∀ᵐ ξ ∂markedPlusMeasure P μ J O Ms Xb D M, ξ.ω ∉ W :=
    ae_marked_environment hac (measure_eq_zero_iff_ae_notMem.1 hWnull)
  have hnot : ∀ᵐ ξ ∂markedPlusMeasure P μ J O Ms Xb D M, ξ ∉ E := by
    filter_upwards [hs, hp, hW] with ξ hξ hpξ hWξ
    intro hξE
    apply hWξ
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 ((hEprop ξ hξE).and (eventually_ge_atTop 1))
    simp only [W, mem_iUnion, mem_iInter, mem_ofPred_eq]
    refine ⟨N₀, fun N hN => ?_⟩
    obtain ⟨⟨Js, hcard, hroot, hsep⟩, hN1⟩ := hN₀ N hN
    have hnonempty : Js.Nonempty := by
      by_contra hn
      have hz : Js.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
      rw [hz, Nat.cast_zero] at hcard
      exact (not_le_of_gt (mul_pos hδ hNpos)) hcard
    obtain ⟨j, hj⟩ := hnonempty
    obtain ⟨h, -⟩ := (hroot j hj).2.2
    have hpack : Js.card ≤ PartC.rayPacking ξ.ω ((B + 1) * N) := by
      refine hpξ ξ rfl hξ σ h _ Js (fun j hj => ?_) (fun j hj j' hj' hne => hsep j hj j' hj' hne h)
      obtain ⟨h', hb⟩ := (hroot j hj).2.2
      exact hb.trans (by exact_mod_cast Nat.mul_le_mul_right N (Nat.le_succ B))
    have hNpos : (0 : ℝ) < (((B + 1) * N : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ hNpos]
    have hc : (Js.card : ℝ) ≤ (PartC.rayPacking ξ.ω ((B + 1) * N) : ℝ) := by exact_mod_cast hpack
    have heq : ε * (((B + 1) * N : ℕ) : ℝ) = δ * N := by
      dsimp [ε]
      push_cast
      field_simp
    rw [heq]
    exact hcard.trans hc
  exact hEpos.ne' (measure_eq_zero_iff_ae_notMem.2 hnot)

end AhlbergHoffman.A2.PartF
