/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCoalescence.AFinPackingContradiction2
public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.SidesChain
public import AhlbergHoffman.A2.PartF.Stmt.VarParamGraph
public import AhlbergHoffman.A2.PartD.Route.Psi.CutOrder

/-!
# The order of the marked ends

The graph rays lie in their endpoint intervals. Move
the canonical endpoints to the root zero by coalescence. The cut ray's tail
lies left of the pocket line, giving the strict middle order by the end-order criterion for lines.
-/
@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedCoalescenceAux

/-- A path eventually off a set cannot coalesce with a path carried by that set. -/
theorem not_coalesce_of_eventually_off {c g : Ray} {S : Set Vertex}
    (hc : ∀ᶠ k : ℕ in atTop, c k ∉ S) (hg : ∀ k, g k ∈ S) : ¬ Coalesce c g := by
  rintro ⟨i, j, hij⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1 hc
  exact hK (i + K) (by omega) (hij K ▸ hg (j + K))

end MarkedCoalescenceAux
open MarkedCoalescenceAux

theorem Route.F833 (hF832 : Stmt.F832) (hF830 : Stmt.F830)
    (hF747 : Stmt.F747) (hF802 : Stmt.F802) (hF801 : Stmt.F801) : Stmt.F833 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM
  have hbound := (hF802 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM).1
  have hac₀ : Measure.map (fun ξ : MarkedState D => ξ.ω) (markedMeasure P μ J O Ms Xb D M) ≪ P :=
    (Measure.absolutelyContinuous_of_le hbound).trans (withDensity_absolutelyContinuous _ _)
  have hac : Measure.map (fun ξ : MarkedState D => ξ.ω) (markedPlusMeasure P μ J O Ms Xb D M) ≪ P :=
    ((cond_absolutelyContinuous (μ := markedMeasure P μ J O Ms Xb D M)
      (s := markedSigmaPlus P μ J O Ms Xb D)).map (MarkedCrossingAux.measurable_marked_env D)).trans hac₀
  have hsigma := (hF801 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM).1
  have hs : ∀ᵐ ξ ∂markedPlusMeasure P μ J O Ms Xb D M, ξ ∈ markedSigma P μ J O Ms Xb D :=
    cond_absolutelyContinuous.ae_le (ae_restrict_mem₀ hsigma)
  have htight := ae_marked_environment hac (hF747 P hP hμ hQ hC hJ hO Ms Xb D hD G hG 0)
  have hside := ae_marked_environment hac
    (hF830 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG)
  have hrstar := hC J.rStar (hQ.1 (NonCoalescenceAux.rStar_mem_net hQ hJ.1))
  have hEr := ae_marked_environment hac hrstar.1.1.2.1
  have hEc := ae_marked_environment hac hrstar.1.1.2.2.2
  filter_upwards [hs, htight, hside, hEr, hEc,
    hF832 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM]
    with ξ hξ ht hsideξ hErξ hEcξ htail
  intro hl hu
  let gp := markedRightRay C J O D G ξ 0 hl
  let gm := markedLeftRay C J O D G ξ 0 hu
  let Λ : ℤ → Vertex := fun k => if 0 ≤ k then gm k.toNat else gp (-k - 1).toNat
  have hΛ : ∀ k : ℤ, Λ k = if 0 ≤ k then markedLeftRay C J O D G ξ 0 hu k.toNat
      else markedRightRay C J O D G ξ 0 hl (-k - 1).toNat := fun _ => rfl
  have htail' := htail hl hu Λ hΛ
  have hoff : ∀ᶠ k : ℕ in atTop, C.G J.rStar ξ.ω (markedXMinus D ξ 0) k ∉ range Λ :=
    htail'.mono fun _ h => h.notMem_range
  have hgm : ∀ k : ℕ, gm k ∈ range Λ := by
    intro k
    refine ⟨(k : ℤ), ?_⟩
    simp [Λ]
  have hgp : ∀ k : ℕ, gp k ∈ range Λ := by
    intro k
    refine ⟨-(k : ℤ) - 1, ?_⟩
    have hneg : ¬ (0 : ℤ) ≤ -(k : ℤ) - 1 := by omega
    change (if 0 ≤ -(k : ℤ) - 1 then gm (-(k : ℤ) - 1).toNat
      else gp (-(-(k : ℤ) - 1) - 1).toNat) = gp k
    rw [ite_eq_right hneg]
    congr 1
    omega
  have hnp := not_coalesce_of_eventually_off hoff hgp
  have hnm := not_coalesce_of_eventually_off hoff hgm
  have hcRay : C.G J.rStar ξ.ω (markedXMinus D ξ 0) ∈
      rays ξ.ω (C.G J.rStar ξ.ω (markedXMinus D ξ 0) 0) := by
    simpa only [(hErξ (markedXMinus D ξ 0)).1] using hErξ (markedXMinus D ξ 0)
  have hccw := ((hsideξ ξ rfl hξ hl hu 0 Λ hΛ _ hcRay hnp hnm).2).1 htail'
  have hstrict : cutLT C J ξ.ω 0 gp gm :=
    Or.inr ((PartA.endsCCW_congr_coalesce_aux (hEcξ (markedXMinus D ξ 0) 0)).1 hccw.rotate.rotate)
  have hp := (ht ξ.ρ hξ.2.1 _ (tMinus_mem C J O ξ.ω ξ.ρ ξ.t hl).1 (markedXPlus D ξ 0)).2.2
  have hm := (ht ξ.ρ hξ.2.1 _ (tPlus_mem D C J O ξ.ω ξ.ρ ξ.t hu).1 (markedXMinus D ξ 0)).2.2
  have hpcoal := hξ.2.1.2.2.2.1
  have hmcoal := hξ.2.1.2.2.2.2
  refine ⟨?_, hstrict, ?_⟩
  · exact (PartD.endsLE_congr (hEcξ (markedXPlus D ξ 0) 0)
      (hpcoal (markedXPlus D ξ 0) 0) ⟨0, 0, fun _ => rfl⟩).1 hp.2.1
  · exact (PartD.endsLE_congr (hEcξ (markedXMinus D ξ 0) 0)
      ⟨0, 0, fun _ => rfl⟩ (hmcoal (markedXMinus D ξ 0) 0)).1 hm.2.2

end AhlbergHoffman.A2.PartF
