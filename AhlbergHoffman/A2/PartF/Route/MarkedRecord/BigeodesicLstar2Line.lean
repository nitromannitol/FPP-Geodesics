/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.BigeodesicLstar2Orbit
public import AhlbergHoffman.A2.PartF.Route.VarParamGraph.BorelDArrows
public import AhlbergHoffman.A2.PartF.Route.MarkedCoalescence.AFinPackingContradiction2

/-!
# The marked limiting line

Apply the deterministic integer-orbit construction.
Covariance of the arrow at a limiting vertex follows from covariance of a
side ray containing the vertex and its next step.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal Classical
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner PartD
namespace MarkedRecordAux

theorem markedRay_eq_successor_iterate {C : Canon} {J : Chart} {O : OneSided}
    {D : MarkedVarData} {G : MarkedArrows} {σ : Bool} {ξ : MarkedState D}
    (h : markedSideDomain C J O D σ ξ) (v : Vertex) (k : ℕ) :
    markedRay G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) v k =
      (markedLineSucc C J O D G σ ξ h)^[k] v := by
  have hs : markedLineSucc C J O D G σ ξ h =
      fun v => v + PartE.unitStep (G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) v) := rfl
  rw [hs]
  rfl

theorem markedSideRay_step {C : Canon} {J : Chart} {O : OneSided}
    {D : MarkedVarData} {G : MarkedArrows} {σ : Bool} {ξ : MarkedState D}
    (h : markedSideDomain C J O D σ ξ) (n : ℤ) (k : ℕ) :
    markedSideRay C J O D G σ ξ n h (k + 1) =
      markedSideRay C J O D G σ ξ n h k +
        PartE.unitStep (G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h)
          (markedSideRay C J O D G σ ξ n h k)) := by
  cases σ <;> exact arrowPath_succ _ _ _

end MarkedRecordAux

theorem Route.F853 (hF851 : Stmt.F851) (hF852 : Stmt.F852)
    (hF809 : Stmt.F809) (hF870 : Stmt.F870)
    (hF801 : Stmt.F801) (hF802 : Stmt.F802) : Stmt.F853 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM
  have hb := (hF802 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM).1
  have hac₀ : Measure.map (fun ξ : MarkedState D => ξ.ω) (markedMeasure P μ J O Ms Xb D M) ≪ P :=
    (Measure.absolutelyContinuous_of_le hb).trans (withDensity_absolutelyContinuous _ _)
  have hac : Measure.map (fun ξ : MarkedState D => ξ.ω) (markedPlusMeasure P μ J O Ms Xb D M) ≪ P :=
    ((cond_absolutelyContinuous (μ := markedMeasure P μ J O Ms Xb D M)
      (s := markedSigmaPlus P μ J O Ms Xb D)).map (MarkedCrossingAux.measurable_marked_env D)).trans hac₀
  have hsigma := (hF801 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM).1
  have hs : ∀ᵐ ξ ∂markedPlusMeasure P μ J O Ms Xb D M, ξ ∈ markedSigma P μ J O Ms Xb D :=
    cond_absolutelyContinuous.ae_le (ae_restrict_mem₀ hsigma)
  have hi := MarkedCoalescenceAux.ae_marked_environment hac
    (hF870 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG)
  filter_upwards [hs, hi,
    hF851 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM,
    hF852 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM,
    cond_absolutelyContinuous.ae_le
      (hF809 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM)]
    with ξ hξ hiξ hcl hpr hcov
  intro σ h
  refine ⟨?_, ?_⟩
  · intro hne
    apply MarkedRecordAux.exists_integer_orbit (hcl σ h).2.1
      (fun v hv => (hpr σ h v hv).2)
    · intro v hv
      simpa only [← MarkedRecordAux.markedRay_eq_successor_iterate] using
        (hiξ ξ rfl hξ σ h v).2.2
    · intro v hv w hw
      rcases (hcl σ h).2.2 v hv w hw with ⟨k, hk, -⟩ | ⟨k, hk, -⟩
      · exact Or.inl ⟨k, (MarkedRecordAux.markedRay_eq_successor_iterate h v k).symm.trans hk⟩
      · exact Or.inr ⟨k, (MarkedRecordAux.markedRay_eq_successor_iterate h w k).symm.trans hk⟩
    · exact hne
  · intro n h' v hv
    obtain ⟨_, hvfreq⟩ := hv
    obtain ⟨N, ⟨k, hk⟩⟩ := hvfreq.exists
    have hc0 := (hcov n).2.2.2 ((-(N : ℤ)) - n) |>.2.2.2 σ h h' k
    have hc1 := (hcov n).2.2.2 ((-(N : ℤ)) - n) |>.2.2.2 σ h h' (k + 1)
    have hidx : -(N : ℤ) - n + n = -(N : ℤ) := sub_add_cancel _ _
    rw [hidx, hk] at hc0
    rw [hidx, MarkedRecordAux.markedSideRay_step h (-(N : ℤ)) k, hk,
      MarkedRecordAux.markedSideRay_step h' (-(N : ℤ) - n) k, hc0] at hc1
    have hu : PartE.unitStep (G (markedIter D n ξ).ω (markedIter D n ξ).ρ
        (markedSideTime C J O D σ (markedIter D n ξ) h') (v - markedZ D ξ n)) =
        PartE.unitStep (G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) v) := by
      apply add_left_cancel (a := v - markedZ D ξ n)
      calc _ = (v + PartE.unitStep (G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) v)) - markedZ D ξ n := hc1
           _ = _ := by abel
    exact VarParamGraphAux.unitStep_injective hu

end AhlbergHoffman.A2.PartF
