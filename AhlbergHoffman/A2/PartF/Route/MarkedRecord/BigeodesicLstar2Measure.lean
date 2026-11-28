/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.BigeodesicLstar2
public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.PlusStructure
public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.SigmaVarConstructionFibre

/-!
# The conditional measure on a marked limiting line

Normalize the invariant side set inside the split measure.
Invariance, almost sure inverses, and absolute continuity pass through conditioning.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal Classical
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

theorem Route.F856 (hF849 : Stmt.F849) (hF835 : Stmt.F835)
    (hF805 : Stmt.F805) (hF802 : Stmt.F802) (hF804 : Stmt.F804) : Stmt.F856 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM ι σ hσ
  let ν := markedMeasure P μ J O Ms Xb D M
  let A := markedSplit P μ C J O Ms Xb D G ι
  let B := markedSigmaSide P μ C J O Ms Xb D G ι σ
  have hSplit :=  (hF835 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM).1 ι
  have hB := hF849 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ
  have hAm : NullMeasurableSet A ν := hSplit.1.mono_ac Measure.restrict_le_self.absolutelyContinuous
  have hBm : NullMeasurableSet B ν := hB.1.mono_ac Measure.restrict_le_self.absolutelyContinuous
  obtain ⟨hS, hR', hSm, hRm⟩ := hF805 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  obtain ⟨hSA, hSAm⟩ := OneCornerCrossingAux.map_cond_eq_of_ae_invariant hS hSm hAm (hSplit.2.mono fun _ h => h.1)
  obtain ⟨hRA, hRAm⟩ := OneCornerCrossingAux.map_cond_eq_of_ae_invariant hR' hRm hAm (hSplit.2.mono fun _ h => h.2)
  have hacA : ν[|A] ≪ ν := cond_absolutelyContinuous
  have hacB : (ν[|A])[|B] ≪ ν[|A] := cond_absolutelyContinuous
  have hBmA : NullMeasurableSet B ν[|A] := hBm.mono_ac hacA
  obtain ⟨hSB, hSBm⟩ := OneCornerCrossingAux.map_cond_eq_of_ae_invariant hSA hSAm hBmA
    (hacA.ae_le (hB.2.mono fun _ h => h.1))
  obtain ⟨hRB, hRBm⟩ := OneCornerCrossingAux.map_cond_eq_of_ae_invariant hRA hRAm hBmA
    (hacA.ae_le (hB.2.mono fun _ h => h.2))
  have hb := hF802 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  have hacEnv : ν.map (fun ξ : MarkedState D => ξ.ω) ≪ P :=
    (Measure.absolutelyContinuous_of_le hb.1).trans (withDensity_absolutelyContinuous _ _)
  have hfinite : ν[|A] B ≠ ⊤ := measure_ne_top _ _
  refine ⟨cond_isProbabilityMeasure_of_finite hσ.ne' hfinite,
    ae_cond_mem₀ hBmA, ⟨hSB, hRB, hSBm, hRBm⟩, ?_, ?_⟩
  · apply (hacB.trans hacA).ae_le
    filter_upwards [hF804 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM] with ξ hξ
    exact hξ.2.2
  · exact ((hacB.trans hacA).map (MarkedCrossingAux.measurable_marked_env D)).trans hacEnv

end AhlbergHoffman.A2.PartF
