/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedRecord
public import AhlbergHoffman.A2.PartF.Stmt.MarkedDrift
public import AhlbergHoffman.A2.PartF.Stmt.MarkedCrossing

/-!
# Nonempty limiting marked lines

Transfer stabilization to the split measure and
apply it to the frequently visited vertex.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal Classical
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedRecordAux

theorem cond_subset_absolutelyContinuous {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {A B : Set α} (hBA : B ⊆ A) (hfin : ν A ≠ ⊤) :
    ν[|B] ≪ ν[|A] := by
  unfold ProbabilityTheory.cond
  exact Measure.smul_absolutelyContinuous.trans
    ((Measure.absolutelyContinuous_of_le (Measure.restrict_mono hBA le_rfl)).trans
      (Measure.absolutelyContinuous_smul (by simpa only [ne_eq, ENNReal.inv_eq_zero] using hfin)))

end MarkedRecordAux

theorem Route.F850 (hF847 : Stmt.F847) (hF848 : Stmt.F848)
    (hF835 : Stmt.F835) (hF802 : Stmt.F802) : Stmt.F850 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM ι
  have hb := hF802 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  have hsub : markedSplit P μ C J O Ms Xb D G ι ⊆ markedSigmaPlus P μ J O Ms Xb D := by
    cases ι
    · exact fun ξ hξ => hξ.1.1
    · exact fun ξ hξ => hξ.1.1
  have hfin : markedMeasure P μ J O Ms Xb D M (markedSigmaPlus P μ J O Ms Xb D) ≠ ⊤ := by
    apply ne_of_lt
    exact (measure_mono (subset_univ _)).trans_lt
      (hb.2.2.trans_lt (ENNReal.mul_lt_top (by norm_num) hb.2.1))
  have hac : markedSplitMeasure P μ C J O Ms Xb D G M ι ≪ markedPlusMeasure P μ J O Ms Xb D M :=
    MarkedRecordAux.cond_subset_absolutelyContinuous hsub hfin
  have hm := (hF835 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM).1 ι
  have hm' : NullMeasurableSet (markedSplit P μ C J O Ms Xb D G ι)
      (markedMeasure P μ J O Ms Xb D M) := hm.1.mono_ac Measure.restrict_le_self.absolutelyContinuous
  filter_upwards [ae_cond_mem₀ hm', hac.ae_le
    (hF848 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM),
    hF847 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι]
    with ξ hξ hstab hfreq
  obtain ⟨σ, z, hz⟩ := hfreq
  have hz' : z ∈ markedLimInf C J O D G σ ξ := hstab.1 σ z hz
  cases σ
  · exact Or.inl ⟨hξ, z, hz'⟩
  · exact Or.inr ⟨hξ, z, hz'⟩

end AhlbergHoffman.A2.PartF
