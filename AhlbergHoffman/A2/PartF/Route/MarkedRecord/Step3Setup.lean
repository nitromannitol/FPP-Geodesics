/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedRecord
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.Step3SetupAeReturn
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.BigeodesicLstarSigma

/-!
# The first-return map `S_U` of the cross-section

On the probability space `(Σ_σ, P_σ)` the maps `S`, `S⁻¹` are `P_σ`-a.e. measurable, preserve `P_σ` and invert each
other almost surely. The cross-section `U` is null-measurable: `U ⊆ base` with `P_σ(base ∖ U) = 0` and
`base = Σ_σ ∩ {‖y_0‖₁ ≤ R₀}` is null-measurable for `M_var`, hence for `P_σ ≪ M_var`. The first-return
theory of the stationary case (`Step3SetupAeReturn`, through Borel versions) then gives all the claims.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
open scoped Classical

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

namespace MarkedRecordAux

section Sets

variable {P : Measure Config} {μ : PlaneNorm} {C : Canon} {J : Chart} {O : OneSided} {Ms : ℝ}
  {Xb : Set (Config × Slope)} {D : MarkedVarData} {G : MarkedArrows} {M : Measure (MarkedState D)}

theorem markedIter_eq_pairIter (n : ℤ) (ξ : MarkedState D) :
    markedIter D n ξ = PartE.pairIter (markedStep D) (markedBack D) n ξ :=
  rfl

/-- `P_σ` is absolutely continuous with respect to `M_var`. -/
theorem markedSideMeasure_ac (ι σ : Bool) :
    markedSideMeasure P μ C J O Ms Xb D G M ι σ ≪ markedMeasure P μ J O Ms Xb D M :=
  (ProbabilityTheory.cond_absolutelyContinuous (μ := markedSplitMeasure P μ C J O Ms Xb D G M ι)).trans
    (ProbabilityTheory.cond_absolutelyContinuous (μ := markedMeasure P μ J O Ms Xb D M))

/-- A set null-measurable for `M` is null-measurable for `M_var = M|_{Σ_var}`. -/
theorem nullMeasurableSet_markedMeasure {S : Set (MarkedState D)} (hS : NullMeasurableSet S M) :
    NullMeasurableSet S (markedMeasure P μ J O Ms Xb D M) :=
  hS.mono_ac (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

/-- `{χ ∈ Σ_σ : ‖y_0(χ)‖₁ ≤ R₀}` is null-measurable for `P_σ`. -/
theorem nullMeasurableSet_markedBase (ι σ : Bool) (R₀ : ℕ)
    (hSig : NullMeasurableSet (markedSigmaSide P μ C J O Ms Xb D G ι σ) M)
    (hy : AEMeasurable (markedY0 C J O D G σ) (markedMeasure P μ J O Ms Xb D M)) :
    NullMeasurableSet (markedBase P μ C J O Ms Xb D G ι σ R₀) (markedSideMeasure P μ C J O Ms Xb D G M ι σ) := by
  have h1 : NullMeasurableSet (markedSigmaSide P μ C J O Ms Xb D G ι σ)
      (markedSideMeasure P μ C J O Ms Xb D G M ι σ) :=
    (nullMeasurableSet_markedMeasure (P := P) (μ := μ) (J := J) (O := O) (Ms := Ms) (Xb := Xb) hSig).mono_ac
      (markedSideMeasure_ac ι σ)
  have h2 : NullMeasurableSet {ξ : MarkedState D |
      (markedY0 C J O D G σ ξ).1.natAbs + (markedY0 C J O D G σ ξ).2.natAbs ≤ R₀}
      (markedSideMeasure P μ C J O Ms Xb D G M ι σ) := by
    have := hy.nullMeasurable (MeasurableSet.of_discrete (s := {v : Vertex | v.1.natAbs + v.2.natAbs ≤ R₀}))
    exact this.mono_ac (markedSideMeasure_ac ι σ)
  exact h1.inter h2

/-- `U` is null-measurable for `P_σ`: it differs from the null-measurable base by a null set. -/
theorem nullMeasurableSet_markedCrossSection (ι σ : Bool) (R₀ : ℕ)
    (hbase : NullMeasurableSet (markedBase P μ C J O Ms Xb D G ι σ R₀)
      (markedSideMeasure P μ C J O Ms Xb D G M ι σ))
    (hnull : markedSideMeasure P μ C J O Ms Xb D G M ι σ
      (markedBase P μ C J O Ms Xb D G ι σ R₀ \ markedCrossSection P μ C J O Ms Xb D G ι σ R₀) = 0) :
    NullMeasurableSet (markedCrossSection P μ C J O Ms Xb D G ι σ R₀)
      (markedSideMeasure P μ C J O Ms Xb D G M ι σ) := by
  have h := hbase.diff (NullMeasurableSet.of_null hnull)
  rwa [sdiff_sdiff_cancel_left (markedCrossSection_subset_markedBase P μ Ms Xb ι σ R₀)] at h

end Sets

end MarkedRecordAux

theorem Route.F858 (hF857 : Stmt.F857) (hF856 : Stmt.F856) (hF855 : Stmt.F855) (hF849 : Stmt.F849) :
    Stmt.F858 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM ι σ hσ
    R₀ hR₀
  have h856 := hF856 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ
  have h857 := (hF857 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ).2 R₀ hR₀
  have h855 := hF855 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ
  have h849 := hF849 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ
  obtain ⟨hprob, -, ⟨hSm, hBm, hSmap, hBmap⟩, hinv, -⟩ := h856
  have := hprob
  have hbase := MarkedRecordAux.nullMeasurableSet_markedBase ι σ R₀ h849.1 h855.1
  have hU := MarkedRecordAux.nullMeasurableSet_markedCrossSection ι σ R₀ hbase h857.2.1
  obtain ⟨hmeas, hret, hidx⟩ := MarkedRecordAux.ae_firstReturn_spec hSm hBm hSmap hBmap hinv hU
  refine ⟨hmeas, hret, hidx.mono fun ξ h hξ => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, -, h7⟩ := h hξ
  exact ⟨h1, h2, h3, h4, h5, h7⟩

end AhlbergHoffman.A2.PartF
